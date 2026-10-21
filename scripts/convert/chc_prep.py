#!/usr/bin/env python3
"""Normalize a CHC-COMP SMT-LIB2 Horn file so euforia's horn2vmt can read it.

Also rewrites n-ary concat to nested binary concat, which MathSAT requires.

horn2vmt translates a query `(=> body false)` by negating the body *without*
substituting its bound variables, so any query that mentions variables makes
Z3 throw "invalid argument"; with several queries only the last one survives.
This rewrites every query into a rule `(=> body |__query__|)` for a fresh
nullary predicate and adds the single query `(=> |__query__| false)`.

Exits 3 (with a message) if some clause is nonlinear: horn2vmt's default
"relation" strategy silently mistranslates those.

usage: chc_prep.py IN.smt2 OUT.smt2
"""
import sys

QP = "|__query__|"


def tokenize(s):
    i, n = 0, len(s)
    out = []
    while i < n:
        c = s[i]
        if c in " \t\r\n":
            i += 1
        elif c == ";":
            j = s.find("\n", i)
            i = n if j < 0 else j + 1
        elif c in "()":
            out.append(c)
            i += 1
        elif c == "|":
            j = s.index("|", i + 1)
            out.append(s[i:j + 1])
            i = j + 1
        elif c == '"':
            j = i + 1
            while True:
                j = s.index('"', j)
                if j + 1 < n and s[j + 1] == '"':
                    j += 2
                else:
                    break
            out.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < n and s[j] not in " \t\r\n();|\"":
                j += 1
            out.append(s[i:j])
            i = j
    return out


def parse(toks):
    stack = [[]]
    for t in toks:
        if t == "(":
            stack.append([])
        elif t == ")":
            x = stack.pop()
            stack[-1].append(x)
        else:
            stack[-1].append(t)
    assert len(stack) == 1, "unbalanced parens"
    return stack[0]


def show(x, out):
    # iterative printer: inputs can be deep
    stack = [x]
    while stack:
        e = stack.pop()
        if isinstance(e, str):
            out.append(e)
            out.append(" ")
        elif e is None:
            out.append(") ")
        else:
            out.append("(")
            stack.append(None)
            stack.extend(reversed(e))


def binarize_concat(e):
    """MathSAT's parser (used by euforia) only accepts binary concat."""
    st = [e]
    while st:
        x = st.pop()
        if not isinstance(x, list):
            continue
        if x and x[0] == "concat" and len(x) > 3:
            args = x[1:]
            acc = args[-1]
            for a in reversed(args[:-1]):
                acc = ["concat", a, acc]
            x[:] = acc
        st.extend(x)
    return e


def main():
    src, dst = sys.argv[1], sys.argv[2]
    sys.setrecursionlimit(100000)
    forms = binarize_concat(parse(tokenize(open(src).read())))
    preds = set()
    for f in forms:
        if isinstance(f, list) and f and f[0] == "declare-fun":
            if f[3] == "Bool":
                preds.add(f[1])

    def count_apps(e):
        # number of predicate applications in a body (iterative)
        n = 0
        st = [e]
        while st:
            x = st.pop()
            if isinstance(x, str):
                if x in preds:
                    n += 1
            elif x:
                if isinstance(x[0], str) and x[0] in preds:
                    n += 1
                    continue
                if x[0] == "let":
                    st.extend(b[1] for b in x[1])
                    st.append(x[2])
                else:
                    st.extend(x)
        return n

    out_forms = []
    nq = 0
    nonlinear = 0
    for f in forms:
        if isinstance(f, list) and f and f[0] == "assert":
            body = f[1]
            wrap = lambda b: b
            if isinstance(body, list) and body and body[0] == "forall":
                vs = body[1]
                wrap = (lambda vs: lambda b: ["forall", vs, b])(vs)
                body = body[2]
            if isinstance(body, list) and body and body[0] == "=>" and len(body) == 3:
                b, h = body[1], body[2]
                if count_apps(b) > 1:
                    nonlinear += 1
                if h == "false":
                    nq += 1
                    f = ["assert", wrap(["=>", b, QP])]
            elif isinstance(body, list) and body and body[0] == "not":
                raise SystemExit("unsupported query shape (not ...)")
        if isinstance(f, list) and f and f[0] in ("check-sat", "exit"):
            continue
        out_forms.append(f)
    if nonlinear:
        sys.stderr.write("nonlinear: %d clauses\n" % nonlinear)
        sys.exit(3)
    if nq == 0:
        raise SystemExit("no query found")
    res = []
    if not any(f[0] == "set-logic" for f in out_forms):
        res.append("(declare-fun %s () Bool)\n" % QP)
    for f in out_forms:
        if f[0] == "set-logic":
            show(f, res)
            res.append("\n(declare-fun %s () Bool)\n" % QP)
            continue
        show(f, res)
        res.append("\n")
    res.append("(assert (=> %s false))\n(check-sat)\n" % QP)
    open(dst, "w").write("".join(res))


if __name__ == "__main__":
    main()
