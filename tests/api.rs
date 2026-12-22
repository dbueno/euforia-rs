//! Tests ported from euforia's tstest: small transition systems with known
//! verdicts, cube manipulation, and uninterpreted partitions.

use std::path::Path;

use euforia::config::Config;
use euforia::cube::Cube;
use euforia::model::UninterpretedPartition;
use euforia::solver::Solver;
use euforia::xsys::{StateVar, TransitionSystem};
use euforia::z3::{CheckResult, Expr, Sort};
use euforia::Verdict;

/// Each test runs on its own thread, which gets its own Z3 context.
fn check_file(name: &str) -> bool {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(name);
    let src = std::fs::read_to_string(path).unwrap();
    euforia::init_z3();
    let cts = euforia::parse(&src).unwrap();
    let outcome = euforia::check(cts.clone(), &Config::default());
    match outcome.verdict {
        Verdict::Safe { invariant } => {
            euforia::verify_invariant(&cts, &invariant).expect("invariant is inductive");
            true
        }
        Verdict::Unsafe(_) => false,
    }
}

#[test]
fn tstest1_holds() {
    assert!(check_file("tstest1_safe.vmt"));
}

#[test]
fn tstest2_holds() {
    assert!(check_file("tstest2_safe.vmt"));
}

#[test]
fn tstest3_fails() {
    assert!(!check_file("tstest3_unsafe.vmt"));
}

#[test]
fn invariant_verification_constrains_successors_with_background() {
    let src = "(declare-fun x () (_ BitVec 2))
        (declare-fun xp () (_ BitVec 2))
        (define-fun .s () (_ BitVec 2) (! x :next xp))
        (define-fun .i () Bool (! (= x #b00) :init true))
        (define-fun .t () Bool (! (= xp (bvadd x #b01)) :trans true))
        (define-fun .p () Bool (! (distinct x #b10) :invar-property 0))
        (define-fun .b () Bool (! (bvult x #b10) :background true))";
    let mut cts = euforia::parse(src).unwrap();
    euforia::verify_invariant(&cts, &[]).unwrap();
    cts.background = None;
    assert!(euforia::verify_invariant(&cts, &[]).unwrap_err().contains("consecution"));
}

#[test]
fn store_round_trips_with_array_theory_enabled() {
    let bv = Sort::bv(3);
    let array = Expr::constant("a", &Sort::array(&bv, &bv));
    let index = Expr::bv_val_u64(1, 3);
    let value = Expr::bv_val_u64(2, 3);
    let store = array.store(&index, &value);
    let cfg = Config { no_abstract_arrays: true, ..Config::default() };
    let mut manager = euforia::abstraction::AbstractionManager::new(&cfg);
    let abstract_store = manager.abstract_expr(&store);
    assert_eq!(manager.concretize(&abstract_store), store);
}

#[test]
fn abstraction_primes_every_state_variable_with_caret_names() {
    let cts = euforia::parse(include_str!("lit/audit_caret.vmt")).unwrap();
    let axsys = euforia::abstraction::AbstractXsys::new(cts, &Config::default());
    assert_eq!(axsys.ts.num_vars(), 2);
    for v in axsys.cts.vars() {
        let current = axsys.abstract_expr(&v.current);
        let next = axsys.abstract_expr(&v.next);
        assert_eq!(axsys.prime(&current), next);
        assert_eq!(axsys.unprime(&next), current);
    }
}

fn bool_system() -> (TransitionSystem, Vec<StateVar>) {
    let mut ts = TransitionSystem::new(Expr::bool_val(true), Expr::bool_val(true), Expr::bool_val(true), None);
    let mut vars = Vec::new();
    for n in ["a", "b", "c"] {
        let v = StateVar { name: n.into(), current: Expr::bool_const(n), next: Expr::bool_const(&format!("{n}+")) };
        ts.add_var(v.clone());
        vars.push(v);
    }
    ts.prepare();
    (ts, vars)
}

#[test]
fn cube_push_and_contains() {
    let (ts, v) = bool_system();
    let lit1 = v[0].current.eq_raw(&v[1].current);
    let lit2 = Expr::distinct_raw(&[v[0].next.clone(), v[1].current.clone()]);
    let mut cu = Cube::new();
    cu.push(lit1.clone(), ts.prime(&lit1));
    assert_eq!(cu.len(), 1);
    assert!(cu.contains(&lit1));
    assert!(!cu.contains(&lit2));
    assert!(cu.lits().iter().all(|l| *l == lit1));
    assert_eq!(cu.next_of(&lit1), &v[0].next.eq_raw(&v[1].next));
}

#[test]
fn cube_erase() {
    let (ts, v) = bool_system();
    let mut c2 = Cube::new();
    for x in &v {
        c2.push(x.current.clone(), ts.prime(&x.current));
    }
    assert_eq!(c2.len(), 3);
    let i = c2.lits().iter().position(|l| *l == v[1].current).unwrap();
    c2.swap_remove(i);
    assert_eq!(c2.len(), 2);
    assert!(c2.contains(&v[0].current));
    assert!(c2.contains(&v[2].current));
    assert!(!c2.contains(&v[1].current));
}

#[test]
fn cube_replace() {
    let (ts, v) = bool_system();
    let mut c2 = Cube::new();
    for x in &v {
        c2.push(x.current.clone(), ts.prime(&x.current));
    }
    let i = c2.lits().iter().position(|l| *l == v[1].current).unwrap();
    let repl = Expr::distinct_raw(&[v[1].current.clone(), v[0].current.clone()]);
    c2.swap_remove(i);
    c2.push(repl.clone(), ts.prime(&repl));
    assert_eq!(c2.len(), 3);
    assert!(c2.contains(&v[0].current));
    assert!(c2.contains(&v[2].current));
    assert!(c2.contains(&repl));
    assert!(!c2.contains(&v[1].current));
}

#[test]
fn uninterpreted_partition() {
    let term = Sort::uninterpreted("UBV8");
    let x = Expr::constant("x", &term);
    let y = Expr::constant("y", &term);
    let z = Expr::constant("z", &term);
    let mut s = Solver::new();
    s.add(&x.eq_raw(&y));
    s.add(&Expr::distinct_raw(&[y.clone(), z.clone()]));
    assert_eq!(s.check(&[]), CheckResult::Sat);
    let m = s.model();
    let mut up = UninterpretedPartition::default();
    up.insert(&x, &m);
    up.insert(&y, &m);
    up.insert(&z, &m);
    assert!(up.same(&x, &y, &m));
    assert!(!up.same(&y, &z, &m));
    assert!(!up.same(&x, &z, &m));
    let fx = up.find(&x, &m).unwrap();
    assert!(fx == x || fx == y);
    assert_eq!(up.find(&z, &m).unwrap(), z);
    // x = y, and the two cells' representatives are distinct
    let f = up.as_formula();
    assert_eq!(f.len(), 2);
}

#[test]
fn nested_tracking_restores_guards_and_core_reasons() {
    let mut s = Solver::new();
    let a = Expr::bool_const("a");
    let f = Expr::and_raw(&[a.clone(), Expr::bool_const("b")]);
    let outer = s.track(&f, "outer");
    s.push();
    let inner = s.track(&f, "inner");
    s.push();
    let g = a.not_raw();
    s.track(&g, "temporary");
    s.track(&f, "temporary");
    s.pop();
    assert_eq!(s.tracking_bool(&f), Some(&inner));
    assert!(s.tracking_bool(&g).is_none());
    s.pop();
    assert_eq!(s.tracking_bool(&f), Some(&outer));
    s.add(&g);
    assert_eq!(s.check(&[outer]), CheckResult::Unsat);
    assert_eq!(s.unsat_core_reasons(), vec![f]);
    assert_eq!(s.check(&[inner]), CheckResult::Sat);
}

#[test]
fn rejected_assertions_are_reported_immediately() {
    let mut s = Solver::new();
    assert!(s.try_add(&Expr::bv_val_u64(1, 2)).unwrap_err().contains("Boolean"));
    s.try_add(&Expr::bool_val(false)).unwrap();
    assert_eq!(s.check(&[]), CheckResult::Unsat);
}

#[test]
#[should_panic(expected = "invalid solver assertion")]
fn add_cannot_silently_drop_a_numeral() {
    Solver::new().add(&Expr::bv_val_u64(1, 2));
}

#[test]
fn invariant_must_be_a_state_predicate() {
    let (mut ts, v) = bool_system();
    let (a, b) = (&v[0], &v[1]);
    ts.init = Expr::and_raw(&[a.current.not_raw(), b.current.not_raw()]);
    ts.trans = Expr::and_raw(&[a.next.clone(), b.next.eq_raw(&a.current)]);
    ts.property = b.current.not_raw();
    let i = Expr::bool_const("i");
    ts.add_input(&i);
    assert!(euforia::verify_invariant(&ts, &[]).unwrap_err().contains("consecution"));
    for bad in [a.current.implies(&b.next.not_raw()), i, Expr::bool_const("unknown"), Expr::bv_val_u64(1, 2)] {
        assert!(euforia::verify_invariant(&ts, &[bad]).unwrap_err().contains("state predicate"));
    }
    ts.property = b.next.clone();
    assert!(euforia::verify_invariant(&ts, &[]).is_err());
}

#[test]
fn verification_refuses_stale_substitutions() {
    let (mut ts, v) = bool_system();
    ts.delete_var("a");
    ts.prepare();
    ts.add_var(v[0].clone());
    ts.init = v[0].current.not_raw();
    ts.property = ts.init.clone();
    ts.trans = v[0].next.clone();
    assert!(euforia::verify_invariant(&ts, &[]).unwrap_err().contains("prepare"));
    ts.prepare();
    assert!(euforia::verify_invariant(&ts, &[]).unwrap_err().contains("consecution"));
    ts.delete_var("b");
    assert!(euforia::verify_invariant(&ts, &[]).unwrap_err().contains("prepare"));
}

#[test]
fn justification_holds_in_model_and_implies_goal_on_reuse() {
    use euforia::{expr::ExprSet, justify::ModelJustifier};
    let a = Expr::bool_const("a");
    let b = Expr::bool_const("b");
    let both = Expr::and_raw(&[a.clone(), b.clone()]);
    let partial = Expr::or_raw(&[both.clone(), b.not_raw()]);
    for (assumptions, goal) in [
        (vec![a.clone()], partial),
        (vec![], a.eq_raw(&a)),
        (vec![both.clone()], both),
        (vec![a.clone(), b.not_raw()], a.xor(&b)),
    ] {
        let mut s = Solver::new();
        assert_eq!(s.check(&assumptions), CheckResult::Sat);
        let model = s.model();
        let mut justifier = ModelJustifier::new(&model);
        for _ in 0..2 {
            let mut out = ExprSet::new();
            justifier.compute_predicates([&goal], &mut out);
            let cube = Expr::and_raw(&out.into_iter().collect::<Vec<_>>());
            assert!(model.eval(&cube, true).is_true(), "{cube}");
            assert_eq!(Solver::new().check(&[cube, goal.not_raw()]), CheckResult::Unsat);
        }
    }
}

#[test]
fn rust_xor_reports_initial_violation() {
    let (mut ts, v) = bool_system();
    ts.init = Expr::and_raw(&[v[0].current.clone(), v[1].current.clone()]);
    ts.trans = Expr::and_raw(&v.iter().map(|x| x.next.eq_raw(&x.current)).collect::<Vec<_>>());
    ts.property = v[0].current.xor(&v[1].current);
    let Verdict::Unsafe(cx) = euforia::check(ts, &Config::default()).verdict else { panic!("expected violation") };
    assert_eq!(cx.length, 1);
}

#[test]
fn preimage_folding_requires_distinct_registered_numerals() {
    let ax = euforia::abstraction::AbstractXsys::new(bool_system().0, &Config::default());
    let k = ax.abstract_expr(&Expr::bv_val_u64(0, 2));
    let j = ax.abstract_expr(&Expr::bv_val_u64(1, 2));
    let x = Expr::bool_const("$Key");
    let y = Expr::bool_const("$Kind");
    let different = Expr::distinct_raw(&[k.clone(), j.clone()]);
    let repeated = Expr::distinct_raw(&[k.clone(), j, k.clone()]);
    assert!(ax.simplify_preimage_lit(&different).is_true());
    assert!(ax.simplify_preimage_lit(&repeated).is_false());
    for lit in [
        repeated, different, k.eq_raw(&k).not_raw(), x.eq_raw(&y).not_raw(), Expr::distinct_raw(&[x, y]),
    ] {
        let simplified = ax.simplify_preimage_lit(&lit);
        assert_eq!(Solver::new().check(&[ax.abstract_background(), lit.xor(&simplified)]), CheckResult::Unsat);
    }
}

#[test]
fn rust_rotations_reach_the_expected_successor() {
    let x = Expr::bv_const("x", 3);
    let next = Expr::bv_const("xn", 3);
    let p = x.eq_raw(&Expr::bv_val_u64(1, 3));
    for rotation in [x.rotate_left(1), x.rotate_right(5), x.ext_rotate_left(&Expr::bv_val_u64(1, 3))] {
        let mut ts = TransitionSystem::new(p.clone(), next.eq_raw(&rotation), p.clone(), None);
        ts.add_var(StateVar { name: "x".into(), current: x.clone(), next: next.clone() });
        ts.prepare();
        let Verdict::Unsafe(cx) = euforia::check(ts, &Config::default()).verdict else { panic!("expected violation") };
        assert_eq!(cx.length, 2);
        assert_eq!(cx.model.eval(&cx.vars[1].2, true), Expr::bv_val_u64(2, 3));
    }
}

#[test]
fn native_array_projection_retains_reads_with_negated_indices() {
    use euforia::{abstraction::AbstractXsys, model::AbstractModel};
    let src = "(declare-fun x () Bool) (declare-fun xn () Bool)
        (define-fun .x () Bool (! x :next xn))
        (declare-fun b () Bool) (declare-fun bn () Bool)
        (define-fun .b () Bool (! b :next bn))
        (declare-fun a () (Array Bool Bool)) (declare-fun an () (Array Bool Bool))
        (define-fun .a () (Array Bool Bool) (! a :next an))
        (define-fun .i () Bool (! (and (not x) (not b) (= a ((as const (Array Bool Bool)) false))) :init true))
        (define-fun .t () Bool (! (and (= xn (select a (not b))) (= bn b) (= an a)) :trans true))
        (define-fun .p () Bool (! (not x) :invar-property 0))";
    let cfg = Config { no_abstract_arrays: true, check_for_redundant_lemmas: true, ..Config::default() };
    let ax = AbstractXsys::new(euforia::parse(src).unwrap(), &cfg);
    let mut s = Solver::new();
    assert_eq!(s.check(&[ax.ts.trans.clone(), Expr::bool_const("b").not_raw(), Expr::bool_const("xn")]), CheckResult::Sat);
    let mut model = AbstractModel::new(s.model());
    model.add(&ax.ts.trans, &ax);
    let mut cube = Cube::new();
    model.expand_into_cube(&ax.ts, &mut cube);
    let array = &ax.ts.vars().find(|v| v.name == "a").unwrap().current;
    let read = array.select(&Expr::bool_val(true));
    assert_eq!(s.check(&[Expr::and_raw(cube.lits()), read.not_raw()]), CheckResult::Unsat);
    for input in [src.to_string(), src.replace("select a (not b)", "select a b")] {
        let ts = euforia::parse(&input).unwrap();
        let Verdict::Safe { invariant } = euforia::check(ts.clone(), &cfg).verdict else { panic!("expected safety") };
        euforia::verify_invariant(&ts, &invariant).unwrap();
    }
}

#[test]
fn cyclic_paths_are_rejected_before_installing_steps() {
    use euforia::{cube::TimedCube, model::AbstractModel, reach::ReachabilityGraph};
    use std::rc::Rc;
    let mut s = Solver::new();
    assert_eq!(s.check(&[]), CheckResult::Sat);
    let m = Rc::new(AbstractModel::new(s.model()));
    let a = TimedCube::new(Rc::new(Cube::new()), 0);
    let b = TimedCube::new(Rc::new(Cube::new()), 1);
    for target in [&a, &b] {
        let mut g = ReachabilityGraph::new();
        g.add_reachable(&a, target, m.clone(), Default::default());
        g.add_reachable(target, &a, m.clone(), Default::default());
        assert!(g.set_init(a.clone()).is_err());
        assert!(!g.has_init());
        assert!(g.steps().is_empty());
    }
    let mut g = ReachabilityGraph::new();
    g.add_reachable(&a, &b, m, Default::default());
    g.set_init(a).unwrap();
    assert_eq!(g.steps().len(), 2);
    assert!(!g.steps().last().unwrap().has_transition());
}

#[test]
fn instantiate_background_before_removing_unused_binders() {
    let src = "(declare-fun x () Bool) (declare-fun xn () Bool)
        (define-fun .x () Bool (! x :next xn))
        (declare-fun f (Bool) Bool)
        (define-fun .b () Bool (! (forall ((a Bool) (b Bool)) (f a)) :background true))
        (define-fun .a () Bool (! x :background-arg 0))
        (define-fun .a1 () Bool (! (not x) :background-arg 1))
        (define-fun .i () Bool (! x :init true))
        (define-fun .t () Bool (! (= xn x) :trans true))
        (define-fun .p () Bool (! (f x) :invar-property 0))";
    let ts = euforia::parse(src).unwrap();
    assert_eq!(ts.background.as_ref(), Some(&ts.property));
    assert!(matches!(euforia::check(ts, &Config::default()).verdict, Verdict::Safe { .. }));
    for bad in [
        src.replace("arg 1", "arg 0"),
        src.replace("arg 1", "arg 2"),
        src.replace(":background-arg 1", ":other 1"),
        src.replace("(b Bool)", "(b (_ BitVec 2))"),
        src.replace("arg 1", "arg 999999999"),
    ] {
        assert!(euforia::parse(&bad).is_err());
    }
}

const STUTTER: &str = "(declare-fun x () Bool) (declare-fun xn () Bool)
    (define-fun .x () Bool (! x :next xn))
    (define-fun .i () Bool (! true :init true))
    (define-fun .t () Bool (! (= xn x) :trans true))
    (define-fun .p () Bool (! x :invar-property 0))";

#[test]
fn reject_nonstate_properties_at_both_entry_points() {
    for bad in ["xn", "(not (and x i))", "#b01"] {
        let src = format!("(declare-fun i () Bool) {}", STUTTER.replace("x :invar-property", &format!("{bad} :invar-property")));
        assert!(euforia::parse(&src).err().unwrap().0.contains(":invar-property"));
    }
    let mut ts = euforia::parse(STUTTER).unwrap();
    ts.property = Expr::bool_const("input");
    assert!(euforia::try_check(ts, &Config::default()).is_err());
}

#[test]
fn invariant_constraints_cover_initial_and_successor_states() {
    for trans in ["(= xn x)", "(not xn)"] {
        let src = format!("{} (define-fun .c () Bool (! x :invar true))", STUTTER.replace("(= xn x)", trans));
        let ts = euforia::parse(&src).unwrap();
        assert_eq!(ts.background.as_ref(), Some(&ts.property));
        for use_only_bmc_refinement in [false, true] {
            let cfg = Config { use_only_bmc_refinement, ..Config::default() };
            let Verdict::Safe { invariant } = euforia::check(ts.clone(), &cfg).verdict else { panic!("expected safety") };
            euforia::verify_invariant(&ts, &invariant).unwrap();
        }
    }
    let src = format!("{STUTTER} (define-fun .c () Bool (! xn :invar true))");
    assert!(euforia::parse(&src).is_err());
}

#[test]
fn inconsistent_background_is_vacuously_safe_without_refinement() {
    let bv = "(declare-fun x () (_ BitVec 2)) (declare-fun xn () (_ BitVec 2))
        (define-fun .x () (_ BitVec 2) (! x :next xn))
        (define-fun .b () Bool (! (and (bvult x #b10) (bvugt x #b01)) :background true))
        (define-fun .i () Bool (! true :init true))
        (define-fun .t () Bool (! (= xn x) :trans true))
        (define-fun .p () Bool (! (= x #b00) :invar-property 0))";
    let boolean = format!("{STUTTER} (declare-fun y () Bool)
        (define-fun .b () Bool (! (and (or x y) (or x (not y)) (not x)) :background true))");
    let combined = format!("{STUTTER} (define-fun .b () Bool (! (not x) :background true))
        (define-fun .c () Bool (! x :invar true))");
    for src in [bv, &boolean, &combined] {
        let ts = euforia::parse(src).unwrap();
        let out = euforia::try_check(ts.clone(), &Config::default()).unwrap();
        assert_eq!(out.num_refinements, 0);
        let Verdict::Safe { invariant } = out.verdict else { panic!("expected empty state space") };
        euforia::verify_invariant(&ts, &invariant).unwrap();
    }
}

#[test]
fn function_congruence_survives_addition_of_zero() {
    let src = "(declare-fun x () (_ BitVec 2)) (declare-fun xn () (_ BitVec 2))
        (define-fun .x () (_ BitVec 2) (! x :next xn))
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (define-fun .i () Bool (! (and (= x #b00) (= (f x) #b00)) :init true))
        (define-fun .t () Bool (! (= xn x) :trans true))
        (define-fun .p () Bool (! (= (f (bvadd x #b00)) #b00) :invar-property 0))";
    let ts = euforia::parse(src).unwrap();
    let out = euforia::check(ts.clone(), &Config::default());
    let Verdict::Safe { invariant } = out.verdict else { panic!("expected safety") };
    euforia::verify_invariant(&ts, &invariant).unwrap();
}

#[test]
fn array_store_witness_replays_in_both_modes() {
    let ts = euforia::parse(
        "(declare-fun x () (Array (_ BitVec 2) Bool))
         (declare-fun xn () (Array (_ BitVec 2) Bool))
         (define-fun .x () (Array (_ BitVec 2) Bool) (! x :next xn))
         (define-fun .i () Bool (! (= x ((as const (Array (_ BitVec 2) Bool)) false)) :init true))
         (define-fun .t () Bool (! (= xn (store x #b00 true)) :trans true))
         (define-fun .p () Bool (! (not (select x #b00)) :invar-property 0))",
    ).unwrap();
    for no_abstract_arrays in [false, true] {
        let cfg = Config { no_abstract_arrays, ..Config::default() };
        let Verdict::Unsafe(cx) = euforia::check(ts.clone(), &cfg).verdict else { panic!("expected violation") };
        assert_eq!(cx.length, 2);
        let v = ts.vars().next().unwrap();
        let mut replay = Solver::new();
        replay.add(&v.current.eq_raw(&cx.model.eval(&cx.vars[0].2, true)));
        replay.add(&v.next.eq_raw(&cx.model.eval(&cx.vars[1].2, true)));
        replay.add(&ts.init);
        replay.add(&ts.trans);
        replay.add(&ts.prime(&ts.property).not_raw());
        assert_eq!(replay.check(&[]), CheckResult::Sat);
    }
}

#[test]
fn quantified_bitvector_property_fails_before_abstraction() {
    let src = STUTTER.replace("x :invar-property", "(exists ((b (_ BitVec 2))) (= b #b11)) :invar-property");
    let err = euforia::parse(&src).err().unwrap();
    assert!(err.0.contains("quantified formulas are unsupported in :invar-property"));
}
