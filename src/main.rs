//! Command-line driver for euforia.

use std::process::exit;

use euforia::config::Config;
use euforia::expr::mk_and;
use euforia::{log, Verdict};

const USAGE: &str = "usage: euforia [options] FILE.vmt

options:
  -v, --verbose=N                  set verbosity level (default 0)
  -w, --witness                    print the invariant or counterexample
      --no-check                   just construct the system, no check
      --true-exit-status=N         exit with N if the property holds
      --false-exit-status=N        exit with N if the property fails
      --no-abstract-arrays         leave array theory intact at abstract level
      --use-only-bmc-refinement    use BMC exclusively for refinement
      --one-shot-bmc-slicing       slice T during one-shot BMC refinement
      --verify-invariant           check that the invariant is inductive at
                                   the bit level (exits 42 if not)
      --sort-cubes                 sort proof obligation cubes for determinism
      --check-for-redundant-lemmas debug check for redundant lemmas
  -h, --help                       this help";

/// Options of the C++ euforia this port accepts but does not implement.
const UNSUPPORTED: &[&str] = &[
    "abstract-selects-freshly",
    "use-layered-refinement-queries",
    "use-refinement-queries-without-t",
    "dump-queries",
    "minimize-invariant",
    "use-tseitin",
    "creduce",
];

struct Args {
    cfg: Config,
    witness: bool,
    true_exit: i32,
    false_exit: i32,
    file: String,
}

fn parse_args() -> Args {
    let mut a = Args { cfg: Config::default(), witness: false, true_exit: 0, false_exit: 0, file: String::new() };
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    let int = |s: &str, what: &str| -> i32 {
        s.parse().unwrap_or_else(|_| {
            eprintln!("euforia: bad value for {what}: {s}");
            exit(1)
        })
    };
    while i < argv.len() {
        let arg = &argv[i];
        i += 1;
        let (name, inline_val) = match arg.strip_prefix("--") {
            Some(rest) => match rest.split_once('=') {
                Some((n, v)) => (n.to_string(), Some(v.to_string())),
                None => (rest.to_string(), None),
            },
            None => match arg.as_str() {
                "-v" => ("verbose".into(), None),
                "-w" => ("witness".into(), None),
                "-h" => ("help".into(), None),
                "-x" => ("running-stats".into(), None),
                s if s.starts_with("-v") => ("verbose".into(), Some(s[2..].to_string())),
                s if s.starts_with('-') && s.len() > 1 => {
                    eprintln!("euforia: unknown option {s}\n{USAGE}");
                    exit(1)
                }
                _ => {
                    a.file = arg.clone();
                    continue;
                }
            },
        };
        let mut value = |name: &str| -> String {
            if let Some(v) = &inline_val {
                return v.clone();
            }
            if i < argv.len() {
                i += 1;
                return argv[i - 1].clone();
            }
            eprintln!("euforia: option {name} needs a value");
            exit(1)
        };
        match name.as_str() {
            "verbose" => euforia::log::set_level(int(&value("verbose"), "verbose")),
            "witness" => a.witness = true,
            "no-check" => a.cfg.no_check = true,
            "true-exit-status" => a.true_exit = int(&value("true-exit-status"), "true-exit-status"),
            "false-exit-status" => a.false_exit = int(&value("false-exit-status"), "false-exit-status"),
            "no-abstract-arrays" => a.cfg.no_abstract_arrays = true,
            "use-only-bmc-refinement" => a.cfg.use_only_bmc_refinement = true,
            "use-one-shot-bmc-refinement" => {}
            "one-shot-bmc-slicing" => a.cfg.use_osbmc_slicing = true,
            "verify-invariant" => a.cfg.verify_invariant = true,
            "sort-cubes" => a.cfg.sort_cubes = true,
            "check-for-redundant-lemmas" => a.cfg.check_for_redundant_lemmas = true,
            "running-stats" => {}
            "out-dir" => {
                let _ = value("out-dir");
                eprintln!("euforia: warning: --out-dir is ignored by this port");
            }
            "refinement-solver" => {
                let v = value("refinement-solver");
                if v != "z3" {
                    eprintln!("euforia: only the z3 refinement solver is supported");
                    exit(1);
                }
            }
            "help" => {
                println!("{USAGE}");
                exit(0)
            }
            n if UNSUPPORTED.contains(&n) => {
                eprintln!("euforia: option --{n} is not supported by this port");
                exit(1)
            }
            n => {
                eprintln!("euforia: unknown option --{n}\n{USAGE}");
                exit(1)
            }
        }
    }
    if a.file.is_empty() {
        eprintln!("Please give a vmt file to analyze");
        exit(1);
    }
    a
}

fn run(args: Args) -> i32 {
    euforia::init_z3();
    let (maj, min, build) = euforia::z3::version();
    log!(1, "euforia (Rust port) {} with Z3 {maj}.{min}.{build}", env!("CARGO_PKG_VERSION"));
    let src = match std::fs::read_to_string(&args.file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("Error loading target: {e}");
            return 1;
        }
    };
    log!(1, "parsing vmt file");
    let cts = match euforia::parse(&src) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("euforia: {e}");
            return euforia::FATAL_EXIT_CODE;
        }
    };
    log!(1, "concrete system: {} state vars, {} inputs", cts.num_vars(), cts.num_inputs());
    if args.cfg.no_check {
        let ax = euforia::abstraction::AbstractXsys::new(cts, &args.cfg);
        for (k, v) in ax.static_stats() {
            log!(1, "{k}: {v}");
        }
        log!(4, "abstract init:\n{}\nabstract property:\n{}", ax.ts.init, ax.ts.property);
        for (l, r) in ax.trans_equations() {
            log!(4, "  {l} = {r}");
        }
        log!(4, "abstract trans rest:\n{}", ax.trans_rest());
        return 0;
    }
    let start = std::time::Instant::now();
    let outcome = match euforia::try_check(cts.clone(), &args.cfg) {
        Ok(outcome) => outcome,
        Err(e) => {
            eprintln!("euforia: {e}");
            return euforia::FATAL_EXIT_CODE;
        }
    };
    log!(1, "refinements: {}, lemmas: {}", outcome.num_refinements, outcome.num_lemmas);
    log!(1, "total_time: {:.6}", start.elapsed().as_secs_f64());
    match outcome.verdict {
        Verdict::Unsafe(cx) => {
            if args.witness {
                let _ = cx.print(&mut std::io::stdout());
            }
            println!("false(unreach-call)");
            args.false_exit
        }
        Verdict::Safe { invariant } => {
            if args.cfg.verify_invariant {
                if let Err(msg) = euforia::verify_invariant(&cts, &invariant) {
                    eprintln!("euforia: invariant verification failed: {msg}");
                    return euforia::FATAL_EXIT_CODE;
                }
                log!(1, "invariant verified");
            }
            if args.witness {
                let inv = mk_and(&invariant);
                println!("begin concrete invariant");
                println!("(declare-fun .invariant () Bool)");
                println!("(assert (= .invariant {inv}))");
                println!("(declare-fun .not-invariant-next () Bool)");
                println!("(assert (= .not-invariant-next {}))", euforia::expr::expr_not(&cts.prime(&inv)));
                println!("end concrete invariant");
            }
            println!("true(unreach-call)");
            args.true_exit
        }
    }
}

fn main() {
    let args = parse_args();
    // Deeply nested terms make for deep recursion in a few places.
    let h = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || run(args))
        .expect("spawn checker thread");
    let code = h.join().unwrap_or(euforia::FATAL_EXIT_CODE);
    exit(code);
}
