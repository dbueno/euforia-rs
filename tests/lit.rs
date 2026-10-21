//! euforia's lit test suite: each `tests/lit/*.vmt` file carries a
//! `; CHECK: ^true\(unreach-call\)$` (or `false`) line giving the expected
//! verdict. Runs the binary on every file, in parallel, with a timeout, and
//! verifies the invariant of every safe instance.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const TIMEOUT: Duration = Duration::from_secs(300);

/// Files lit.cfg excludes for running too long.
const EXCLUDED: &[&str] = &["ex01.vmt"];

fn expected(path: &Path) -> Option<&'static str> {
    let text = std::fs::read_to_string(path).ok()?;
    for line in text.lines().take(5) {
        if line.contains("CHECK: ^true") {
            return Some("true(unreach-call)");
        }
        if line.contains("CHECK: ^false") {
            return Some("false(unreach-call)");
        }
    }
    None
}

fn run(path: &Path) -> Result<String, String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_euforia"))
        .arg("--verify-invariant")
        .arg(path)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            let out = std::io::read_to_string(child.stdout.take().unwrap()).unwrap_or_default();
            return match out.lines().find(|l| l.ends_with("(unreach-call)")) {
                Some(v) => Ok(v.to_string()),
                None => Err(format!("no verdict (exit {status})")),
            };
        }
        if start.elapsed() > TIMEOUT {
            let _ = child.kill();
            return Err("timeout".into());
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn lit_suite() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lit");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "vmt"))
        .filter(|p| !EXCLUDED.contains(&p.file_name().unwrap().to_str().unwrap()))
        .collect();
    files.sort();
    assert!(files.len() >= 90, "lit tests not found in {}", dir.display());

    let work = Arc::new(Mutex::new(files.clone()));
    let failures = Arc::new(Mutex::new(Vec::new()));
    let n = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(8);
    let handles: Vec<_> = (0..n)
        .map(|_| {
            let work = work.clone();
            let failures = failures.clone();
            std::thread::spawn(move || loop {
                let Some(f) = work.lock().unwrap().pop() else { break };
                let want = expected(&f).expect("CHECK line");
                match run(&f) {
                    Ok(got) if got == want => {}
                    Ok(got) => failures.lock().unwrap().push(format!("{}: expected {want}, got {got}", f.display())),
                    Err(e) => failures.lock().unwrap().push(format!("{}: {e}", f.display())),
                }
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    let failures = failures.lock().unwrap();
    assert!(failures.is_empty(), "{} of {} lit tests failed:\n{}", failures.len(), files.len(), failures.join("\n"));
}
