from pathlib import Path
import datetime, hashlib, json, os, subprocess, sys
own = Path(__file__).resolve().parent
attempt = int(sys.argv[1])
source = own / "API_PROBE.lean.txt"
envp = own / "environment.json"
cfg = json.loads(envp.read_text())
env = os.environ.copy()
env["LEAN_PATH"] = cfg["LEAN_PATH"]
argv = [cfg["lean"], "--stdin"]
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
p = subprocess.run(argv, input=source.read_text(), text=True, capture_output=True,
                   cwd=cfg["cwd"], env=env, timeout=60)
ended = datetime.datetime.now(datetime.timezone.utc).isoformat()
stem = f"API-probe-{attempt:03d}"
out = own / (stem + ".stdout.log")
err = own / (stem + ".stderr.log")
out.write_text(p.stdout)
err.write_text(p.stderr)
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
receipt = {"attempt": attempt, "started_utc": started, "finished_utc": ended,
           "argv": argv, "cwd": cfg["cwd"], "stdin_source": str(source),
           "stdin_source_sha256": sha(source), "environment_file": str(envp),
           "environment_sha256": sha(envp),
           "environment_overrides": {"LEAN_PATH": "exact LEAN_PATH in environment_file"},
           "driver": str(Path(__file__).resolve()), "driver_sha256": sha(Path(__file__)),
           "exit_code": p.returncode, "stdout": str(out), "stdout_sha256": sha(out),
           "stderr": str(err), "stderr_sha256": sha(err),
           "dependency_recompilation": False, "target_math_proof": False}
(own / (stem + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
print("API_PROBE_EXIT", p.returncode)
print(p.stdout)
print(p.stderr)
sys.exit(p.returncode)
