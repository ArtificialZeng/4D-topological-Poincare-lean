import json, os, pathlib, subprocess, sys, time

w = pathlib.Path(__file__).resolve().parent.parent
e = json.loads((w / "build/closed-01.json").read_text())
module, run = sys.argv[1:]
env = os.environ.copy()
env["LEAN_PATH"] = str(w / "build-double-face/objects") + ":" + e["LEAN_PATH"]
cmd = [e["command"][0], "-DautoImplicit=false", "--root=" + str(w),
       str(w / (module + ".lean")), "-o", str(w / "build/objects" / (module + ".olean"))]
t = time.monotonic()
r = subprocess.run(cmd, env=env, cwd=w, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(w / "build" / (run + ".log")).write_text(r.stdout)
(w / "build" / (run + ".json")).write_text(json.dumps(dict(command=cmd, LEAN_PATH=env["LEAN_PATH"],
    exit_code=r.returncode, seconds=time.monotonic()-t), indent=2))
print(r.stdout)
print("EXIT", r.returncode)
