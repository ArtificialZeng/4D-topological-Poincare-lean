#!/usr/bin/env python3
import datetime, json, os, pathlib, subprocess, sys
here = pathlib.Path(__file__).resolve().parent
config = json.loads((here / "environment.json").read_text())
env = dict(os.environ, LEAN_PATH=config["LEAN_PATH"])
source = sys.argv[1]
args = [config["LEAN"], "-o", str(here / "objects" / (pathlib.Path(source).stem + ".olean")), source]
result = subprocess.run(args, cwd=here, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
log = here / (pathlib.Path(source).stem + ".log")
if log.exists():
    archive = here / "build-history"
    archive.mkdir(exist_ok=True)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    (archive / (pathlib.Path(source).stem + "-" + stamp + ".log")).write_text(log.read_text())
log.write_text(result.stdout)
print(result.stdout, end="")
print("LEAN_EXIT_CODE=" + str(result.returncode))
sys.exit(result.returncode)
