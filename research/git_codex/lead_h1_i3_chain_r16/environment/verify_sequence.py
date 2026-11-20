"""Run the lead-provided probe and official builder in dependency order."""
from datetime import datetime, timezone
from pathlib import Path
import shutil
import subprocess
import sys

for module in sys.argv[1:]:
    probe = Path("dev/probe") / f"{module}.lean"
    shutil.copyfile(Path("source") / probe.name, probe)
    result = subprocess.run(["python3", "dev/probe/run.py", str(probe)])
    if result.returncode == 0:
        result = subprocess.run(["python3", "environment/build.py", module])
        stage = "official build"
    else:
        stage = "probe"
    now = datetime.now(timezone.utc).strftime("%H:%M:%S")
    with open("PROGRESS.md", "a") as progress:
        print(f"{now} UTC — {module} {stage} — exit {result.returncode}", file=progress)
    if result.returncode:
        sys.exit(result.returncode)
