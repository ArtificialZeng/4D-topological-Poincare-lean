#!/usr/bin/env python3
"""Observe the Lean child of an unchanged scoped build or probe command."""

import ctypes
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path


libproc = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
libproc.proc_listchildpids.argtypes = (ctypes.c_int, ctypes.c_void_p, ctypes.c_int)
libproc.proc_listchildpids.restype = ctypes.c_int
libproc.proc_pid_rusage.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_void_p)
libproc.proc_pid_rusage.restype = ctypes.c_int


def child_pids(pid):
    pids = (ctypes.c_int * 32)()
    length = libproc.proc_listchildpids(pid, pids, ctypes.sizeof(pids))
    return [child for child in pids[:length] if child > 0]


def rss_kib(pid):
    # Darwin RUSAGE_INFO_V0 starts with a 16-byte UUID and six uint64 fields
    # before the resident size (the ninth uint64 slot of the buffer).
    stats = (ctypes.c_uint64 * 12)()
    if libproc.proc_pid_rusage(pid, 0, stats) != 0:
        return 0
    return stats[8] // 1024


log_path = Path(sys.argv[1])
command = sys.argv[2:]
with log_path.open("x") as log:
    started = time.monotonic()
    peak = 0
    guard = None
    with subprocess.Popen(command) as builder:
        while builder.poll() is None:
            elapsed = time.monotonic() - started
            children = child_pids(builder.pid)
            peak = max([peak, *(rss_kib(pid) for pid in children)])
            if peak > 8 * 1024**2 or elapsed > 240:
                guard = "RSS" if peak > 8 * 1024**2 else "TIME"
                for pid in children:
                    try:
                        os.kill(pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                if not children:
                    builder.terminate()
                break
            time.sleep(0.2)
        code = builder.wait(timeout=5)
    result = {
        "command": command,
        "exit_code": code,
        "peak_sampled_rss_kib": peak,
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "guard": guard,
    }
    json.dump(result, log, indent=2)
    log.write("\n")
print(result)
sys.exit(124 if guard or peak == 0 else code)
