"""Lean child RSS in KiB without spawning ps inside the sandbox."""

import ctypes
import resource


class RUsageInfoV0(ctypes.Structure):
    _fields_ = [
        ("uuid", ctypes.c_uint8 * 16),
        ("user_time", ctypes.c_uint64),
        ("system_time", ctypes.c_uint64),
        ("pkg_idle_wkups", ctypes.c_uint64),
        ("interrupt_wkups", ctypes.c_uint64),
        ("pageins", ctypes.c_uint64),
        ("wired_size", ctypes.c_uint64),
        ("resident_size", ctypes.c_uint64),
        ("phys_footprint", ctypes.c_uint64),
        ("proc_start_abstime", ctypes.c_uint64),
        ("proc_exit_abstime", ctypes.c_uint64),
    ]


proc_pid_rusage = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True).proc_pid_rusage
proc_pid_rusage.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.POINTER(RUsageInfoV0))
proc_pid_rusage.restype = ctypes.c_int


def current_rss_kib(pid):
    stats = RUsageInfoV0()
    if proc_pid_rusage(pid, 0, ctypes.byref(stats)) != 0:
        return 0  # The child may have exited between poll and sampling.
    return stats.resident_size // 1024


def peak_child_rss_kib():
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
