# Probe provenance

The runner is `build/probes/probe.py`: the same lean and LEAN_PATH as `environment/environment.json`, no receipts, and a 240 s / 6 GiB self-watchdog. Every run is archived under `build/probes/runs/`.

| run | file | exit | note |
|---|---|---|---|
| 001 | PairedCapTarget | 0 | frozen target, byte-identical to its official source |
| 002 | PairedCapCore | 0 | std3, byte-identical to its official source |
| 003 | PairedCapMain | 1 | `congrArg Prod.snd hv` elaborated against the goal (`↑(H x) = ↑x` mismatch); main theorem and retention compiled, the corollary used sorry |
| 004 | PairedCapMain | 0 | fixed by a separate `have h2`; std3, byte-identical to its official source |

No failed run was discarded.
