# Probe provenance — CL-ACTUAL-TERMINAL-OPEN-TUBES

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. All 3 runs are kept in `build/probes/`, together with `finalize.py`, which added the module
docstring.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 1 | Off-seam lemma, embedding, avoidance, zero section and disjointness all elaborated. Three slips in `isOpen_range_openTube`: a double `Subtype.val` in the open-preimage proof; `rw [positiveBoundary_eq]` blocked by the `PositiveBoundary` abbreviation; `x.val.val` where `x.val` is already the block point |
| 002 | exit 0, 0 warnings | The three slips fixed; std3 |
| 003 | exit 0, 0 warnings | Module docstring (`finalize.py`); std3 |

The official `TerminalOpenTubes` source is byte-identical to run 003; one build, `-001`.
