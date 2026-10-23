# Probe provenance — CL-ACTUAL-MULTIPORT-ANNULAR-COVER

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`:
- `MultiportAnnularTarget-001`: exit 1, KEPT (`loopCircle` out of scope; namespace-only fix);
- `MultiportAnnularTarget-002`: exit 0;
- `MultiportAnnularRaw-001`, `MultiportAnnular-001`, `GateMultiportAnnular-001`: exit 0, zero warnings.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. All 4 runs are kept in `build/probes/`.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 0 | T2 and compactness instance checks; `originalTube_eq_chart`, `inner_eq`, `isOpen_normLT` |
| 002 | exit 1 | full draft. `isOpen_inner`, `isClosed_cut` and `isCompact_annulus` use `hscope`/`hr`/`hRW` only in proofs, so they need `include`; downstream argument order then mismatched |
| 003 | exit 1 | includes fixed; one left: `isCompact_range` gives `Subtype.val ∘ Ψ`, not the lambda in my set equation |
| 004 | exit 0 | stated `h` with the explicit lambda; full target; std3 |

The official `MultiportAnnular` is run 004 with the module docstring added; one build, `-001`.
