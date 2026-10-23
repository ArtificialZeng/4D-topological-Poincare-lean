# Probe provenance — CL-ACTUAL-STAGE-POSITIVE-INJECTION

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001: exit 1, kept. The contract's `Function.InjOn` does not exist; Raw failed because Target did.
- Target-002 and Raw-002: exit 0, with Mathlib's `Set.InjOn`.
- The proof and the gate: `-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. All 3 runs are kept in `build/probes/`, together with `finalize.py`, which added the module
docstring.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 1 | Everything elaborated (`localRay_cut_eq`/`_top_eq`, the ordered same/adjacent/far collision, the target) except one line: `Subtype.ext (congrArg Subtype.val h1)` in `localRay_inj` unified too early (`a = b` expected) |
| 002 | exit 0, 0 warnings | Untyped `have h3 := congrArg Subtype.val h1`; std3 |
| 003 | exit 0, 0 warnings | Module docstring (`finalize.py`); std3 |

The official `StagePositiveInjection` source is byte-identical to run 003; one build, `-001`.
