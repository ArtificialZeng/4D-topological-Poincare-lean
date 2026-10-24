# Probe provenance — CL-SUPPORTED-AVOIDING-ISOTOPY-MILESTONE-REVIEW

This is a review scope: there are no official receipts and no new producer. Probes are scratch checks of concrete
doubts only.

**Runner.** `build/probes/probe.py`, copied from my accepted `actual_finite_chart_isotopy` runner with three changes:
- the scope path is this review scope;
- it reads `environment/probe_environment.json`;
- the RSS limit is 6 GiB.

Every run archives its source snapshot BEFORE running, as `runs/NNN-*.lean` plus `.log`.

**Environment.** `environment/probe_environment.json` holds the `lean` path and `LEAN_PATH` copied VERBATIM from root's
`research/git_codex/actual_finite_chart_avoiding_isotopy/environment/environment.json` at proof `9fa54d4a3`. The sealed
root and Claude objects are only read.

| run | result | purpose |
|---|---|---|
| 001-R1 | exit 0, 0 warnings, std3, 3.0 s | Check that `Ambient = ℂ×ℂ` by `rfl`, `‖p‖ = max ‖p.1‖ ‖p.2‖`, and that there is no `InnerProductSpace ℝ Ambient` instance (logged `NO_INNER_PRODUCT_INSTANCE_ON_AMBIENT`). Then `nonpos_refl` and `produced_nonpos_refl`: the real `finiteChartAvoidanceTarget_holds` yields `∀ t ≤ 0, H t = refl`. |

No run failed, and none was deleted.
