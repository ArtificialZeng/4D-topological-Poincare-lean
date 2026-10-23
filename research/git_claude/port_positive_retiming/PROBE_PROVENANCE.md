# Probe provenance — CL-PORT-POSITIVE-RETIMING

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. Both runs are kept in `build/probes/`.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 1 | `positiveSquare.left_inv`: `congrArg Prod.fst h` was unified against the expected `Prod.ext` argument too early; `polar.invFun` was missing the `hR` argument of `polarInv` |
| 002 | exit 0 | fixed by binding each `congrArg` with an untyped `have` first, and by passing `polarInv R hR`; full target; std3 |

The official `PortPositiveRetiming` is run 002 with the module docstring added; one build, `-001`.
