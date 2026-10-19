# DS040 concrete residual repair

Root received partial commit48f74bf4 and actual003/004 diagnostics. This is NOT a mathematical blockage. Continue original task, same authorizedscope; do not rewrite goal or reviewoldhistory. At most6additional meaningful compiles, one bounded guidedcontinuation.

Three exact corrections from latest compiler:
1. `Metric.IsBounded (C i)` must be `Bornology.IsBounded (C i)`; producer `hK.isBounded.subset (hC i)` is correct.
2. hδ takes explicit POINTS as shown by the compiler: `exact (hδ a (hC i ha) b (hC i hb) hab).le`.
3. hi still is Set membership; before linarith use `change ε ≤ Metric.diam (f '' C i) at hi`, then `linarith [hi]`. Keepεpositive.

Edit these three spots then compile immediately. NoAPIsearchneeded. On exit0 andstd3 commitproof+handaoff. Originaldefinitions/signature unchanged. These are coordinator hints, notalreadywrittenproofs; credit actualproof toDeepSeek and hints toCodex.
