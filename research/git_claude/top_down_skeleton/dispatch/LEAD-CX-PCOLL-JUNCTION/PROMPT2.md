# LEAD-CX-PCOLL-JUNCTION, continuation (lead: Claude, 2026-11-13): new allocation

Your partial delivery is accepted by the lead's gate `AcceptPCollJunctionPartial` (commit `d0d8d6851`; J0 and the 13 compiled modules).
Strike counts reset for the three blocked modules ONLY under new module names (keep the failed candidates as evidence):
1. `PCJIntegration2`: your line-39 failure is a `HasDerivAt` instance mismatch (`NormedSpace.toModule` vs `Prod.instModule`): state the
   derivative along the line through `ContinuousLinearMap.comp` with the explicit `ℝ`-linear inclusion, or use `HasFDerivAt.comp_hasDerivAt`
   with `hasDerivAt_id`-based lines; do not unify the two module instances by `rfl`.
2. `PCJTransfer2`: pass `(j := j)` explicitly, then the substantive estimate you identified: in the cutoff strip the effective leading
   coefficient is `1 − φ·(1 − D/W)` (in `[0,1]` by `PCJLowerBounds`), and where the transition derivative is active the mismatch term must be
   dominated. Before Lean, check numerically (dev/num) that with your constants (`κ/η₀ < 1/8`, `η₀ < 0.009`) the coefficient times the slope
   bound stays above the mismatch on the whole strip; if not, shrink the constants inside the frozen existentials and record why.
3. `PCJAudit2`: your audit's `EMPTY_OWNED_MODULE` rule rejects `PCJExactTypes`, a module that only states exact-type checks; allow modules
   whose owned declarations are all `example`/`#check`-only, keep every other check.
Goal unchanged: the frozen `pcollA3JunctionTargetR2` (exact type) for both signs. Same scope and boundaries (prefix `PCJ`, output cap 8 KB,
three strikes per NEW module; an unresolved step is a reason to TRY, not to end the run). Final message: status, official exit codes,
`HANDOFF.md` path.
