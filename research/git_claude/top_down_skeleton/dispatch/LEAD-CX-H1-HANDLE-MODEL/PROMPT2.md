# LEAD-CX-H1-HANDLE-MODEL, continuation (lead: Claude, 2026-11-13): the slope bound is already proved — import it

You struck out on `HMSlope` (three failed official builds). Stop work on that module: the bound is ALREADY PROVED by the independent
reviewer and is now importable here. The lead added the review objects to this scope's LEAN_PATH; `import RevHHR2Checks` compiles together
with `H1HandleTargetR2` (lead probe `dev/probe/LeadSlope.lean`, run 004, exit 0). Use, in namespace `RevHHSlope`:
- `RevHHSlope.deriv_bound (x : ℝ) : |deriv smoothTransition x| ≤ 45`,
- `RevHHSlope.beta_slope (s : ℝ) : |deriv Poincare4D.H1.Handle.beta s| < 1 / 4`,
- `RevHHSlope.mu1_partials (s : ℝ) : 0 < 1 + 2 * deriv Poincare4D.H1.Handle.beta s ∧ …` (the two derivative signs HA1 needs).
Leave your failed `HMSlope.lean` source in place (its failed receipts are evidence); do not build it again. Same scope and boundaries as the
original brief (prefix `HM`, output cap 8 KB, three strikes per module; an unresolved step is a reason to TRY, not to end the run).
Remaining:
1. HA2a: the cocore retraction (your `modelRetract_core` is done); then `modelRetractTarget` with its exact frozen type (`HMRetract2.lean`).
2. HA1 `handleNeatModelTarget` (`HMNeat*.lean`) from `mu1_partials`. Note: the re-review found HA1 needs a smooth inverse of each chart
   (C1); a revision 2.1 adding that inverse to `HandleModel` is being written. If HA1 as frozen in R2 cannot be proved without the inverse,
   prove everything up to that point as lemmas and state exactly which inverse fact is missing.
3. Re-run `HMAudit` over the passing modules (exclude `HMSlope`), `REPORT.md`, `HANDOFF.md`.
Final message: status per item, official exit codes, `HANDOFF.md` path.
