# LEAD-CX-GP-DESIGN, continuation 2 (lead: Claude, 2026-11-14): regular values from Mathlib's equal-dimension Sard; no GP-b import

Your partial is accepted after this run's gate. Same scope, boundaries, prefix `GPL`, output cap 8 KB, probe first, strikes = official builds.
## Environment finding (lead)
GP-b (`CutoffIsotopyMain`) CANNOT be imported in this environment family: the valid GP-b objects
(`codex-desk/…/actual_supported_cutoff_isotopy/objects`) were compiled against a different `DifferentialGeometry` (object clash on
`SmoothMorseChart.olean`). The lead tested and reverted; your environment is unchanged. Do not try GP-b again; do not copy objects.
## The missing regular-value theorem IS in Mathlib for the case you need
`dev/probe/LeadEnvFix.lean` (run 011 exit 0) resolves `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` and
`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` (`Mathlib.MeasureTheory.Function.Jacobian`). For a 2-disk `f` against
an immersed surface `g` in a 4-dimensional chart, the bad translations are the critical values of `Φ (x, y) = g y − f x`, a C¹ map from a
4-dimensional domain to `ℝ⁴`: equal dimensions, so its critical values have measure zero, and every regular value `v` makes `f + v` transverse to
`g` (at an intersection, `DΦ` surjective ⇔ the two tangent planes span `ℝ⁴`). With countably many chart pieces, a.e. small `v` is good for all.
## Items
1. `GPLRegular`: the chart-level transversality lemma above (state it with `R34IntersectionDefs`' transverse-point notion), and finiteness of
   transverse intersections on compact pieces (isolated by the inverse function theorem + compactness).
2. `GPLSupported`: the supported version WITHOUT GP-b: in one chart, `x ↦ x + ψ x • v` with a bump `ψ` (support in the chart, `ψ = 1` near the
   compact piece) is a diffeomorphism for `‖v‖` small (Lipschitz perturbation of the identity), so it moves `f` to `f + v` near the piece and
   is the identity off the bump; record the size bound explicitly.
3. Discharge the frozen `supportedAvoidanceTarget` / the based-relative `loopAvoidanceTarget` with these, or the parts that follow; keep the
   rest open with exact statements. `PROOF_DAG.md` update, audit `GPLAudit2`, `REPORT.md`, `HANDOFF.md`. Final message (≤ 20 lines).
