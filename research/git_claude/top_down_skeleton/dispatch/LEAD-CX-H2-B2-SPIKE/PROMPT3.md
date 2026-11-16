# LEAD-CX-H2-B2-SPIKE, continuation 3 (lead: Claude, 2026-11-16): finish the birth producer B2S4 (annular slope control), then B2S5's Euclidean core

Accepted (gate `AcceptH2B2Programme`, commit `4c37135ae0`): the frozen B2S1–B2S8, `b2_of_leaves`, the cubic model facts, the concentric-circle
lemma. `B2SBirthAnnulus` (three failed builds) and `B2SInventoryAudit` are EXCLUDED: never import them; new module names. Your five helper
candidates (`B2SWorkerTargets`) are being proved by five DeepSeek workers right now: do NOT prove them; you may assume their STATEMENTS only
through explicit hypotheses until the lead stages the objects. Environment: the `RadiusTarget` name collision is recorded; keep excluding the
affected inventory theorem. Same scope, boundaries, prefix `B2S`, output cap 8 KB, PROBE before every official build, strikes = official builds.
## B2S4: the slope control that failed — use a product cutoff with separated scales (check numerically in `dev/num/` first)
Model in coordinates `x = (x₁, x')`: `F(x) = x₁³ + (s₀ − χ(x)·(s₀ + s₁))·x₁ + Q(x')`, `Q` the fixed quadratic form of your `birth` (`|∇Q(x')| = 2|x'|`),
`χ(x) = χ₁(x₁)·χ₂(|x'|²)`, `χ₁ = 1` on `|x₁| ≤ a`, `0` off `|x₁| ≤ 2a`, `|χ₁'| ≤ c/a`; `χ₂ = 1` on `|x'| ≤ R`, `0` off `|x'| ≤ 2R`, `|∇χ₂| ≤ c/R`.
- Where `χ = 1`: the model with parameter `−s₁` (your proved critical points/indices). Where `χ = 0`: `x₁³ + s₀x₁ + Q`, `∂₁ = 3x₁² + s₀ > 0`.
- `x₁`-transition (`a ≤ |x₁| ≤ 2a`): `∂₁F ≥ 3a² + s₀ − (s₀+s₁) − (c/a)(s₀+s₁)(2a) = 3a² − s₁ − 2c(s₀+s₁) > 0` once `s₀ + s₁ ≤ a²/(1+2c)`.
- `x'`-transition (`R ≤ |x'| ≤ 2R`, `|x₁| ≤ 2a`): `|∇_{x'}F| ≥ 2R − (c/R)(s₀+s₁)(2a) > 0` once `(s₀+s₁)·a·c < R²`.
- Remaining region (`χ₂ = 1` or `0` with `|x₁| ≥ 2a`, or `|x'| ≥ 2R`): unchanged derivative, no critical point.
So for fixed `a, R` and `s₀, s₁` small all inequalities hold: state the constants explicitly, prove the two transition bounds as separate
lemmas (`B2SBirthSlopeX`, `B2SBirthSlopeT`), then `B2SBirthNoCrit` (no critical point outside the two model points) and the producer
`B2SBirth` in the frozen B2S4 form. The coordinate change making a regular function equal to `x₁³ + s₀x₁ + Q(x')` (`x ↦ (h(x), x')` with
`∂₁h > 0`) is a separate small module (`B2SBirthChart`).
## Then
The Euclidean core of B2S5 (generic disk with separated radii at double points): state exactly which general-position statement you need
(the accepted chart-level layer is in `codex/research/git_codex/lead_row4_general_position`: `exists_small_finite_transverse`,
`diskTransversalityTarget_holds`, `c1_sheet_stability`; it is in another environment family — list the statements you need re-proved here
or imported, do not copy objects), and prove what is local to this scope.
Audit `B2SAudit2`, `PROOF_DAG.md` (new 40–70-line helper candidates with exact Props in a NEW file `B2SWorkerTargets2.lean`), `REPORT.md`,
`HANDOFF.md`. Final message (≤ 20 lines).
