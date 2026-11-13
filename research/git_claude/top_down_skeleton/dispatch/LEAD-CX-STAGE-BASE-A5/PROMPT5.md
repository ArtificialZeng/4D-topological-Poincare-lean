# LEAD-CX-STAGE-BASE-A5, continuation 5 (lead: Claude, 2026-11-14): parent compatibility over junction-certified collars

Accepted by the lead's gate `AcceptStageBaseA5R3` (commit `99e7db8ac`): the certified base, the child family, the reduction
`CollarResidualTargetR3 ↔ ParentCompatibilityTargetR3`, the parent facts and the conditional terminals. Same scope, boundaries and prefix
(`SBA5`). HARD OUTPUT CAP 8 KB (two of your inspections exceeded it last run: use `grep -n`/`sed -n` ≤ 60 lines, `tail -20`).
Strikes count OFFICIAL builds only; a failed probe is not a strike (your `SBA5R3ParentExtension` stopped after three PROBES — that was
too early). An unresolved step is a reason to TRY, not to end the run.

## News
- `junctionUniformTarget_holds` and `pcollA3JunctionTargetR2_holds` are PROVED (gate `AcceptPCollJunctionUniform`, scope
  `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_junction`, module `PCJJunctionUniform3`). You do not need to
  import them for the items below.
- Lead decision (why `ParentCompatibilityTargetR3` is the wrong target): it asks compatibility for a collar `P` taken from an ARBITRARY given
  `Halves s`. The junction certificate (smoothness, injectivity, invertible derivative of `jPolarR2` up to depth 0) holds only for the junction
  worker's `η₀` and for profiles with `L ≤ c`, `κ ≤ c η₀`, and an arbitrary `ParentCollarR2` has its own `η₀` and a profile with Lipschitz `1/4`.
  Near depth-0 cone points the inverse transition needs that invertible derivative, so the R3 target is probably false for some `P`.
  Your profile-localization attempt was a workaround for exactly this; drop it. Instead the collar carries its certificate, and the A2 worker
  will produce certified collars.

## Items (in order; `HANDOFF.md` after each)
1. FREEZE (new files; `STATEMENT_FREEZE_R4.sha256` over both; never edit them afterwards):
   - `SBA5R4Certified.lean`, importing ONLY `PCollStatementsR2` (so the A2 worker can import it):
     ```
     def ParentJunctionCertified {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ} (P : ParentCollarR2 sign k N) : Prop :=
       ∃ ρ : ℝ, ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ ∧ ρ < 1 / 16 ∧ ∀ j : Bool,
         ContDiffOn ℝ ∞ (jPolarR2 (sign k) j P.lam P.η₀) (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀) ∧
         InjOn (jPolarR2 (sign k) j P.lam P.η₀) (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ ∩ {q | q.1.im ≤ 0}) ∧
         (∀ q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ ∩ {q | q.1.im ≤ 0},
           (fderiv ℝ (jPolarR2 (sign k) j P.lam P.η₀) q).IsInvertible) ∧
         IsOpen (jPolarR2 (sign k) j P.lam P.η₀ '' (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ ∩ {q | q.1.im < 0}))
     def pcollA2CertifiedTargetR2 : Prop :=
       ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ), 0 < ε₀ →
         ∃ P : ParentCollarR2 sign k N, P.ε ≤ ε₀ ∧ ParentJunctionCertified P
     theorem pcollA2TargetR2_of_certified : pcollA2CertifiedTargetR2 → pcollA2TargetR2
     ```
     (Use the namespace `Poincare4D.ParentCollarLead`. If an argument order or a name differs from the frozen definitions in
     `PCollStatementsR2.lean`, follow the frozen file and record the difference in `HANDOFF.md`. Check `ParentJunctionCertified` is
     satisfiable in spirit: it is exactly the frozen junction body at `P`'s own `η₀` and profile.)
   - `SBA5R4Statements.lean`:
     ```
     def ParentCompatibilityTargetR4 : Prop :=
       ∀ (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) (s : SeamIndex T m) (P : R2.Parent s), ParentJunctionCertified P →
         ∃ Q : ParentCharts s (concreteHalves s P), ∀ τ j, Compat (Q.chart τ) ((baseOfA1Certified T m hA1).chart j)
     ```
     (same `Compat`, `ParentCharts`, `concreteHalves`, `baseOfA1Certified` as R3; the proved suppliers `pcollCornerSmoothTarget_holds`,
     `pcollA3OutsideTarget_holds`, `pcollParentHalfTargetR2_holds` are used directly, not as hypotheses.)
2. `SBA5R4Assembly`: `smoothStage_of_A2certified_and_parentR4 : pcollA2CertifiedTargetR2 → ParentCompatibilityTargetR4 → smoothStageTarget`
   (thread the certified collar of each seam into its `Halves`; reuse `smoothStage_of_targets`, `singleSeamRoundingTarget_holds`, the child
   family and openness exactly as in `SBA5AssemblyR3`).
3. PROVE `parentCompatibilityTargetR4_holds` (the main work; modules ≤ 400 lines, new names, probe first). Route:
   - The parent chart `Q.chart τ` is, on its source, the inverse of `glued s H ∘ coords⁻¹` with `coords q = (−q.1.im, q.1.re, q.2.re, q.2.im)`
     (`ParentCharts.apply`). So each transition is `base_j ∘ G ∘ coords⁻¹` and its inverse, with `G` the collar map of `P`.
   - Split the parent side by phase into the pieces of `P`'s pinned formulas (`local_formula`, `cone_formula`, `outside_formula`; core and
     periodicity as in your `SBA5R3ParentFacts`). On the local piece use `pcollCornerSmoothTarget_holds`, on the outside piece
     `pcollA3OutsideTarget_holds`, at negative depth `P.smooth_neg`, and on the cone pieces the certificate: `ContDiffOn` on the OPEN box
     (which contains points with `im > 0`) plus the invertible derivative at every point with `im ≤ 0` gives, by Mathlib's inverse function
     theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`), a smooth inverse at depth-0 points too.
   - Then transport over the five A1 shapes and the canonical charts exactly as you did for the child (`SBA5R3ChildRaw`,
     `SBA5R3ChildTransport`): mirror those modules for the parent.
4. `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget` (no other hypothesis). Throwing audit `SBA5AuditR4`,
   `REPORT.md`, `HANDOFF.md`.
Final message (≤ 30 lines): status per item, official exit codes, exact hypothesis list of the final theorem, `HANDOFF.md` path.
