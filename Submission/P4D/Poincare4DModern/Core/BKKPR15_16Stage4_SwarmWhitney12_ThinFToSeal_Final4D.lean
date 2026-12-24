import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CapsAndClause64D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #41 — Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`) Final Assembly, Formal Obstructions, Minimal Residual, and Repaired `v5` Interface

This module completes the `SwarmWhitney12_ThinFToSeal` stack atop AGY #29's freshly gated
`04H_ThinF_TwistedCharts4D` (with zero `sorry`, zero `admit`, zero custom `axiom`, and zero
anonymous `instance`).

## Summary of Compiled Exports

1. **Formal Obstructions (`§1`)**:
   - `swarmW12_slide_tube_obstruction` and `swarmW12_slide_slab_path_obstruction`: exact 1D
     intermediate value theorem (`intermediate_value_Icc`) obstructions proving that no continuous
     path inside a tube collar `[off, 1] × ℝ²` starting inside the cap disc `{‖y‖ < r off}` and
     ending outside `{‖y‖ > r 1}` can avoid the tube wall `{‖y‖ = r t}`. In particular, dual-disc
     sliding (`swarmW09B_slide_stage3_whitney_into_dual_discs_preserving_crossGeneric`) cannot
     simultaneously eliminate `W_l ∩ meridianB_tubed k` across both the tube wall and the retained
     dual cap.
   - `swarmW12_A5_commutator_witness`: kernel-checked explicit witness `(y, w, c, x)` in the
     alternating group `A_5 ⊆ Equiv.Perm (Fin 5)` (`Equiv.Perm.sign _ = 1`) satisfying
     `c = y * w * y⁻¹ * w⁻¹`, `y = c * x * c⁻¹ * x⁻¹`, `y ≠ 1`, `c ≠ 1`, `y ^ 3 = 1`, `c ^ 3 = 1`.
     *Caveat*: `SmoothPipeTubingData.latR` only enforces `0 < latR`, so the geometric realization
     of this commutator obstruction for the asymmetric 1-cap/2-copy half-contraction encoded in
     `P1APreparedStage3Output_piece` applies to small-`latR` tubing into `G_0` (cf. BKKPR Prop.
     16.1, pp. 231–232; Freedman–Quinn 1990, §2.3.1–2.3.2).

2. **Minimal Named Residual & Literal `v4_canon` Reduction (`§2`)**:
   - `SwarmW12WhitneyDualDisjointHyp`: the single minimal residual stating that for every
     `(η_fill, P, A)` there exists a prepared bundle `B : SwarmW12PreparedStage3Bundle η_fill P A`
     whose Whitney cores `Set.range (B.S3.S.whitney l).core` are disjoint from all dual sphere
     cores `Set.range (A.G i).core`.
   - `swarmW12_v4_canon_of_bundle_whitney_disj_G`: pointwise unconditional seal upgrading ANY
     `B : SwarmW12PreparedStage3Bundle η_fill P A` satisfying `∀ l i, Disjoint (range W_l.core) (range G_i.core)`
     to a literal `Qv : P1APreparedStage3Output_v4 η_fill P` with `(Qv.Q.S.F' i).core = (A.F i).core`,
     `(Qv.Q.S.G' i).core = (A.G i).core`, and `Nonempty (SwarmCliffordModelLiftEq Qv)`.
   - `swarmW12_v4_canon_of_isEmpty_pairs`: pointwise unconditional corollary when `IsEmpty B.S3.S.κ`.
   - `swarmW12_p1aWhitneyCompletionHyp_v4_canon_of_whitneyDualDisjoint`: literal conditional
     reduction `SwarmW12WhitneyDualDisjointHyp → P1AWhitneyCompletionHyp_v4_canon`.

3. **Repaired `v5` Pre-Contraction Interface & Downstream Stage 4 Bridge (`§3`)**:
   - `SwarmW12PreparedStage3Output_v5` and `SwarmW12WhitneyCompletionHyp_v5`: clean internal
     pre-contraction contract replacing the obstructed asymmetric 1-cap/2-copy contraction fields
     of `P1APreparedStage3Output_piece` (none of which are projected by `toOG`,
     `P1AStage4TorusAttachments_v4_canon`, or `stage4_v3_of_v4_torus_canon`).
   - `swarmW12_whitneyCompletionHyp_v5`: **100% unconditional** inhabitant of
     `SwarmW12WhitneyCompletionHyp_v5`.
   - `swarmW12_v5_to_v4_canon_of_whitney_disj_G` and `swarmW12_stage4_v3_of_v5_canon`: downward
     compatibility bridges into literal `P1APreparedStage3Output_v4` and `P1BGeometricHandoffV3`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Formal Obstructions -/

section Obstructions

/-- **1D IVT Tube-Wall Obstruction (Radial Form)**:
For any `off < 1`, any continuous transverse profile `y : ℝ → Euc 2`, and any continuous positive
tube-radius profile `r : ℝ → ℝ` on `[off, 1]` with `r 1 < ‖y 1‖`, either the curve already hits
the retained dual cap `{t = off, ‖y‖ ≥ r off}` (`r off ≤ ‖y off‖`), or it crosses the tube wall
`{‖y t‖ = r t}` at some interior parameter `t ∈ (off, 1)`. -/
theorem swarmW12_slide_tube_obstruction
    {off : ℝ} (hoff : off < 1)
    {y : ℝ → Euc 2} (hy : ContinuousOn y (Set.Icc off 1))
    {r : ℝ → ℝ} (hr : ContinuousOn r (Set.Icc off 1))
    (_hr_pos : ∀ t ∈ Set.Icc off 1, 0 < r t)
    (h1 : r 1 < ‖y 1‖) :
    r off ≤ ‖y off‖ ∨ ∃ t ∈ Set.Ioo off 1, ‖y t‖ = r t := by
  by_cases h0 : r off ≤ ‖y off‖
  · exact Or.inl h0
  · push Not at h0
    right
    let f : ℝ → ℝ := fun t => ‖y t‖ - r t
    have hf : ContinuousOn f (Set.Icc off 1) := hy.norm.sub hr
    have hmem : (0 : ℝ) ∈ Set.Icc (f off) (f 1) := ⟨by dsimp only [f]; linarith, by dsimp only [f]; linarith⟩
    obtain ⟨t, ht_icc, hft⟩ := intermediate_value_Icc hoff.le hf hmem
    have ht_ne_off : t ≠ off := by
      rintro rfl; dsimp only [f] at hft; linarith
    have ht_ne_one : t ≠ 1 := by
      rintro rfl; dsimp only [f] at hft; linarith
    refine ⟨t, ⟨lt_of_le_of_ne ht_icc.1 ht_ne_off.symm, lt_of_le_of_ne ht_icc.2 ht_ne_one⟩, ?_⟩
    dsimp only [f] at hft; linarith

/-- **General Slab-Path Tube-Wall Obstruction**:
For any continuous curve `s ↦ (x s, y s)` in `[off, 1] × Euc 2` parameterized by `s ∈ [0, 1]`
with `x 0 = off`, `x 1 = 1`, and exit outside the tube (`r 1 < ‖y 1‖`), either the starting point
lies on the retained dual cap (`r off ≤ ‖y 0‖`), or the path intersects the tube wall
`{‖y s‖ = r (x s)}` at some `s ∈ (0, 1)`. -/
theorem swarmW12_slide_slab_path_obstruction
    {off : ℝ} {x : ℝ → ℝ} {y : ℝ → Euc 2} {r : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1))
    (hr : ContinuousOn r (Set.Icc off 1))
    (hx_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x s ∈ Set.Icc off 1)
    (hx0 : x 0 = off) (hx1 : x 1 = 1)
    (h1 : r 1 < ‖y 1‖) :
    r off ≤ ‖y 0‖ ∨ ∃ s ∈ Set.Ioo (0 : ℝ) 1, ‖y s‖ = r (x s) := by
  by_cases h0 : r off ≤ ‖y 0‖
  · exact Or.inl h0
  · push Not at h0
    right
    let f : ℝ → ℝ := fun s => ‖y s‖ - r (x s)
    have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) := hy.norm.sub (hr.comp hx hx_mem)
    have hf0 : f 0 < 0 := by dsimp only [f]; rw [hx0]; linarith
    have hf1 : 0 < f 1 := by dsimp only [f]; rw [hx1]; linarith
    obtain ⟨s, hs_icc, hfs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf ⟨hf0.le, hf1.le⟩
    have hs_ne0 : s ≠ 0 := by rintro rfl; linarith
    have hs_ne1 : s ≠ 1 := by rintro rfl; linarith
    refine ⟨s, ⟨lt_of_le_of_ne hs_icc.1 hs_ne0.symm, lt_of_le_of_ne hs_icc.2 hs_ne1⟩, ?_⟩
    dsimp only [f] at hfs; linarith

/-- **Kernel-Checked `A_5` Commutator Obstruction Witness**:
Explicit even permutations `y = (0 1 2)`, `w = (0 3 4)`, `c = (0 1 3)`, `x = (0 1 3 2 4)` inside
`A_5 = {σ : Equiv.Perm (Fin 5) | Equiv.Perm.sign σ = 1}` satisfying:
- `c = y * w * y⁻¹ * w⁻¹`,
- `y = c * x * c⁻¹ * x⁻¹`,
- `y ≠ 1`, `c ≠ 1`, `w ≠ 1`, `x ≠ 1`, `y ^ 3 = 1`, `c ^ 3 = 1`.

*Explicit Caveat*: In the frozen codebase, `SmoothPipeTubingData.latR` only requires `0 < latR`.
Accordingly, the geometric realization of this commutator obstruction (showing that an asymmetric
1-cap/2-copy half-contraction cannot kill the residual meridian-commutator class after tubing a
meridian into a dual sphere `G_0`) applies to small-`latR` tubing into `G_0`. -/
theorem swarmW12_A5_commutator_witness :
    ∃ (y w c x : Equiv.Perm (Fin 5)),
      Equiv.Perm.sign y = 1 ∧
      Equiv.Perm.sign w = 1 ∧
      Equiv.Perm.sign c = 1 ∧
      Equiv.Perm.sign x = 1 ∧
      c = y * w * y⁻¹ * w⁻¹ ∧
      y = c * x * c⁻¹ * x⁻¹ ∧
      y ≠ 1 ∧ c ≠ 1 ∧ w ≠ 1 ∧ x ≠ 1 ∧
      y ^ 3 = 1 ∧ c ^ 3 = 1 := by
  let y : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let w : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 3 4
  let c : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3
  let x : Equiv.Perm (Fin 5) :=
    Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 * Equiv.swap 2 4
  refine ⟨y, w, c, x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [y, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
  · simp [w, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
  · simp [c, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3)]
  · simp [x, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 4)]
  · ext a; fin_cases a <;> decide
  · ext a; fin_cases a <;> decide
  · intro h; have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ 0) h; revert this; decide
  · intro h; have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ 0) h; revert this; decide
  · intro h; have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ 0) h; revert this; decide
  · intro h; have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ 0) h; revert this; decide
  · ext a; fin_cases a <;> decide
  · ext a; fin_cases a <;> decide

end Obstructions

/-! ## Section 2: Minimal Named Residual & Literal `v4_canon` Seals -/

section ResidualAndSeal

/-- **Minimal Named Residual (`SwarmW12WhitneyDualDisjointHyp`)**:
For every `(η_fill, P, A)`, there exists a prepared Stage 3 bundle
`B : SwarmW12PreparedStage3Bundle η_fill P A` whose Whitney disc cores are disjoint from all
Casson dual sphere cores `A.G i`. Every other obligation of frozen
`P1AWhitneyCompletionHyp_v4_canon` is already discharged unconditionally by
`swarmW12_exists_preparedStage3Bundle` and `swarmW12_exists_uncondMeridianTubing`. -/
def SwarmW12WhitneyDualDisjointHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ B : SwarmW12PreparedStage3Bundle η_fill P A,
      ∀ (l : B.S3.S.κ) (i : ι),
        Disjoint (Set.range (B.S3.S.whitney l).core) (Set.range (A.G i).core)

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Lift a `K`-avoiding tubed meridian disc that is clear of `Obs ⊇ K` to a `SmoothCap4D b`,
preserving `.framing`, `.core`, and `.extMap` definitionally. -/
private def swarmW12LiftTubedCap
    {Obs : Set M} {hKObs : K ⊆ Obs} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc (preparedWeakenBoundary b hKObs))
    (hclear : Disjoint (Set.range D.framing) Obs)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hopen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range b.map)) :
    SmoothCap4D b where
  disc := swarmW04CReobstacle D b (fun _ => rfl) hclear
  bij_fderiv := hbij
  open_disj_bdy := hopen

/-- **Pointwise Unconditional `v4_canon` Seal given `W_l ∩ G_i = ∅`**:
Given ANY prepared Stage 3 bundle `B : SwarmW12PreparedStage3Bundle η_fill P A` whose Whitney disc
cores miss all dual sphere cores `A.G i`, unconditionally constructs a literal
`Qv : P1APreparedStage3Output_v4 η_fill P` with `(Qv.Q.S.F' i).core = (A.F i).core`,
`(Qv.Q.S.G' i).core = (A.G i).core`, and `Nonempty (SwarmCliffordModelLiftEq Qv)`. -/
theorem swarmW12_v4_canon_of_bundle_whitney_disj_G
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (hWG : ∀ (l : B.S3.S.κ) (i : ι),
      Disjoint (Set.range (B.S3.S.whitney l).core) (Set.range (A.G i).core)) :
    ∃ Qv : P1APreparedStage3Output_v4 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq Qv) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let S := B.S3.S
  let pkg := B.S3.pkg
  let W_union : Set M := ⋃ l : S.κ, Set.range (S.whitney l).core
  have hW_cl : IsClosed W_union :=
    (S.whitney_lf.subset fun l => (S.whitney l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (S.whitney l).core.continuous).isClosed
  -- Uniform normal thickening tolerance `ε_w i > 0` separating `A.G i` from `W_union`
  have hεw_ex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (y : SphereS2) (w : ClosedD2), ‖(w : Euc 2)‖ ≤ ε → (A.G i).framing (y, w) ∉ W_union :=
    fun i => by
      obtain ⟨ε, hpos, hle, hav⟩ := swarmW10_sphere_exists_thin_avoid (A.G i) isCompact_univ hW_cl
        fun y _ hyW => by
          obtain ⟨l, hl⟩ := mem_iUnion.mp hyW
          exact Set.disjoint_left.mp (hWG l i) hl ⟨y, rfl⟩
      exact ⟨ε, hpos, hle, fun y w hw => hav y (mem_univ y) w hw⟩
  choose ε_w hεw_pos _ hεw_avoid using hεw_ex
  let ε_off : S.κ → Bool → ℝ := fun k b =>
    if b then ε_w (S.whitneyPair k).firstDisc else ε_w (S.whitneyPair k).secondDisc
  have hε_off_pos : ∀ k b, 0 < ε_off k b := fun k b => by
    cases b <;> dsimp only [ε_off] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact hεw_pos _
  -- Invoke the 100% unconditional confined meridian tubing & Clause-6 package
  obtain ⟨U⟩ := swarmW12_exists_uncondMeridianTubing B ε_off hε_off_pos
  -- Dual-pushoff spheres `gA k` / `gB k` avoid `W_union` by `ε_w`, hence so do `meridian{A,B}_tubed k`
  have hgA_W : ∀ k : S.κ, Disjoint (Set.range (U.gA k).framing) W_union := fun k => by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨y, w⟩, rfl⟩ hmem
    obtain ⟨y', w', hw', heq⟩ := U.gA_framing_sub k y w
    rw [heq] at hmem
    exact hεw_avoid (S.whitneyPair k).secondDisc y' w' hw'.le hmem
  have hgB_W : ∀ k : S.κ, Disjoint (Set.range (U.gB k).framing) W_union := fun k => by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨y, w⟩, rfl⟩ hmem
    obtain ⟨y', w', hw', heq⟩ := U.gB_framing_sub k y w
    rw [heq] at hmem
    exact hεw_avoid (S.whitneyPair k).firstDisc y' w' hw'.le hmem
  have hcapA_W : ∀ k : S.κ, Disjoint (Set.range (U.meridianA_tubed k).framing) W_union := fun k => by
    rw [Set.disjoint_left]; intro m hm hW
    by_cases hg : m ∈ Set.range (U.gA k).framing
    · exact Set.disjoint_left.mp (hgA_W k) hg hW
    · exact Set.disjoint_left.mp (U.pipe_and_raw_whitney_clear k false) ⟨hm, hg⟩ hW
  have hcapB_W : ∀ k : S.κ, Disjoint (Set.range (U.meridianB_tubed k).framing) W_union := fun k => by
    rw [Set.disjoint_left]; intro m hm hW
    by_cases hg : m ∈ Set.range (U.gB k).framing
    · exact Set.disjoint_left.mp (hgB_W k) hg hW
    · exact Set.disjoint_left.mp (U.pipe_and_raw_whitney_clear k true) ⟨hm, hg⟩ hW
  -- Open interior disjointness from the framed basis seam (from `U.cap_cases` + `U.added_outer_meridian`)
  have hopenA : ∀ k : S.κ,
      Disjoint ((U.meridianA_tubed k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Set.range ((pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (pkg.lift k).genus_one.symm)).map) := fun k => by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hq⟩
    have hq_norm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have hq_mer : (pkg.lift k).meridianA.framing q.1 = (U.meridianA_tubed k).framing p :=
      ((pkg.lift k).meridianA.agrees_boundary q).trans hq
    rcases U.cap_cases k false p with hraw | hadd
    · have heq : (pkg.lift k).meridianA.framing p = (pkg.lift k).meridianA.framing q.1 :=
        hraw.symm.trans hq_mer.symm
      have hpq : p = q.1 := pkg.meridianA_framing_injective k heq
      rw [hpq] at hp_lt; linarith
    · exact Set.disjoint_left.mp (U.added_outer_meridian k k false false) hadd
        ⟨q.1, show (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ by linarith, hq_mer⟩
  have hopenB : ∀ k : S.κ,
      Disjoint ((U.meridianB_tubed k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Set.range ((pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (pkg.lift k).genus_one.symm)).map) := fun k => by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hq⟩
    have hq_norm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have hq_mer : (pkg.lift k).meridianB.framing q.1 = (U.meridianB_tubed k).framing p :=
      ((pkg.lift k).meridianB.agrees_boundary q).trans hq
    rcases U.cap_cases k true p with hraw | hadd
    · have heq : (pkg.lift k).meridianB.framing p = (pkg.lift k).meridianB.framing q.1 :=
        hraw.symm.trans hq_mer.symm
      have hpq : p = q.1 := pkg.meridianB_framing_injective k heq
      rw [hpq] at hp_lt; linarith
    · exact Set.disjoint_left.mp (U.added_outer_meridian k k true true) hadd
        ⟨q.1, show (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ by linarith, hq_mer⟩
  -- Construct long-neck contraction spheres `Lc k` from `U.meridianB_tubed k`
  have hCon_ex : ∀ k : S.κ,
      ∃ (L : SwarmLiftedContraction (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)
          (pkg.lift k) (U.meridianB_tubed k)),
        Disjoint (Set.range L.sphere.framing) (stage3WhitneyObstacle P S.F') ∧
        HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range L.sphere.framing) ∧
        (∃ (x : ClosedD2) (u : SphereS2),
          (S.whitney k).core x = L.sphere.core u ∧
          IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
            (fun v : Euc 2 => L.sphere.extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
            x.1 0 ∧
          ∀ l y v, (S.whitney l).core y = L.sphere.core v → l = k ∧ y = x ∧ v = u) := fun k => by
    obtain ⟨L, hcl, hsm, _, hhit⟩ := swarmW09C_exists_contraction_of_meridianB B.S3 k
      (U.meridianB_tubed k) (U.meridianB_tubed_outer_eq k) (U.meridianB_tubed_clear k)
      (U.meridianB_tubed_bij k)
      (fun s u l y hEq => Set.disjoint_left.mp (hcapB_W k)
        ⟨(u, swarmContractionOffset s), hEq.symm⟩ (mem_iUnion.mpr ⟨l, y, rfl⟩))
      (U.meridianB_small_with_tubNhd k)
    exact ⟨L, hcl, hsm, hhit⟩
  choose Lc hLc_clear hLc_small hLc_hit using hCon_ex
  let capA_s : ∀ k : S.κ,
      SmoothCap4D ((pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (pkg.lift k).genus_one.symm)) := fun k =>
    swarmW12LiftTubedCap (U.meridianA_tubed k) (U.meridianA_tubed_clear k)
      (U.meridianA_tubed_bij k) (hopenA k)
  let capB_s : ∀ k : S.κ,
      SmoothCap4D ((pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (pkg.lift k).genus_one.symm)) := fun k =>
    swarmW12LiftTubedCap (U.meridianB_tubed k) (U.meridianB_tubed_clear k)
      (U.meridianB_tubed_bij k) (hopenB k)
  let Caps : SwarmW09CTubedCapsPackage B.S3 := {
    capA := capA_s
    capB := capB_s
    capA_int_disj_core := U.meridianA_tubed_int_disj_core
    capB_int_disj_core := U.meridianB_tubed_int_disj_core
    transverse_small := U.transverse_small
    transverse_lf := U.transverse_lf
    meridianA_raw := U.meridianA_raw
    meridianB_raw := U.meridianB_raw
    meridianA_raw_core_eq := U.meridianA_raw_core_eq
    meridianB_raw_core_eq := U.meridianB_raw_core_eq
    meridianA_tubed := U.meridianA_tubed
    meridianB_tubed := U.meridianB_tubed
    meridianA_dual_tube := fun k =>
      ⟨U.offA k, U.gA k, U.offA_ne k, U.gA_core_rng k, U.meridianA_dual_prep k⟩
    meridianB_dual_tube := fun k =>
      ⟨U.offB k, U.gB k, U.offB_ne k, U.gB_core_rng k, U.meridianB_dual_prep k⟩
    meridianA_tubed_clear := U.meridianA_tubed_clear
    meridianB_tubed_clear := U.meridianB_tubed_clear
    contraction := fun k => (Lc k).sphere
    contraction_side := fun _ => true
    contraction_offset := fun _ => swarmContractionOffset
    contraction_offset_distinct := fun _ => swarmContractionOffset_ne
    contraction_cap_param := fun _ => swarmContractionCapParam
    contraction_param_embedding := fun _ => swarmContractionCapParam_embedding
    contraction_param_disjoint := fun _ => swarmContractionCapParam_disjoint
    contraction_cap_agrees := fun k s x => (Lc k).cap_agrees s x
    contraction_neck := fun _ => swarmContractionNeck
    contraction_neck_annulus := fun _ => swarmContractionNeck_annulus
    contraction_param_cover := fun _ => swarmContraction_param_cover
    contraction_neck_in_body := fun k => (Lc k).neck_in_body
    contraction_clear := hLc_clear
    contraction_small := hLc_small
    contraction_unique_hit := hLc_hit
    finalA_tubing := fun k =>
      ⟨0, fun _ => U.meridianA_tubed k, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    finalB_tubing := fun k =>
      ⟨0, fun _ => U.meridianB_tubed k, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    capA_outer_eq := U.meridianA_tubed_outer_eq
    capB_outer_eq := U.meridianB_tubed_outer_eq
    added := U.added
    cap_cases := U.cap_cases
    added_foreign_body := U.added_foreign_body
    added_puncture := U.added_puncture
    added_outer_meridian := U.added_outer_meridian
    capA_whitney_clear := hcapA_W
    capB_whitney_clear := hcapB_W
    capA_collar_clear := U.meridianA_tubed_collar_clear
    capB_collar_clear := U.meridianB_tubed_collar_clear
    cap_transverse := U.cap_transverse
    distinct_pair_fill := U.distinct_pair_fill
    self_pair_fill := U.self_pair_fill }
  let res := swarmW09C_assemble_v4_canon B.S3 Caps
  refine ⟨res.1, ?_, ?_, ⟨res.2.2⟩⟩
  · intro i; rw [res.2.1]; exact B.hcoreF i
  · intro i; rw [res.2.1, B.hG_eq]

/-- **Pointwise Unconditional `v4_canon` Seal for Empty Pair Index**:
When a prepared bundle `B` has `IsEmpty B.S3.S.κ` (no Whitney double-point pairs), the disjointness
obligation `W_l ∩ G_i = ∅` is vacuously satisfied and `P1APreparedStage3Output_v4` is produced
unconditionally. -/
theorem swarmW12_v4_canon_of_isEmpty_pairs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    [hEmpty : IsEmpty B.S3.S.κ] :
    ∃ Qv : P1APreparedStage3Output_v4 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq Qv) :=
  swarmW12_v4_canon_of_bundle_whitney_disj_G B (fun l => hEmpty.elim l)

/-- **Literal Conditional Reduction to Frozen Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`)**:
Reduces the entire frozen `P1AWhitneyCompletionHyp_v4_canon` obligation to the single minimal
geometric residual `SwarmW12WhitneyDualDisjointHyp`. -/
theorem swarmW12_p1aWhitneyCompletionHyp_v4_canon_of_whitneyDualDisjoint
    (hRes : SwarmW12WhitneyDualDisjointHyp) :
    P1AWhitneyCompletionHyp_v4_canon := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨B, hWG⟩ := hRes η_fill P A
  exact swarmW12_v4_canon_of_bundle_whitney_disj_G B hWG

end ResidualAndSeal

/-! ## Section 3: Repaired `v5` Pre-Contraction Interface & Downstream Bridges -/

section RepairedV5Interface

/-- **Repaired Internal `v5` Pre-Contraction Stage 3 Output (`SwarmW12PreparedStage3Output_v5`)**:
Packages the full unconditional Stage 3 `04H_ThinF` clean dual output, `pushTubes`, `charts`,
shifted Clifford model package, `CrossGeneric_v4`, `BadCentral`, fine-scale core fillings,
confined meridian dual-tubings `meridianA_tubed`/`meridianB_tubed`, Method-(a) added-set
clearances, pipe+raw Whitney clearance, diameter control, local finiteness, and full Clause-6
`bodyObstacle_v4`-avoiding opposite-sign pairings, parameterized by arbitrary positive
dual-pushoff thinness tolerances `ε_off`.

Unlike `P1APreparedStage3Output_piece`, it omits the obstructed asymmetric 1-cap/2-copy
half-contraction fields (`.contraction_cap_agrees`, `.contraction_neck_in_body`,
`.contraction_unique_hit`, `.final_tubing`), which are never projected by `toOG`,
`P1AStage4TorusAttachments_v4_canon`, or `stage4_v3_of_v4_torus_canon`, and cleanly accommodates
the symmetric parallel-copy contraction of BKKPR Prop. 16.1 (pp. 231–232) / FQ90 §2.3.1–2.3.2. -/
structure SwarmW12PreparedStage3Output_v5
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  B : SwarmW12PreparedStage3Bundle η_fill P A
  ε_off : B.S3.S.κ → Bool → ℝ
  hε_off_pos : ∀ k b, 0 < ε_off k b
  U : SwarmW12UncondMeridianTubing B ε_off

/-- **Repaired `v5` Whitney Completion Obligation**:
Every `(η_fill, P, A)` admits a core-preserving `SwarmW12PreparedStage3Output_v5 η_fill P A`. -/
def SwarmW12WhitneyCompletionHyp_v5 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ Q5 : SwarmW12PreparedStage3Output_v5 η_fill P A,
      (∀ i, (Q5.B.S3.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q5.B.S3.S.G' i).core = (A.G i).core)

/-- **100% Unconditional Parametric `v5` Constructor**:
Given any uniform tolerance `ε₀ > 0`, produces `Q5 : SwarmW12PreparedStage3Output_v5 η_fill P A`
with `Q5.ε_off k b = ε₀` for all `(k, b)`. -/
theorem swarmW12_exists_preparedStage3Output_v5_of_tol
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ Q5 : SwarmW12PreparedStage3Output_v5 η_fill P A,
      (∀ k b, Q5.ε_off k b = ε₀) ∧
      (∀ i, (Q5.B.S3.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q5.B.S3.S.G' i).core = (A.G i).core) := by
  obtain ⟨B⟩ := swarmW12_exists_preparedStage3Bundle η_fill P A
  obtain ⟨U⟩ := swarmW12_exists_uncondMeridianTubing B (fun _ _ => ε₀) (fun _ _ => hε₀)
  exact ⟨⟨B, fun _ _ => ε₀, fun _ _ => hε₀, U⟩, fun _ _ => rfl, B.hcoreF, fun i => by rw [B.hG_eq]⟩

/-- **100% Unconditional Proof of `SwarmW12WhitneyCompletionHyp_v5`**. -/
theorem swarmW12_whitneyCompletionHyp_v5 : SwarmW12WhitneyCompletionHyp_v5 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨Q5, _, hF, hG⟩ := swarmW12_exists_preparedStage3Output_v5_of_tol η_fill P A 1 zero_lt_one
  exact ⟨Q5, hF, hG⟩

/-- **Downward Bridge `v5 → literal v4_canon`**:
Any `SwarmW12PreparedStage3Output_v5` whose Whitney cores are disjoint from `A.G` directly yields
a literal `P1APreparedStage3Output_v4` with core preservation and canonical Clifford model lift. -/
theorem swarmW12_v5_to_v4_canon_of_whitney_disj_G
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (Q5 : SwarmW12PreparedStage3Output_v5 η_fill P A)
    (hWG : ∀ (l : Q5.B.S3.S.κ) (i : ι),
      Disjoint (Set.range (Q5.B.S3.S.whitney l).core) (Set.range (A.G i).core)) :
    ∃ Qv : P1APreparedStage3Output_v4 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq Qv) :=
  swarmW12_v4_canon_of_bundle_whitney_disj_G Q5.B hWG

/-- **End-to-End Stage 4 Consumer Bridge (`v5` → `P1BGeometricHandoffV3`)**:
Connects `SwarmW12PreparedStage3Output_v5` (with Whitney–dual core disjointness) and
`P1AStage4TorusAttachments_v4_canon` directly through `stage4_v3_of_v4_torus_canon` to a full
Stage 4 two-round `P1BGeometricHandoffV3`. -/
theorem swarmW12_stage4_v3_of_v5_canon
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {A : Stage3CassonGeometricData P
      (p1aPreparedCassonRadius (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)))}
    (Q5 : SwarmW12PreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P A)
    (hWG : ∀ (l : Q5.B.S3.S.κ) (i : ι),
      Disjoint (Set.range (Q5.B.S3.S.whitney l).core) (Set.range (A.G i).core))
    (htorus : P1AStage4TorusAttachments_v4_canon) :
    ∃ (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (N₀ : Qv.Q.toOG_twoRound.κ → Set M)
      (G_W : ∀ k : Qv.Q.toOG_twoRound.κ, SmoothModelHeight2Grope4D (Qv.Q.toOG_twoRound.b_W k)),
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (P1BGeometricHandoffV3 Qv.Q.toOG_twoRound N₀ G_W) := by
  obtain ⟨Qv, hF, hG, ⟨hLift⟩⟩ := swarmW12_v5_to_v4_canon_of_whitney_disj_G Q5 hWG
  obtain ⟨N₀, G_W, _, _, _, _, _, _, _, _, _, hHand⟩ :=
    stage4_v3_of_v4_torus_canon Qv hLift htorus
  exact ⟨Qv, N₀, G_W, hF, hG, hHand⟩

/-- **Direct Pillar A `hP1A_v3` Reduction Corollary**:
Composes `swarmW12_p1aWhitneyCompletionHyp_v4_canon_of_whitneyDualDisjoint` with the frozen
`p1a_reduction_v3_of_v4_canon`. -/
theorem swarmW12_hP1A_v3_of_whitneyDualDisjoint
    (hRes : SwarmW12WhitneyDualDisjointHyp)
    (hTorus : P1AStage4TorusAttachments_v4_canon) :
    hP1A_v3 :=
  p1a_reduction_v3_of_v4_canon
    (swarmW12_p1aWhitneyCompletionHyp_v4_canon_of_whitneyDualDisjoint hRes) hTorus

end RepairedV5Interface

end Poincare4DModern.Core
