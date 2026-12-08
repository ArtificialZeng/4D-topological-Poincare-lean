import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D

/-!
# Frontier #3 `Sub2.4` — Module 06C5B: Convex Narrow-Shell Expansion & Crossing-Slice Shift Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5B_ParShellConvexAndDiffPush4D`)

Provides the exact elementary geometric primitives needed to preserve the narrow closed
parallel-torus guard `s24cNarrowShellCUnion Qv c` (`1/5120 ≤ c ≤ 1/64`, concretely `c = 1/256`)
across Pass 1 (`.localFill` balls) and Pass 2B (`.parallelTorus` crossing slices):

1. **Parametric Convex Narrow Closed Shell (`s24cModelNarrowShellC c`, `s24cNarrowShellCUnion Qv c`)**:
   - Proves exact convexity of the 2D radial footprint `s24cNarrowFootprint2D c` with interior ball
     around `q_in c = (1 + c / 4, 1 - c / 4)` of coordinate radius `c / 16`.
   - Proves `IsClosed`, `⊆ s24cParTorusShellUnion Qv`, unconditional `Cdx24FullTorProtected`,
     residual equivalence, and exact `Extra05Round1SeparatedCapsV2` upgrade via `Cdx24_37`.
2. **Global Continuous Chart-Patching Helper (`s24c_06c5b_continuous_chart_patch`)**:
   - Turns any continuous model-space push `push : Euc4 → Euc4` equal to `id` on `frontier K_supp`
     (`K_supp ⊆ ball 0 2` compact) into a globally continuous manifold map `H : M → M`.
3. **Convex Radial Expansion (`s24cParRadExpand c s z`) & Boundary-Ball Clearer**:
   - Scales `(‖fst z‖, ‖snd z‖)` away from `q_in c` by `Real.exp s` while fixing `cliffDirPair z`.
   - Proves exact 1-line convex backward-invariance of `s24cModelNarrowShellC c` AND exact preimage
     containment of `ball z₀ ε_tgt` inside `s24cModelNarrowShellC c` for `z₀ ∈ s24cModelNarrowShellC c`!
   - Exports `s24c_06c5b_clear_boundary_ball_preserve_narrowShell` clearing ANY tiny target
     `B_tgt ⊆ C.scaledEmbed '' ball z₀ ε_tgt` while preserving `K_other ∪ s24cNarrowShellCUnion Qv c`.
4. **Exact Sum-Preserving Difference Shift (`s24cParDiffShift τ z`) & Crossing-Slice Clearer**:
   - Maps `(R₁, R₂) ↦ (R₁ - τ, R₂ + τ)` while fixing `R₁ + R₂` and `cliffDirPair z` identically!
   - Exports `s24c_06c5b_clear_crossing_slice_preserve_narrowShell` clearing any inner crossing
     tube `T_inner` across `{R₁ - R₂ = 0}` while preserving `K_other ∪ s24cNarrowShellCUnion Qv c`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Parametric Convex Narrow Closed Shell (`1 / 5120 ≤ c ≤ 1 / 64`) -/

section ParametricConvexShell

/-- 2D radial footprint of the parametric narrow closed shell `s24cModelNarrowShellC c`. -/
def s24cNarrowFootprint2D (c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - 1) ^ 2 + (p.2 - 1) ^ 2 ≤ cliffR0 ^ 2 ∧
    0 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ c ∧ (63 / 64 : ℝ) ≤ p.1}

/-- Parametric compact narrow closed subshell of `s24cModelParTorusShell`:
`{z ∈ s24cModelParTorusShell | ‖fst z‖ - ‖snd z‖ ≤ c}`. -/
def s24cModelNarrowShellC (c : ℝ) : Set Euc4 :=
  {z ∈ s24cModelParTorusShell | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ c}

lemma mem_s24cModelNarrowShellC_iff (c : ℝ) (z : Euc4) :
    z ∈ s24cModelNarrowShellC c ↔ (‖euc4FstCLM z‖, ‖euc4SndCLM z‖) ∈ s24cNarrowFootprint2D c := by
  simp only [s24cModelNarrowShellC, s24cModelParTorusShell, s24cNarrowFootprint2D, cliffRhoSq,
    mem_ofPred_eq, sub_nonneg]
  tauto

lemma isCompact_s24cModelNarrowShellC (c : ℝ) : IsCompact (s24cModelNarrowShellC c) :=
  isCompact_s24cModelParTorusShell.inter_right
    (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)

lemma s24cModelNarrowShellC_subset_ball2 (c : ℝ) :
    s24cModelNarrowShellC c ⊆ Metric.ball (0 : Euc4) 2 := fun _ hz =>
  s24cModelParTorusShell_subset_ball2 hz.1

lemma s24c_narrowFootprint2D_convex (c : ℝ) : Convex ℝ (s24cNarrowFootprint2D c) := by
  intro p hp q hq a b ha hb hab
  have h1 : (a * p.1 + b * q.1 - 1) ^ 2 + (a * p.2 + b * q.2 - 1) ^ 2 ≤ cliffR0 ^ 2 := by
    have hdiff : (a * p.1 + b * q.1 - 1) ^ 2 + (a * p.2 + b * q.2 - 1) ^ 2 =
        a * ((p.1 - 1) ^ 2 + (p.2 - 1) ^ 2) + b * ((q.1 - 1) ^ 2 + (q.2 - 1) ^ 2) -
          a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    rw [hdiff]
    have hnn : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      positivity
    nlinarith [hp.1, hq.1, mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]
  refine ⟨h1, ?_, ?_, ?_⟩
  · change 0 ≤ (a * p.1 + b * q.1) - (a * p.2 + b * q.2)
    have hpa : 0 ≤ a * (p.1 - p.2) := mul_nonneg ha hp.2.1
    have hqb : 0 ≤ b * (q.1 - q.2) := mul_nonneg hb hq.2.1
    linarith
  · change (a * p.1 + b * q.1) - (a * p.2 + b * q.2) ≤ c
    have hpa : a * (p.1 - p.2) ≤ a * c := mul_le_mul_of_nonneg_left hp.2.2.1 ha
    have hqb : b * (q.1 - q.2) ≤ b * c := mul_le_mul_of_nonneg_left hq.2.2.1 hb
    have hcc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  · change (63 / 64 : ℝ) ≤ a * p.1 + b * q.1
    have hpa : a * (63 / 64 : ℝ) ≤ a * p.1 := mul_le_mul_of_nonneg_left hp.2.2.2 ha
    have hqb : b * (63 / 64 : ℝ) ≤ b * q.1 := mul_le_mul_of_nonneg_left hq.2.2.2 hb
    linarith

/-- Canonical interior point `q_in c = (1 + c / 4, 1 - c / 4)` of `s24cNarrowFootprint2D c`. -/
def s24cNarrowCenter (c : ℝ) : ℝ × ℝ := (1 + c / 4, 1 - c / 4)

lemma s24c_narrowCenter_ball_subset {c : ℝ} (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    {p : ℝ × ℝ} (hp1 : |p.1 - (1 + c / 4)| ≤ c / 16) (hp2 : |p.2 - (1 - c / 4)| ≤ c / 16) :
    p ∈ s24cNarrowFootprint2D c := by
  have h1 := abs_le.mp hp1
  have h2 := abs_le.mp hp2
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [cliffR0_sq]
  have ha : (p.1 - 1) ^ 2 ≤ (5 * c / 16) ^ 2 := by nlinarith
  have hb : (p.2 - 1) ^ 2 ≤ (5 * c / 16) ^ 2 := by nlinarith
  nlinarith

lemma s24c_parTorus_subset_modelNarrowShellC {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ⊆ s24cModelNarrowShellC c := fun _ hz =>
  let h := cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ hz
  ⟨h.1, h.2.2.trans hc⟩

section ManifoldNarrowShellC

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global closed union of parametric narrow shells across all corners. -/
def s24cNarrowShellCUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c : ℝ) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelNarrowShellC c

lemma s24cNarrowShellCUnion_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c : ℝ) :
    s24cNarrowShellCUnion Qv c ⊆ s24cParTorusShellUnion Qv :=
  Set.iUnion_mono fun _ => Set.image_mono Set.inter_subset_left

lemma s24cNarrowShellCUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c : ℝ)
    (hLF : LocallyFinite fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall) :
    IsClosed (s24cNarrowShellCUnion Qv c) := by
  have hball {z : Euc4} (hz : z ∈ s24cModelNarrowShellC c) : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelNarrowShellC_subset_ball2 c hz))
  refine (hLF.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, hball hz, rfl⟩
  · exact ((isCompact_s24cModelNarrowShellC c).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
        fun _ hz => hball hz)).isClosed

lemma s24c_lifted_parTorus_subset_narrowShellCUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ⊆ s24cNarrowShellCUnion Qv c := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z,
    s24c_parTorus_subset_modelNarrowShellC hc sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩

/-- Unconditional `Cdx24FullTorProtected` for `s24cNarrowShellCUnion Qv c` (`1 / 5120 ≤ c`). -/
theorem s24c_06c5b_fullTorProtected_narrowShellC
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c) :
    Cdx24FullTorProtected S1 (s24cNarrowShellCUnion Qv c) := fun l sgn _ _ hα0 hα hρ0 hρ _ hy =>
  Or.inl (Or.inl (Or.inr
    (s24c_lifted_parTorus_subset_narrowShellCUnion Qv hLift hc l sgn hα0 hα hρ0 hρ hy)))

/-- Parametric narrow-shell Step-C filling upgrades directly to exact `Extra05Round1SeparatedCapsV2`. -/
theorem s24c_06c5b_exact_sep_of_narrowShellC_stepC
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0}
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (s24cNarrowShellCUnion Qv c)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :=
  cdx24_exact_sep_of_protected_stepC hFull hClear hZsl_cl hZsl_disj B
    (s24cNarrowShellCUnion_isClosed Qv c hFull.cornerChart_lf)
    (s24cNarrowShellCUnion_sub_shell Qv c)
    (s24c_06c5b_fullTorProtected_narrowShellC Qv hLift S1 hc) SC

end ManifoldNarrowShellC

end ParametricConvexShell

/-! ## Section 2: Global Continuous Manifold Chart-Patching Helper -/

section ChartPatch

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Given a corner chart `C` (`4 * C.scale ≤ C.radius`), a compact model support `K_supp ⊆ closedBall 0 4`,
and a continuous map `push : Euc4 → Euc4` equal to `id` on `frontier K_supp` mapping `K_supp` into
`closedBall 0 4`, constructs a globally continuous map `H : M → M` equal to `C.scaledEmbed ∘ push ∘ C.scaledEmbed⁻¹`
on `C.scaledEmbed '' K_supp` and equal to `id` outside `C.scaledEmbed '' interior K_supp`. -/
theorem s24c_06c5b_continuous_chart_patch
    (C : SmoothChart4D M K) (hC4 : 4 * C.scale ≤ C.radius)
    {K_supp : Set Euc4} (hK_cpt : IsCompact K_supp)
    (hK_sub4 : K_supp ⊆ Metric.closedBall (0 : Euc4) 4)
    {push : Euc4 → Euc4} (hpush_cont : ContinuousOn push K_supp)
    (hpush_bdy : ∀ z ∈ frontier K_supp, push z = z)
    (hpush_sub4 : ∀ z ∈ K_supp, push z ∈ Metric.closedBall (0 : Euc4) 4) :
    ∃ H : M → M,
      Continuous H ∧
      (∀ z ∈ K_supp, H (C.scaledEmbed z) = C.scaledEmbed (push z)) ∧
      (∀ y : M, y ∉ C.scaledEmbed '' K_supp → H y = y) := by
  let invMap : M → Euc4 := fun y => C.scaledAffineHomeo.symm (C.e y)
  have hinv_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, invMap (C.scaledEmbed z) = z := fun z hz => by
    dsimp only [invMap]
    have htgt : C.scaledAffine z ∈ C.e.target := by
      refine C.closedBall_subset_target (Metric.mem_closedBall.mpr ?_)
      change dist (C.center + C.scale • z) C.center ≤ C.radius
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      nlinarith [C.scale_pos]
    change C.scaledAffineHomeo.symm (C.e (C.e.symm (C.scaledAffine z))) = z
    rw [C.e.right_inv htgt]
    exact C.scaledAffineHomeo.symm_apply_apply z
  have hImg_sub_src : C.scaledEmbed '' K_supp ⊆ C.e.source := by
    rintro _ ⟨z, hz, rfl⟩
    refine C.e.map_target (C.closedBall_subset_target (Metric.mem_closedBall.mpr ?_))
    change dist (C.center + C.scale • z) C.center ≤ C.radius
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp (hK_sub4 hz)
    nlinarith [C.scale_pos]
  let S₁ : Set M := C.scaledEmbed '' K_supp
  have hS₁_cpt : IsCompact S₁ :=
    hK_cpt.image_of_continuousOn ((C.scaledEmbed_continuousOn hC4).mono hK_sub4)
  have hS₁_cl : IsClosed S₁ := hS₁_cpt.isClosed
  -- Open image of `interior K_supp` inside `C.e.source`:
  let U_int : Set M := C.scaledEmbed '' interior K_supp
  have hUint_open : IsOpen U_int := by
    let V_aff : Set Euc4 := C.scaledAffineHomeo '' interior K_supp
    have hV_open : IsOpen V_aff := C.scaledAffineHomeo.isOpenMap _ isOpen_interior
    have hV_tgt : V_aff ⊆ C.e.target := by
      rintro _ ⟨z, hz, rfl⟩
      refine C.closedBall_subset_target (Metric.mem_closedBall.mpr ?_)
      change dist (C.center + C.scale • z) C.center ≤ C.radius
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp (hK_sub4 (interior_subset hz))
      nlinarith [C.scale_pos]
    have hEq : U_int = C.e.source ∩ C.e ⁻¹' V_aff := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        have hz4 := hK_sub4 (interior_subset hz)
        have htgt : C.scaledAffine z ∈ C.e.target := hV_tgt ⟨z, hz, rfl⟩
        exact ⟨C.e.map_target htgt, by change C.e (C.e.symm (C.scaledAffine z)) ∈ V_aff; rw [C.e.right_inv htgt]; exact ⟨z, hz, rfl⟩⟩
      · rintro ⟨hys, hyV⟩
        rcases hyV with ⟨z, hz, hzEq⟩
        exact ⟨z, hz, by change C.e.symm (C.scaledAffineHomeo z) = y; rw [hzEq, C.e.left_inv hys]⟩
    rw [hEq]
    exact C.e.continuousOn.isOpen_inter_preimage C.e.open_source hV_open
  let S₂ : Set M := U_intᶜ
  have hS₂_cl : IsClosed S₂ := hUint_open.isClosed_compl
  let H : M → M := fun y => if y ∈ S₁ then C.scaledEmbed (push (invMap y)) else y
  have hH_S₁ : ∀ z ∈ K_supp, H (C.scaledEmbed z) = C.scaledEmbed (push z) := fun z hz => by
    dsimp only [H]; rw [ite_eq_left ⟨z, hz, rfl⟩, hinv_eq z (hK_sub4 hz)]
  have hH_out : ∀ y, y ∉ S₁ → H y = y := fun y hy => by dsimp only [H]; rw [ite_eq_right hy]
  have hH_S₂ : ∀ y ∈ S₂, H y = y := fun y hy => by
    by_cases h1 : y ∈ S₁
    · rcases h1 with ⟨z, hz, rfl⟩
      have hnotint : z ∉ interior K_supp := fun hint => hy ⟨z, hint, rfl⟩
      have hfr : z ∈ frontier K_supp := ⟨subset_closure hz, hnotint⟩
      rw [hH_S₁ z hz, hpush_bdy z hfr]
    · exact hH_out y h1
  have hH_cont_S₁ : ContinuousOn H S₁ := by
    have h1 : ContinuousOn (fun y => C.scaledEmbed (push (invMap y))) S₁ := by
      have hinv_cont : ContinuousOn invMap S₁ :=
        C.scaledAffineHomeo.symm.continuous.comp_continuousOn (C.e.continuousOn.mono hImg_sub_src)
      have hinv_maps : Set.MapsTo invMap S₁ K_supp := by
        rintro _ ⟨z, hz, rfl⟩; rwa [hinv_eq z (hK_sub4 hz)]
      exact (C.scaledEmbed_continuousOn hC4).comp (hpush_cont.comp hinv_cont hinv_maps)
        (fun y hy => hpush_sub4 _ (hinv_maps hy))
    exact h1.congr fun y hy => by dsimp only [H]; rw [ite_eq_left hy]
  have hH_cont_S₂ : ContinuousOn H S₂ := continuousOn_id.congr hH_S₂
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext y; simp only [mem_union, mem_univ, iff_true, S₂, mem_compl_iff]
    by_cases h : y ∈ U_int
    · exact Or.inl (Set.image_mono interior_subset h)
    · exact Or.inr h
  have hH_cont : Continuous H := by
    rw [← continuousOn_univ, ← hcov]
    exact hH_cont_S₁.union_of_isClosed hH_cont_S₂ hS₁_cl hS₂_cl
  exact ⟨H, hH_cont, hH_S₁, hH_out⟩

end ChartPatch

/-! ## Section 3: Convex Radial Expansion `s24cParRadExpand` & Boundary-Ball Clearer -/

section ConvexRadExpand

private lemma s24c_norm_fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]; ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), sq_nonneg ‖euc4SndCLM z‖]

private lemma s24c_norm_snd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]; ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4SndCLM z), sq_nonneg ‖euc4FstCLM z‖]

/-- Convex radial expansion in `(‖fst z‖, ‖snd z‖)` centered at `q_in c = (1 + c / 4, 1 - c / 4)`,
scaling `(‖fst z‖, ‖snd z‖) - q_in c` by `Real.exp s` while fixing `cliffDirPair z` identically. -/
def s24cParRadExpand (c s : ℝ) (z : Euc4) : Euc4 :=
  let r1 := (1 + c / 4) + Real.exp s * (‖euc4FstCLM z‖ - (1 + c / 4))
  let r2 := (1 - c / 4) + Real.exp s * (‖euc4SndCLM z‖ - (1 - c / 4))
  euc2ProdToEuc4 ((r1 / ‖euc4FstCLM z‖) • euc4FstCLM z, (r2 / ‖euc4SndCLM z‖) • euc4SndCLM z)

lemma s24c_parRadExpand_norms {c s : ℝ} {z : Euc4}
    (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hs0 : 0 ≤ s) (hs2 : Real.exp s ≤ 2) :
    ‖euc4FstCLM (s24cParRadExpand c s z)‖ = (1 + c / 4) + Real.exp s * (‖euc4FstCLM z‖ - (1 + c / 4)) ∧
    ‖euc4SndCLM (s24cParRadExpand c s z)‖ = (1 - c / 4) + Real.exp s * (‖euc4SndCLM z‖ - (1 - c / 4)) ∧
    0 < (1 + c / 4) + Real.exp s * (‖euc4FstCLM z‖ - (1 + c / 4)) ∧
    0 < (1 - c / 4) + Real.exp s * (‖euc4SndCLM z‖ - (1 - c / 4)) ∧
    0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖ := by
  have hb := cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4) hz
  have hr1 : 0 < ‖euc4FstCLM z‖ := by linarith [hb.1]
  have hr2 : 0 < ‖euc4SndCLM z‖ := by linarith [hb.2.2.1]
  have hepos : 0 < Real.exp s := Real.exp_pos s
  have he1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have hp1 : 0 < (1 + c / 4) + Real.exp s * (‖euc4FstCLM z‖ - (1 + c / 4)) := by
    nlinarith [hb.1, hb.2.1]
  have hp2 : 0 < (1 - c / 4) + Real.exp s * (‖euc4SndCLM z‖ - (1 - c / 4)) := by
    nlinarith [hb.2.2.1, hb.2.2.2.1]
  refine ⟨?_, ?_, hp1, hp2, hr1, hr2⟩
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (div_nonneg hp1.le hr1.le), div_mul_cancel₀ _ hr1.ne']
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (div_nonneg hp2.le hr2.le), div_mul_cancel₀ _ hr2.ne']

lemma s24c_parRadExpand_zero (c : ℝ) {z : Euc4} (h1 : euc4FstCLM z ≠ 0) (h2 : euc4SndCLM z ≠ 0) :
    s24cParRadExpand c 0 z = z := by
  have hr1 : ‖euc4FstCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  have hr2 : ‖euc4SndCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr h2
  dsimp only [s24cParRadExpand]
  rw [Real.exp_zero, one_mul, one_mul, add_sub_cancel, add_sub_cancel,
    div_self hr1, div_self hr2, one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma s24c_parRadExpand_dist_le {c s : ℝ} {z : Euc4}
    (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hs0 : 0 ≤ s) (hs2 : Real.exp s ≤ 2) :
    ‖s24cParRadExpand c s z - z‖ ≤ (Real.exp s - 1) * (1 / 4 : ℝ) := by
  obtain ⟨_, _, _, _, hr1, hr2⟩ := s24c_parRadExpand_norms hc0 hc64 hz hs0 hs2
  have hb := cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4) hz
  have he1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  set r1 := (1 + c / 4) + Real.exp s * (‖euc4FstCLM z‖ - (1 + c / 4))
  set r2 := (1 - c / 4) + Real.exp s * (‖euc4SndCLM z‖ - (1 - c / 4))
  have hsub : s24cParRadExpand c s z - z =
      euc2ProdToEuc4 (((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z,
                      ((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z) := by
    have hz_eq : z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    conv_lhs => rhs; rw [hz_eq]
    unfold s24cParRadExpand
    change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
    rw [← map_sub]; congr 1; apply Prod.ext
    · change (r1 / ‖euc4FstCLM z‖) • euc4FstCLM z - euc4FstCLM z =
        ((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z
      calc (r1 / ‖euc4FstCLM z‖) • euc4FstCLM z - euc4FstCLM z
          = (r1 / ‖euc4FstCLM z‖) • euc4FstCLM z - (1 : ℝ) • euc4FstCLM z := by rw [one_smul]
        _ = (r1 / ‖euc4FstCLM z‖ - 1) • euc4FstCLM z := (sub_smul _ _ _).symm
        _ = ((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z := by
              congr 1; field_simp [hr1.ne']
    · change (r2 / ‖euc4SndCLM z‖) • euc4SndCLM z - euc4SndCLM z =
        ((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z
      calc (r2 / ‖euc4SndCLM z‖) • euc4SndCLM z - euc4SndCLM z
          = (r2 / ‖euc4SndCLM z‖) • euc4SndCLM z - (1 : ℝ) • euc4SndCLM z := by rw [one_smul]
        _ = (r2 / ‖euc4SndCLM z‖ - 1) • euc4SndCLM z := (sub_smul _ _ _).symm
        _ = ((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z := by
              congr 1; field_simp [hr2.ne']
  rw [hsub]
  have hle : ‖euc2ProdToEuc4 (((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z,
      ((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z)‖ ≤
      |r1 - ‖euc4FstCLM z‖| + |r2 - ‖euc4SndCLM z‖| := by
    have hsq : ‖euc2ProdToEuc4 (((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z,
        ((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z)‖ ^ 2 =
        ‖((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z‖ ^ 2 +
        ‖((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]; simp [euc2ProdToEuc4]; ring
    have hn1 : ‖((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z‖ = |r1 - ‖euc4FstCLM z‖| := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr1, div_mul_cancel₀ _ hr1.ne']
    have hn2 : ‖((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z‖ = |r2 - ‖euc4SndCLM z‖| := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr2, div_mul_cancel₀ _ hr2.ne']
    rw [hn1, hn2] at hsq
    nlinarith [norm_nonneg (euc2ProdToEuc4 (((r1 - ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z,
        ((r2 - ‖euc4SndCLM z‖) / ‖euc4SndCLM z‖) • euc4SndCLM z)), abs_nonneg (r1 - ‖euc4FstCLM z‖),
        abs_nonneg (r2 - ‖euc4SndCLM z‖)]
  have hd1 : r1 - ‖euc4FstCLM z‖ = (Real.exp s - 1) * (‖euc4FstCLM z‖ - (1 + c / 4)) := by dsimp only [r1]; ring
  have hd2 : r2 - ‖euc4SndCLM z‖ = (Real.exp s - 1) * (‖euc4SndCLM z‖ - (1 - c / 4)) := by dsimp only [r2]; ring
  have ha1 : |‖euc4FstCLM z‖ - (1 + c / 4)| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hb.1, hb.2.1]
  have ha2 : |‖euc4SndCLM z‖ - (1 - c / 4)| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hb.2.2.1, hb.2.2.2.1]
  refine hle.trans ?_
  rw [hd1, hd2, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.exp s - 1)]
  nlinarith

lemma s24c_parRadExpand_continuousOn (c : ℝ) :
    ContinuousOn (fun p : ℝ × Euc4 => s24cParRadExpand c p.1 p.2)
      (Set.univ ×ˢ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}) := by
  let S : Set (ℝ × Euc4) := Set.univ ×ˢ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}
  have hf1 : Continuous (fun p : ℝ × Euc4 => euc4FstCLM p.2) :=
    euc4FstCLM.continuous.comp continuous_snd
  have hf2 : Continuous (fun p : ℝ × Euc4 => euc4SndCLM p.2) :=
    euc4SndCLM.continuous.comp continuous_snd
  have hexp : Continuous (fun p : ℝ × Euc4 => Real.exp p.1) :=
    Real.continuous_exp.comp continuous_fst
  have hc1 : ContinuousOn (fun p : ℝ × Euc4 =>
      ((1 + c / 4 + Real.exp p.1 * (‖euc4FstCLM p.2‖ - (1 + c / 4))) / ‖euc4FstCLM p.2‖) • euc4FstCLM p.2) S :=
    (((continuous_const.add (hexp.mul (hf1.norm.sub continuous_const))).continuousOn).div
      hf1.norm.continuousOn (fun _ hp => norm_ne_zero_iff.mpr hp.2.1)).smul hf1.continuousOn
  have hc2 : ContinuousOn (fun p : ℝ × Euc4 =>
      ((1 - c / 4 + Real.exp p.1 * (‖euc4SndCLM p.2‖ - (1 - c / 4))) / ‖euc4SndCLM p.2‖) • euc4SndCLM p.2) S :=
    (((continuous_const.add (hexp.mul (hf2.norm.sub continuous_const))).continuousOn).div
      hf2.norm.continuousOn (fun _ hp => norm_ne_zero_iff.mpr hp.2.2)).smul hf2.continuousOn
  exact euc2ProdToEuc4CLM.continuous.comp_continuousOn (hc1.prodMk hc2)

/-- **1-Line Convex Backward-Invariance of `s24cModelNarrowShellC c`**:
for `s ≥ 0` (`e^s ≤ 2`), `s24cParRadExpand c s z ∈ s24cModelNarrowShellC c → z ∈ s24cModelNarrowShellC c`. -/
lemma s24c_parRadExpand_backward_invariant {c s : ℝ} {z : Euc4}
    (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hs0 : 0 ≤ s) (hs2 : Real.exp s ≤ 2)
    (hpush : s24cParRadExpand c s z ∈ s24cModelNarrowShellC c) :
    z ∈ s24cModelNarrowShellC c := by
  obtain ⟨hn1, hn2, _, _, _, _⟩ := s24c_parRadExpand_norms hc0 hc64 hz hs0 hs2
  rw [mem_s24cModelNarrowShellC_iff] at hpush ⊢
  set t : ℝ := (Real.exp s)⁻¹
  have he_pos : 0 < Real.exp s := Real.exp_pos s
  have he_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have ht0 : 0 ≤ t := inv_nonneg.mpr he_pos.le
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ he_ge1
  have hcen : s24cNarrowCenter c ∈ s24cNarrowFootprint2D c :=
    s24c_narrowCenter_ball_subset hc0 hc64
      (by dsimp only [s24cNarrowCenter]; rw [sub_self, abs_zero]; positivity)
      (by dsimp only [s24cNarrowCenter]; rw [sub_self, abs_zero]; positivity)
  have hcomb := s24c_narrowFootprint2D_convex c hcen hpush (sub_nonneg.mpr ht1) ht0 (by ring)
  have hEq : (1 - t) • s24cNarrowCenter c + t • (‖euc4FstCLM (s24cParRadExpand c s z)‖,
      ‖euc4SndCLM (s24cParRadExpand c s z)‖) = (‖euc4FstCLM z‖, ‖euc4SndCLM z‖) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, s24cNarrowCenter, t]
      rw [hn1]; field_simp [he_pos.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s24cNarrowCenter, t]
      rw [hn2]; field_simp [he_pos.ne']; ring
  rwa [hEq] at hcomb

/-- **Exact Convex Preimage Containment**: if `z₀ ∈ s24cModelNarrowShellC c`, `s ≥ 0` with `e^s ≤ 2`,
and `‖s24cParRadExpand c s z - z₀‖ < (1 - e^{-s}) * (c / 16)`, then `z ∈ s24cModelNarrowShellC c`!
In particular, no point `z ∉ s24cModelNarrowShellC c` can EVER be pushed into `ball z₀ ε_tgt`! -/
lemma s24c_parRadExpand_preimage_ball_subset_shell {c s ε_tgt : ℝ} {z z₀ : Euc4}
    (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hz₀ : z₀ ∈ s24cModelNarrowShellC c)
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2)
    (hs0 : 0 < s) (hs2 : Real.exp s ≤ 2)
    (hε_lt : ε_tgt ≤ (Real.exp s - 1) * (c / 16))
    (hball : ‖s24cParRadExpand c s z - z₀‖ < ε_tgt) :
    z ∈ s24cModelNarrowShellC c := by
  obtain ⟨hn1, hn2, _, _, _, _⟩ := s24c_parRadExpand_norms hc0 hc64 hz hs0.le hs2
  rw [mem_s24cModelNarrowShellC_iff] at hz₀ ⊢
  set t : ℝ := (Real.exp s)⁻¹
  have he_pos : 0 < Real.exp s := Real.exp_pos s
  have he_gt1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
  have ht0 : 0 < t := inv_pos.mpr he_pos
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ he_gt1
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  set w := s24cParRadExpand c s z
  have hd1 : |‖euc4FstCLM w‖ - ‖euc4FstCLM z₀‖| < ε_tgt := by
    calc |‖euc4FstCLM w‖ - ‖euc4FstCLM z₀‖|
        ≤ ‖euc4FstCLM w - euc4FstCLM z₀‖ := abs_norm_sub_norm_le _ _
      _ = ‖euc4FstCLM (w - z₀)‖ := by rw [← map_sub]
      _ ≤ ‖w - z₀‖ := s24c_norm_fst_le _
      _ < ε_tgt := hball
  have hd2 : |‖euc4SndCLM w‖ - ‖euc4SndCLM z₀‖| < ε_tgt := by
    calc |‖euc4SndCLM w‖ - ‖euc4SndCLM z₀‖|
        ≤ ‖euc4SndCLM w - euc4SndCLM z₀‖ := abs_norm_sub_norm_le _ _
      _ = ‖euc4SndCLM (w - z₀)‖ := by rw [← map_sub]
      _ ≤ ‖w - z₀‖ := s24c_norm_snd_le _
      _ < ε_tgt := hball
  have hratio : t / (1 - t) = 1 / (Real.exp s - 1) := by
    dsimp only [t]; field_simp [he_pos.ne', (show Real.exp s - 1 ≠ 0 by linarith)]
  let q_sh : ℝ × ℝ :=
    ((1 + c / 4) + (t / (1 - t)) * (‖euc4FstCLM w‖ - ‖euc4FstCLM z₀‖),
     (1 - c / 4) + (t / (1 - t)) * (‖euc4SndCLM w‖ - ‖euc4SndCLM z₀‖))
  have hqsh_in : q_sh ∈ s24cNarrowFootprint2D c := by
    apply s24c_narrowCenter_ball_subset hc0 hc64
    · change |(1 + c / 4) + (t / (1 - t)) * (‖euc4FstCLM w‖ - ‖euc4FstCLM z₀‖) - (1 + c / 4)| ≤ c / 16
      rw [add_sub_cancel_left, hratio, abs_mul, abs_of_pos (div_pos one_pos (by linarith)), one_div,
        inv_mul_eq_div, div_le_iff₀ (by linarith)]
      linarith
    · change |(1 - c / 4) + (t / (1 - t)) * (‖euc4SndCLM w‖ - ‖euc4SndCLM z₀‖) - (1 - c / 4)| ≤ c / 16
      rw [add_sub_cancel_left, hratio, abs_mul, abs_of_pos (div_pos one_pos (by linarith)), one_div,
        inv_mul_eq_div, div_le_iff₀ (by linarith)]
      linarith
  have hcomb := s24c_narrowFootprint2D_convex c hqsh_in hz₀ h1mt.le ht0.le (by ring)
  have hEq : (1 - t) • q_sh + t • (‖euc4FstCLM z₀‖, ‖euc4SndCLM z₀‖) =
      (‖euc4FstCLM z‖, ‖euc4SndCLM z‖) := by
    have h1mt_ne : 1 - (Real.exp s)⁻¹ ≠ 0 := by
      intro h; have := inv_eq_one.mp (by linarith : (Real.exp s)⁻¹ = 1); linarith
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, q_sh, w, t]
      rw [hn1]; field_simp [he_pos.ne', h1mt_ne]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, q_sh, w, t]
      rw [hn2]; field_simp [he_pos.ne', h1mt_ne]; ring
  rwa [hEq] at hcomb

section ManifoldBoundaryBallClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 800000 in
/-- **Manifold Boundary-Ball Clearer (`s24c_06c5b_clear_boundary_ball_preserve_narrowShell`)**:
Given a corner `l`, `c ∈ (0, 1/64]`, a point `z₀ ∈ s24cModelNarrowShellC c`, an open radius `r_open ∈ (0, 1/32]`
whose `C.scaledEmbed '' Metric.closedBall z₀ r_open` avoids `K_other` and `f '' parabLensBdry2D` and lies
in `U_shell`, and a tiny target `B_tgt ⊆ C.scaledEmbed '' Metric.ball z₀ ε_tgt` with
`ε_tgt ≤ r_open * c / 256`: clears `B_tgt` while keeping `f'` continuous, matching `f` on
`parabLensBdry2D`, inside `U_shell`, and avoiding `K_other ∪ s24cNarrowShellCUnion Qv c ∪ B_tgt`! -/
theorem s24c_06c5b_clear_boundary_ball_preserve_narrowShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (l : Qv.Q.S.κ) {c r_open ε_tgt : ℝ}
    (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    {z₀ : Euc4} (hz₀ : z₀ ∈ s24cModelNarrowShellC c)
    (hropen0 : 0 < r_open) (hropen32 : r_open ≤ 1 / 32)
    (hε0 : 0 < ε_tgt) (hε_small : ε_tgt ≤ r_open * c / 256)
    {K_other U_shell B_tgt : Set M}
    (hBall_disj_other : Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed '' Metric.closedBall z₀ r_open) K_other)
    (hBall_shell : (Qv.Q.cornerChart l).chart.scaledEmbed '' Metric.closedBall z₀ r_open ⊆ U_shell)
    (hBtgt_sub : B_tgt ⊆ (Qv.Q.cornerChart l).chart.scaledEmbed '' Metric.ball z₀ ε_tgt)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid_other : Disjoint (f '' parabLens2D) K_other)
    (hf_avoid_par : Disjoint (f '' parabLens2D) (s24cNarrowShellCUnion Qv c))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' Metric.closedBall z₀ r_open)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_other ∪ s24cNarrowShellCUnion Qv c ∪ B_tgt) ∧
      f' '' parabLens2D ⊆ U_shell := by
  let C := (Qv.Q.cornerChart l).chart
  have hC4 : 4 * C.scale ≤ C.radius := (Qv.Q.cornerChart l).scale_four.le
  -- Parameter `s := 16 * ε_tgt / c`:
  let s : ℝ := 16 * ε_tgt / c
  have hs0 : 0 < s := by positivity
  have hs_le_r : s ≤ r_open / 16 := by
    dsimp only [s]; rw [div_le_iff₀ hc0]; linarith
  have hs_le_half : s ≤ 1 / 2 := hs_le_r.trans (by linarith)
  have hexp_le_2 : Real.exp s ≤ 2 := by
    have h1 := Real.exp_bound (x := s) (n := 2) (by rw [abs_of_pos hs0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two, Nat.cast_ofNat] at h1
    have h2 := (abs_le.mp h1).2
    rw [abs_of_pos hs0] at h2; norm_num at h2
    nlinarith [sq_nonneg s, hs_le_half]
  have hexp_sub_ge : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hexp_sub_le : Real.exp s - 1 ≤ 2 * s := by
    have h1 := Real.exp_bound (x := s) (n := 2) (by rw [abs_of_pos hs0]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two, Nat.cast_ofNat] at h1
    have h2 := (abs_le.mp h1).2
    rw [abs_of_pos hs0] at h2; norm_num at h2
    nlinarith [hs_le_half]
  have hε_le_exp : ε_tgt ≤ (Real.exp s - 1) * (c / 16) := by
    have h1 : s * (c / 16) = ε_tgt := by dsimp only [s]; field_simp [hc0.ne']
    nlinarith
  have hmove_le : (Real.exp s - 1) * (1 / 4 : ℝ) ≤ r_open / 32 := by nlinarith
  -- Every `z ∈ closedBall z₀ r_open` has `cliffRhoSq z ≤ (1 / 12)^2` and `z ∈ ball 0 2`:
  have hcb_cliff : ∀ z ∈ Metric.closedBall z₀ r_open, cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2 := fun z hz => by
    have hz_d : ‖z - z₀‖ ≤ r_open := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hd1 : |‖euc4FstCLM z‖ - ‖euc4FstCLM z₀‖| ≤ r_open :=
      ((abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact s24c_norm_fst_le _)).trans hz_d
    have hd2 : |‖euc4SndCLM z‖ - ‖euc4SndCLM z₀‖| ≤ r_open :=
      ((abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact s24c_norm_snd_le _)).trans hz_d
    have hz0_rho : cliffRhoSq z₀ ≤ cliffR0 ^ 2 := hz₀.1.1
    have hz0_c1 : |‖euc4FstCLM z₀‖ - 1| ≤ cliffR0 :=
      abs_le_of_sq_le_sq (by unfold cliffRhoSq at hz0_rho; nlinarith [sq_nonneg (‖euc4SndCLM z₀‖ - 1)]) cliffR0_pos.le
    have hz0_c2 : |‖euc4SndCLM z₀‖ - 1| ≤ cliffR0 :=
      abs_le_of_sq_le_sq (by unfold cliffRhoSq at hz0_rho; nlinarith [sq_nonneg (‖euc4FstCLM z₀‖ - 1)]) cliffR0_pos.le
    have hcr : cliffR0 ≤ 1 / 40 := by
      have hsq : cliffR0 ^ 2 = 2 / 4096 := by rw [cliffR0_sq]; norm_num
      nlinarith [cliffR0_pos]
    have h1 : |‖euc4FstCLM z‖ - 1| ≤ 1 / 40 + 1 / 32 := by
      have := abs_add_le (‖euc4FstCLM z‖ - ‖euc4FstCLM z₀‖) (‖euc4FstCLM z₀‖ - 1)
      rw [sub_add_sub_cancel] at this; linarith
    have h2 : |‖euc4SndCLM z‖ - 1| ≤ 1 / 40 + 1 / 32 := by
      have := abs_add_le (‖euc4SndCLM z‖ - ‖euc4SndCLM z₀‖) (‖euc4SndCLM z₀‖ - 1)
      rw [sub_add_sub_cancel] at this; linarith
    unfold cliffRhoSq
    have hs1 : (‖euc4FstCLM z‖ - 1) ^ 2 ≤ (1 / 40 + 1 / 32 : ℝ) ^ 2 := by
      nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    have hs2 : (‖euc4SndCLM z‖ - 1) ^ 2 ≤ (1 / 40 + 1 / 32 : ℝ) ^ 2 := by
      nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
    nlinarith
  -- Continuous piecewise-linear radial bump `ψ z = 1` on `closedBall z₀ (r_open / 4)`, `0` outside `ball z₀ (r_open / 2)`:
  let ψ : Euc4 → ℝ := fun z => max 0 (min 1 (2 - 4 * ‖z - z₀‖ / r_open))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const r_open)))
  have hψ_bounds (z : Euc4) : 0 ≤ ψ z ∧ ψ z ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_one {z : Euc4} (hz : ‖z - z₀‖ ≤ r_open / 4) : ψ z = 1 := by
    have h : 1 ≤ 2 - 4 * ‖z - z₀‖ / r_open := by
      have : 4 * ‖z - z₀‖ / r_open ≤ 1 := (div_le_one hropen0).mpr (by linarith)
      linarith
    dsimp only [ψ]; rw [min_eq_left h, max_eq_right zero_le_one]
  have hψ_zero {z : Euc4} (hz : r_open / 2 ≤ ‖z - z₀‖) : ψ z = 0 := by
    have h : 2 - 4 * ‖z - z₀‖ / r_open ≤ 0 := by
      have : 2 ≤ 4 * ‖z - z₀‖ / r_open := (le_div_iff₀ hropen0).mpr (by linarith)
      linarith
    dsimp only [ψ]; rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
  let K_supp : Set Euc4 := Metric.closedBall z₀ (r_open / 2)
  have hKsupp_sub_cb : K_supp ⊆ Metric.closedBall z₀ r_open :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hKsupp_sub4 : K_supp ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds (by norm_num) (by norm_num) (hcb_cliff z (hKsupp_sub_cb hz))).2.2.2.2)
  let push : Euc4 → Euc4 := fun z => s24cParRadExpand c (s * ψ z) z
  have hpush_cont : ContinuousOn push K_supp := by
    have hpair : ContinuousOn (fun z : Euc4 => (s * ψ z, z)) K_supp :=
      ((continuous_const.mul hψ_cont).prodMk continuous_id).continuousOn
    change ContinuousOn ((fun p : ℝ × Euc4 => s24cParRadExpand c p.1 p.2) ∘ fun z : Euc4 => (s * ψ z, z)) K_supp
    refine (s24c_parRadExpand_continuousOn c).comp hpair fun z hz => ?_
    obtain ⟨_, _, _, _, hr1, hr2⟩ :=
      s24c_parRadExpand_norms hc0 hc64 (hcb_cliff z (hKsupp_sub_cb hz)) le_rfl (by simp)
    exact ⟨Set.mem_univ _, norm_pos_iff.mp hr1, norm_pos_iff.mp hr2⟩
  have hpush_bdy : ∀ z ∈ frontier K_supp, push z = z := fun z hz => by
    have hnot : z ∉ Metric.ball z₀ (r_open / 2) := fun hb =>
      hz.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hb)
    have hge : r_open / 2 ≤ ‖z - z₀‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hnot)
    have hzK : z ∈ K_supp := by
      have h1 := hz.1; rwa [(isCompact_closedBall z₀ (r_open / 2)).isClosed.closure_eq] at h1
    have hcz : z ∈ Metric.closedBall z₀ r_open := hKsupp_sub_cb hzK
    obtain ⟨_, _, _, _, hr1, hr2⟩ := s24c_parRadExpand_norms hc0 hc64 (hcb_cliff z hcz) le_rfl (by simp)
    dsimp only [push]; rw [hψ_zero hge, mul_zero]
    exact s24c_parRadExpand_zero c (norm_pos_iff.mp hr1) (norm_pos_iff.mp hr2)
  have hpush_in_cb : ∀ z ∈ K_supp, push z ∈ Metric.closedBall z₀ r_open := fun z hz => by
    have hz_d : ‖z - z₀‖ ≤ r_open / 2 := by simpa [K_supp, Metric.mem_closedBall, dist_eq_norm] using hz
    have hsψ0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
    have hsψ2 : Real.exp (s * ψ z) ≤ 2 :=
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hs0.le (hψ_bounds z).2)).trans hexp_le_2
    have hd := s24c_parRadExpand_dist_le hc0 hc64 (hcb_cliff z (hKsupp_sub_cb hz)) hsψ0 hsψ2
    have hexp_le : Real.exp (s * ψ z) - 1 ≤ Real.exp s - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hs0.le (hψ_bounds z).2)) 1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri := norm_add_le (push z - z) (z - z₀)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hpush_sub4 : ∀ z ∈ K_supp, push z ∈ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds (by norm_num) (by norm_num) (hcb_cliff _ (hpush_in_cb z hz))).2.2.2.2)
  obtain ⟨H, hH_cont, hH_K, hH_out⟩ :=
    s24c_06c5b_continuous_chart_patch C hC4 (isCompact_closedBall _ _) hKsupp_sub4
      hpush_cont hpush_bdy hpush_sub4
  refine ⟨fun p => H (f p), hH_cont.comp_continuousOn hf_cont, fun p hp => ?_, ?_, ?_⟩
  · exact hH_out (f p) fun hmem => Set.disjoint_left.mp hf_bdry_miss ⟨p, hp, rfl⟩
      (Set.image_mono hKsupp_sub_cb hmem)
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ((hO | hP) | hB)
    · dsimp only at hO
      by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
      · rcases h1 with ⟨z, hz, hzEq⟩
        rw [← hzEq, hH_K z hz] at hO
        exact Set.disjoint_left.mp hBall_disj_other ⟨push z, hpush_in_cb z hz, rfl⟩ hO
      · rw [hH_out (f p) h1] at hO
        exact Set.disjoint_left.mp hf_avoid_other ⟨p, hp, rfl⟩ hO
    · dsimp only at hP
      by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
      · rcases h1 with ⟨z, hz, hzEq⟩
        rw [← hzEq, hH_K z hz] at hP
        rcases Set.mem_iUnion.mp hP with ⟨m, w, hw, hwEq⟩
        by_cases hml : m = l
        · subst m
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (s24cModelNarrowShellC_subset_ball2 c hw))
          have hEqw := C.scaledEmbed_injOn hC4 hw4 (hpush_sub4 z hz) hwEq
          have hsψ0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hsψ2 : Real.exp (s * ψ z) ≤ 2 :=
            (Real.exp_le_exp.mpr (mul_le_of_le_one_right hs0.le (hψ_bounds z).2)).trans hexp_le_2
          have hz_in : z ∈ s24cModelNarrowShellC c :=
            s24c_parRadExpand_backward_invariant hc0 hc64 (hcb_cliff z (hKsupp_sub_cb hz))
              hsψ0 hsψ2 (by change push z ∈ s24cModelNarrowShellC c; rwa [← hEqw])
          exact Set.disjoint_left.mp hf_avoid_par ⟨p, hp, rfl⟩
            (hzEq ▸ Set.mem_iUnion.mpr ⟨l, z, hz_in, rfl⟩)
        · have hwl_img : C.scaledEmbed (push z) ∈ C.imgBall :=
            C.scaledEmbed_subset_imgBall hC4 ⟨push z, hpush_sub4 z hz, rfl⟩
          have hwm_img : (Qv.Q.cornerChart m).chart.scaledEmbed w ∈ (Qv.Q.cornerChart m).chart.imgBall :=
            (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨w, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (s24cModelNarrowShellC_subset_ball2 c hw)), rfl⟩
          exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hml) hwm_img (hwEq ▸ hwl_img)
      · rw [hH_out (f p) h1] at hP
        exact Set.disjoint_left.mp hf_avoid_par ⟨p, hp, rfl⟩ hP
    · dsimp only at hB
      have hB_ball := hBtgt_sub hB
      rcases hB_ball with ⟨w, hw_ball, hwEq⟩
      have hw_d : ‖w - z₀‖ < ε_tgt := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
      have hw_in_K : w ∈ K_supp := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have : ε_tgt ≤ r_open / 2 := hε_small.trans (by nlinarith)
        linarith
      by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
      · rcases h1 with ⟨z, hz, hzEq⟩
        rw [← hzEq, hH_K z hz] at hwEq
        have hEq_pz : w = push z := C.scaledEmbed_injOn hC4 (hKsupp_sub4 hw_in_K) (hpush_sub4 z hz) hwEq
        by_cases hcore : ‖z - z₀‖ ≤ r_open / 4
        · have hpush_eq : push z = s24cParRadExpand c s z := by
            dsimp only [push]; rw [hψ_one hcore, mul_one]
          have hz_in : z ∈ s24cModelNarrowShellC c :=
            s24c_parRadExpand_preimage_ball_subset_shell hc0 hc64 hz₀
              (hcb_cliff z (hKsupp_sub_cb hz)) hs0 hexp_le_2 hε_le_exp
              (by rw [← hpush_eq, ← hEq_pz]; exact hw_d)
          exact Set.disjoint_left.mp hf_avoid_par ⟨p, hp, rfl⟩
            (hzEq ▸ Set.mem_iUnion.mpr ⟨l, z, hz_in, rfl⟩)
        · push Not at hcore
          have hsψ0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hsψ2 : Real.exp (s * ψ z) ≤ 2 :=
            (Real.exp_le_exp.mpr (mul_le_of_le_one_right hs0.le (hψ_bounds z).2)).trans hexp_le_2
          have hdist : ‖w - z‖ ≤ (Real.exp (s * ψ z) - 1) * (1 / 4 : ℝ) := by
            rw [hEq_pz]
            exact s24c_parRadExpand_dist_le hc0 hc64 (hcb_cliff z (hKsupp_sub_cb hz)) hsψ0 hsψ2
          have hexp_le : Real.exp (s * ψ z) - 1 ≤ Real.exp s - 1 :=
            sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hs0.le (hψ_bounds z).2)) 1
          have htri := norm_add_le (z - w) (w - z₀)
          rw [sub_add_sub_cancel, norm_sub_rev z w] at htri
          have : ε_tgt ≤ r_open / 16 := hε_small.trans (by nlinarith)
          linarith
      · rw [hH_out (f p) h1] at hwEq
        exact h1 ⟨w, hw_in_K, hwEq⟩
  · rintro _ ⟨p, hp, rfl⟩
    dsimp only
    by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
    · rcases h1 with ⟨z, hz, hzEq⟩
      rw [← hzEq, hH_K z hz]
      exact hBall_shell ⟨push z, hpush_in_cb z hz, rfl⟩
    · rw [hH_out (f p) h1]
      exact hf_shell ⟨p, hp, rfl⟩

end ManifoldBoundaryBallClear

end ConvexRadExpand

/-! ## Section 4: Sum-Preserving Difference Shift `s24cParDiffShift` & Crossing-Slice Clearer -/

section DiffShift

/-- Exact sum- and angle-preserving radial difference shift:
maps `(‖fst z‖, ‖snd z‖) ↦ (‖fst z‖ - τ, ‖snd z‖ + τ)` while fixing `cliffDirPair z` identically! -/
def s24cParDiffShift (τ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (((‖euc4FstCLM z‖ - τ) / ‖euc4FstCLM z‖) • euc4FstCLM z,
     ((‖euc4SndCLM z‖ + τ) / ‖euc4SndCLM z‖) • euc4SndCLM z)

lemma s24c_parDiffShift_props {τ : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hτ0 : 0 ≤ τ) (hτ16 : τ ≤ 1 / 16) :
    ‖euc4FstCLM (s24cParDiffShift τ z)‖ = ‖euc4FstCLM z‖ - τ ∧
    ‖euc4SndCLM (s24cParDiffShift τ z)‖ = ‖euc4SndCLM z‖ + τ ∧
    ‖euc4FstCLM (s24cParDiffShift τ z)‖ + ‖euc4SndCLM (s24cParDiffShift τ z)‖ =
      ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM (s24cParDiffShift τ z)‖ - ‖euc4SndCLM (s24cParDiffShift τ z)‖ =
      (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) - 2 * τ ∧
    cliffDirPair (s24cParDiffShift τ z) = cliffDirPair z := by
  have hb := cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4) hz
  have hr1 : 0 < ‖euc4FstCLM z‖ := by linarith [hb.1]
  have hr2 : 0 < ‖euc4SndCLM z‖ := by linarith [hb.2.2.1]
  have hp1 : 0 < ‖euc4FstCLM z‖ - τ := by linarith [hb.1]
  have hp2 : 0 < ‖euc4SndCLM z‖ + τ := by linarith [hb.2.2.1]
  have hn1 : ‖euc4FstCLM (s24cParDiffShift τ z)‖ = ‖euc4FstCLM z‖ - τ := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (div_nonneg hp1.le hr1.le), div_mul_cancel₀ _ hr1.ne']
  have hn2 : ‖euc4SndCLM (s24cParDiffShift τ z)‖ = ‖euc4SndCLM z‖ + τ := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (div_nonneg hp2.le hr2.le), div_mul_cancel₀ _ hr2.ne']
  refine ⟨hn1, hn2, by linarith, by linarith, ?_⟩
  unfold cliffDirPair
  congr 1; apply Prod.ext
  · change ‖euc4FstCLM (s24cParDiffShift τ z)‖⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn1, smul_smul]; congr 1; field_simp [hp1.ne', hr1.ne']
  · change ‖euc4SndCLM (s24cParDiffShift τ z)‖⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn2, smul_smul]; congr 1; field_simp [hp2.ne', hr2.ne']

lemma s24c_parDiffShift_zero {z : Euc4} (h1 : euc4FstCLM z ≠ 0) (h2 : euc4SndCLM z ≠ 0) :
    s24cParDiffShift 0 z = z := by
  have hr1 : ‖euc4FstCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  have hr2 : ‖euc4SndCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr h2
  unfold s24cParDiffShift
  rw [sub_zero, add_zero, div_self hr1, div_self hr2, one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma s24c_parDiffShift_continuousOn :
    ContinuousOn (fun p : ℝ × Euc4 => s24cParDiffShift p.1 p.2)
      (Set.univ ×ˢ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}) := by
  let S : Set (ℝ × Euc4) := Set.univ ×ˢ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}
  have hf1 : Continuous (fun p : ℝ × Euc4 => euc4FstCLM p.2) :=
    euc4FstCLM.continuous.comp continuous_snd
  have hf2 : Continuous (fun p : ℝ × Euc4 => euc4SndCLM p.2) :=
    euc4SndCLM.continuous.comp continuous_snd
  have hc1 : ContinuousOn (fun p : ℝ × Euc4 =>
      ((‖euc4FstCLM p.2‖ - p.1) / ‖euc4FstCLM p.2‖) • euc4FstCLM p.2) S :=
    ((hf1.norm.sub continuous_fst).continuousOn.div hf1.norm.continuousOn
      (fun _ hp => norm_ne_zero_iff.mpr hp.2.1)).smul hf1.continuousOn
  have hc2 : ContinuousOn (fun p : ℝ × Euc4 =>
      ((‖euc4SndCLM p.2‖ + p.1) / ‖euc4SndCLM p.2‖) • euc4SndCLM p.2) S :=
    ((hf2.norm.add continuous_fst).continuousOn.div hf2.norm.continuousOn
      (fun _ hp => norm_ne_zero_iff.mpr hp.2.2)).smul hf2.continuousOn
  exact euc2ProdToEuc4CLM.continuous.comp_continuousOn (hc1.prodMk hc2)

/-- Standard model point `(e₀, e₀)` for `cliffDirPair` on `ModelWhitneyQuarter`. -/
def s24cDirE0 : Euc4 := euc2ProdToEuc4 (torusBaseE0, torusBaseE0)

/-- Compact model crossing-tube box around `(R₁ + R₂ ≈ a_sum, cliffDirPair ≈ (e₀, e₀), R₁ - R₂ ∈ [w_lo, w_hi])`. -/
def s24cCrossTubeBox (a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_hi : ℝ) : Set Euc4 :=
  {z : Euc4 | |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - a_sum| ≤ δ_a ∧
    w_lo ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ w_hi ∧
    δ_dir_lo ≤ dist (cliffDirPair z) s24cDirE0 ∧
    dist (cliffDirPair z) s24cDirE0 ≤ δ_dir_hi}

lemma s24c_crossTubeBox_cliffRhoSq {a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_hi : ℝ}
    (ha : |a_sum - 2| ≤ 1 / 100) (hδa : δ_a ≤ 1 / 200)
    (hwlo : -(1 / 100 : ℝ) ≤ w_lo) (hwhi : w_hi ≤ 1 / 100)
    {z : Euc4} (hz : z ∈ s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_hi) :
    cliffRhoSq z ≤ (1 / 64 : ℝ) ^ 2 ∧ (63 / 64 : ℝ) < ‖euc4FstCLM z‖ ∧
    0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖ := by
  have hsum : |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - 2| ≤ 3 / 200 := by
    have htri := abs_add_le (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - a_sum) (a_sum - 2)
    rw [sub_add_sub_cancel] at htri; linarith [hz.1]
  have hdiff : |‖euc4FstCLM z‖ - ‖euc4SndCLM z‖| ≤ 1 / 100 :=
    abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2.1]⟩
  have hsum_sq : (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - 2) ^ 2 ≤ (3 / 200 : ℝ) ^ 2 := by
    nlinarith [(abs_le.mp hsum).1, (abs_le.mp hsum).2]
  have hdiff_sq : (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    nlinarith [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2]
  have hid : 2 * cliffRhoSq z =
      (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - 2) ^ 2 + (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) ^ 2 := by
    unfold cliffRhoSq; ring
  have h1 : (63 / 64 : ℝ) < ‖euc4FstCLM z‖ := by
    linarith [(abs_le.mp hsum).1, (abs_le.mp hdiff).1]
  have h2 : 0 < ‖euc4SndCLM z‖ := by
    linarith [(abs_le.mp hsum).1, (abs_le.mp hdiff).2]
  exact ⟨by linarith, h1, by linarith, h2⟩

lemma s24c_continuousOn_cliffDirPair :
    ContinuousOn cliffDirPair {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := by
  unfold cliffDirPair
  refine euc2ProdToEuc4CLM.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · exact (euc4FstCLM.continuous.norm.continuousOn.inv₀ fun _ hz => norm_ne_zero_iff.mpr hz.1).smul
      euc4FstCLM.continuous.continuousOn
  · exact (euc4SndCLM.continuous.norm.continuousOn.inv₀ fun _ hz => norm_ne_zero_iff.mpr hz.2).smul
      euc4SndCLM.continuous.continuousOn

lemma isCompact_s24cCrossTubeBox {a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_hi : ℝ}
    (ha : |a_sum - 2| ≤ 1 / 100) (hδa : δ_a ≤ 1 / 200)
    (hwlo : -(1 / 100 : ℝ) ≤ w_lo) (hwhi : w_hi ≤ 1 / 100) :
    IsCompact (s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_hi) := by
  let S₀ : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ (1 / 64 : ℝ) ^ 2}
  have hS₀_cl : IsClosed S₀ := isClosed_le continuous_cliffRhoSq continuous_const
  have hS₀_sub : S₀ ⊆ Metric.closedBall (0 : Euc4) 2 := fun _ hz =>
    Metric.ball_subset_closedBall (cliffRhoSq_lt_bounds (by norm_num) (by norm_num) hz).2.2.2.2
  have hS₀_cpt : IsCompact S₀ := (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hS₀_cl hS₀_sub
  have hS₀_nz : S₀ ⊆ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun z hz => by
    have hb := cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num : (1 / 64 : ℝ) ≤ 1 / 4) hz
    exact ⟨norm_pos_iff.mp (by linarith [hb.1]), norm_pos_iff.mp (by linarith [hb.2.2.1])⟩
  have hDist_cont : ContinuousOn (fun z => dist (cliffDirPair z) s24cDirE0) S₀ :=
    (continuous_id.dist continuous_const).comp_continuousOn (s24c_continuousOn_cliffDirPair.mono hS₀_nz)
  have hDir_cl : IsClosed (S₀ ∩ {z | δ_dir_lo ≤ dist (cliffDirPair z) s24cDirE0 ∧
      dist (cliffDirPair z) s24cDirE0 ≤ δ_dir_hi}) :=
    hDist_cont.preimage_isClosed_of_isClosed hS₀_cl
      ((isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const))
  have hEq : s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_hi =
      (S₀ ∩ {z | δ_dir_lo ≤ dist (cliffDirPair z) s24cDirE0 ∧ dist (cliffDirPair z) s24cDirE0 ≤ δ_dir_hi}) ∩
      ({z | |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - a_sum| ≤ δ_a} ∩
       ({z | w_lo ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
        {z | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ w_hi})) := by
    ext z; constructor
    · intro hz
      exact ⟨⟨(s24c_crossTubeBox_cliffRhoSq ha hδa hwlo hwhi hz).1, hz.2.2.2⟩,
        hz.1, hz.2.1, hz.2.2.1⟩
    · rintro ⟨⟨_, hdir⟩, h1, h2, h3⟩; exact ⟨h1, h2, h3, hdir⟩
  rw [hEq]
  refine hS₀_cpt.of_isClosed_subset (hDir_cl.inter
    ((isClosed_le (((euc4FstCLM.continuous.norm.add euc4SndCLM.continuous.norm).sub continuous_const).abs)
      continuous_const).inter
     ((isClosed_le continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
      (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)))) ?_
  intro z hz; exact hz.1.1

/-- Continuous trapezoidal cutoff on `[a, d]` equal to `1` on `[b, c]` and `0` outside `(a, d)`. -/
def s24cTrapBump (a b c d x : ℝ) : ℝ :=
  min (max 0 (min 1 ((x - a) / (b - a)))) (max 0 (min 1 ((d - x) / (d - c))))

lemma s24c_trapBump_continuous (a b c d : ℝ) : Continuous (s24cTrapBump a b c d) :=
  (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))).min
    (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _)))

lemma s24c_trapBump_bounds (a b c d x : ℝ) :
    0 ≤ s24cTrapBump a b c d x ∧ s24cTrapBump a b c d x ≤ 1 :=
  ⟨le_min (le_max_left _ _) (le_max_left _ _),
    (min_le_left _ _).trans (max_le zero_le_one (min_le_left _ _))⟩

lemma s24c_trapBump_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hx1 : b ≤ x) (hx2 : x ≤ c) :
    s24cTrapBump a b c d x = 1 := by
  have h1 : 1 ≤ (x - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  have h2 : 1 ≤ (d - x) / (d - c) := (one_le_div (sub_pos.mpr hcd)).mpr (by linarith)
  dsimp only [s24cTrapBump]
  rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_left h2, max_eq_right zero_le_one, min_self]

lemma s24c_trapBump_zero_left {a b c d x : ℝ} (hab : a < b) (hx : x ≤ a) :
    s24cTrapBump a b c d x = 0 := by
  have h1 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  dsimp only [s24cTrapBump]
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1, min_eq_left (le_max_left _ _)]

lemma s24c_trapBump_zero_right {a b c d x : ℝ} (hcd : c < d) (hx : d ≤ x) :
    s24cTrapBump a b c d x = 0 := by
  have h2 : (d - x) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  dsimp only [s24cTrapBump]
  rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2, min_eq_right (le_max_left _ _)]

section ManifoldCrossingClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 800000 in
/-- **Manifold Crossing-Slice Clearer (`s24c_06c5b_clear_crossing_slice_preserve_narrowShell`)**:
Clears the inner crossing box `T_inner = s24cCrossTubeBox a_sum (δ_a/2) (2*δ_dir_lo) (δ_dir_hi/2) w_mid w_hi`
(straddling `{R₁ - R₂ = 0}`) by pushing in the `- (R₁ - R₂)` direction inside the outer box
`T_outer = s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_out`, preserving `K_other`,
`s24cNarrowShellCUnion Qv c`, `U_shell`, and `f '' parabLensBdry2D`! -/
theorem s24c_06c5b_clear_crossing_slice_preserve_narrowShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (l : Qv.Q.S.κ) {c a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_tap w_mid w_hi w_out τ : ℝ}
    (_hc0 : 0 < c) (_hc64 : c ≤ 1 / 64)
    (ha : |a_sum - 2| ≤ 1 / 100) (hδa0 : 0 < δ_a) (hδa : δ_a ≤ 1 / 200)
    (hdlo0 : 0 < δ_dir_lo) (hd_ord : 2 * δ_dir_lo < δ_dir_hi / 2)
    (hwlo_bd : -(1 / 100 : ℝ) ≤ w_lo)
    (hwtap_lo : w_lo + 2 * τ ≤ w_tap)
    (hwtap_mid : w_tap < w_mid)
    (hwmid_neg : w_mid < 0)
    (hwhi_pos : 0 < w_hi)
    (hwhi_out : w_hi < w_out)
    (hwout_c : w_out ≤ min c (1 / 100))
    (hτ0 : 0 < τ) (hτ_push : -2 * τ < w_mid) (hτ16 : τ ≤ 1 / 16)
    {K_other U_shell : Set M}
    (hOuter_disj_other : Disjoint
      ((Qv.Q.cornerChart l).chart.scaledEmbed ''
        s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_out) K_other)
    (hOuter_shell : (Qv.Q.cornerChart l).chart.scaledEmbed ''
      s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_out ⊆ U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid_other : Disjoint (f '' parabLens2D) K_other)
    (hf_avoid_par : Disjoint (f '' parabLens2D) (s24cNarrowShellCUnion Qv c))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      ((Qv.Q.cornerChart l).chart.scaledEmbed ''
        s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_out)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_other ∪ s24cNarrowShellCUnion Qv c ∪
          ((Qv.Q.cornerChart l).chart.scaledEmbed ''
            s24cCrossTubeBox a_sum (δ_a / 2) (2 * δ_dir_lo) (δ_dir_hi / 2) w_mid w_hi)) ∧
      f' '' parabLens2D ⊆ U_shell := by
  let C := (Qv.Q.cornerChart l).chart
  have hC4 : 4 * C.scale ≤ C.radius := (Qv.Q.cornerChart l).scale_four.le
  have hwout100 : w_out ≤ 1 / 100 := hwout_c.trans (min_le_right _ _)
  have hwout_le_c : w_out ≤ c := hwout_c.trans (min_le_left _ _)
  let T_outer : Set Euc4 := s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_lo w_out
  let T_inner : Set Euc4 := s24cCrossTubeBox a_sum (δ_a / 2) (2 * δ_dir_lo) (δ_dir_hi / 2) w_mid w_hi
  let K_supp : Set Euc4 := s24cCrossTubeBox a_sum δ_a δ_dir_lo δ_dir_hi w_tap w_out
  have hwtap_bd : -(1 / 100 : ℝ) ≤ w_tap := by linarith
  have hKsupp_sub_outer : K_supp ⊆ T_outer := fun z hz =>
    ⟨hz.1, by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩
  have hKsupp_cpt : IsCompact K_supp := isCompact_s24cCrossTubeBox ha hδa hwtap_bd hwout100
  have hTouter_cliff (z : Euc4) (hz : z ∈ T_outer) : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2 :=
    (s24c_crossTubeBox_cliffRhoSq ha hδa hwlo_bd hwout100 hz).1.trans (by norm_num)
  have hTouter_sub4 (z : Euc4) (hz : z ∈ T_outer) : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds (by norm_num) (by norm_num) (hTouter_cliff z hz)).2.2.2.2)
  have hKsupp_sub4 : K_supp ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    hTouter_sub4 z (hKsupp_sub_outer hz)
  have hTinner_sub_K : T_inner ⊆ K_supp := fun z hz =>
    ⟨hz.1.trans (by linarith), by linarith [hz.2.1], by linarith [hz.2.2.1],
      by linarith [hz.2.2.2.1], by linarith [hz.2.2.2.2]⟩
  -- Product trapezoidal bump `ψ` supported in `K_supp`, equal to `1` on `T_inner`, `0` on `frontier K_supp`:
  let χ_sum : Euc4 → ℝ := fun z =>
    s24cTrapBump (a_sum - δ_a) (a_sum - δ_a / 2) (a_sum + δ_a / 2) (a_sum + δ_a)
      (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖)
  let χ_dir : Euc4 → ℝ := fun z =>
    s24cTrapBump δ_dir_lo (2 * δ_dir_lo) (δ_dir_hi / 2) δ_dir_hi (dist (cliffDirPair z) s24cDirE0)
  let χ_diff : Euc4 → ℝ := fun z =>
    s24cTrapBump w_tap w_mid w_hi w_out (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖)
  let ψ : Euc4 → ℝ := fun z => χ_sum z * χ_dir z * χ_diff z
  have hψ_bounds (z : Euc4) : 0 ≤ ψ z ∧ ψ z ≤ 1 := by
    have h1 := s24c_trapBump_bounds (a_sum - δ_a) (a_sum - δ_a / 2) (a_sum + δ_a / 2) (a_sum + δ_a)
      (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖)
    have h2 := s24c_trapBump_bounds δ_dir_lo (2 * δ_dir_lo) (δ_dir_hi / 2) δ_dir_hi (dist (cliffDirPair z) s24cDirE0)
    have h3 := s24c_trapBump_bounds w_tap w_mid w_hi w_out (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖)
    have h12 : χ_sum z * χ_dir z ≤ 1 := by
      dsimp only [χ_sum, χ_dir]; nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h12_nn : 0 ≤ χ_sum z * χ_dir z := mul_nonneg h1.1 h2.1
    exact ⟨mul_nonneg h12_nn h3.1, by dsimp only [ψ]; nlinarith [h12_nn, h12, h3.1, h3.2]⟩
  have hψ_cont : ContinuousOn ψ K_supp := by
    have hK_nz : K_supp ⊆ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun z hz => by
      have h := s24c_crossTubeBox_cliffRhoSq ha hδa hwtap_bd hwout100 hz
      exact ⟨norm_pos_iff.mp h.2.2.1, norm_pos_iff.mp h.2.2.2⟩
    have hc1 : ContinuousOn χ_sum K_supp :=
      ((s24c_trapBump_continuous _ _ _ _).comp (euc4FstCLM.continuous.norm.add euc4SndCLM.continuous.norm)).continuousOn
    have hc2 : ContinuousOn χ_dir K_supp :=
      (s24c_trapBump_continuous _ _ _ _).comp_continuousOn
        ((continuous_id.dist continuous_const).comp_continuousOn (s24c_continuousOn_cliffDirPair.mono hK_nz))
    have hc3 : ContinuousOn χ_diff K_supp :=
      ((s24c_trapBump_continuous _ _ _ _).comp (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).continuousOn
    exact (hc1.mul hc2).mul hc3
  let push : Euc4 → Euc4 := fun z => s24cParDiffShift (τ * ψ z) z
  have hpush_cont : ContinuousOn push K_supp := by
    have hpair : ContinuousOn (fun z : Euc4 => (τ * ψ z, z)) K_supp :=
      (continuousOn_const.mul hψ_cont).prodMk continuousOn_id
    change ContinuousOn ((fun p : ℝ × Euc4 => s24cParDiffShift p.1 p.2) ∘ fun z : Euc4 => (τ * ψ z, z)) K_supp
    refine s24c_parDiffShift_continuousOn.comp hpair fun z hz => ?_
    have h := s24c_crossTubeBox_cliffRhoSq ha hδa hwtap_bd hwout100 hz
    exact ⟨Set.mem_univ _, norm_pos_iff.mp h.2.2.1, norm_pos_iff.mp h.2.2.2⟩
  have hpush_bdy : ∀ z ∈ frontier K_supp, push z = z := fun z hz => by
    have hzK : z ∈ K_supp := hKsupp_cpt.isClosed.closure_eq ▸ hz.1
    have hnz := s24c_crossTubeBox_cliffRhoSq ha hδa hwtap_bd hwout100 hzK
    -- If all 5 inequalities of `K_supp` were strict, `z` would lie in `interior K_supp`:
    have hOpen_strict : IsOpen ({w : Euc4 | cliffRhoSq w < (1 / 32 : ℝ) ^ 2} ∩
        {w : Euc4 | |‖euc4FstCLM w‖ + ‖euc4SndCLM w‖ - a_sum| < δ_a ∧
          w_tap < ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ∧
          ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ < w_out ∧
          δ_dir_lo < dist (cliffDirPair w) s24cDirE0 ∧
          dist (cliffDirPair w) s24cDirE0 < δ_dir_hi}) := by
      let U₀ : Set Euc4 := {w : Euc4 | cliffRhoSq w < (1 / 32 : ℝ) ^ 2}
      have hU₀_open : IsOpen U₀ := isOpen_lt continuous_cliffRhoSq continuous_const
      have hU₀_nz : U₀ ⊆ {w : Euc4 | euc4FstCLM w ≠ 0 ∧ euc4SndCLM w ≠ 0} := fun w hw => by
        have hb := cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num : (1 / 32 : ℝ) ≤ 1 / 4) hw.le
        exact ⟨norm_pos_iff.mp (by linarith [hb.1]), norm_pos_iff.mp (by linarith [hb.2.2.1])⟩
      have hDist_c : ContinuousOn (fun w => dist (cliffDirPair w) s24cDirE0) U₀ :=
        (continuous_id.dist continuous_const).comp_continuousOn (s24c_continuousOn_cliffDirPair.mono hU₀_nz)
      have hO_dir : IsOpen (U₀ ∩ {w | δ_dir_lo < dist (cliffDirPair w) s24cDirE0 ∧
          dist (cliffDirPair w) s24cDirE0 < δ_dir_hi}) :=
        hDist_c.isOpen_inter_preimage hU₀_open
          ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const))
      have hEq : U₀ ∩ {w : Euc4 | |‖euc4FstCLM w‖ + ‖euc4SndCLM w‖ - a_sum| < δ_a ∧
          w_tap < ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ∧
          ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ < w_out ∧
          δ_dir_lo < dist (cliffDirPair w) s24cDirE0 ∧
          dist (cliffDirPair w) s24cDirE0 < δ_dir_hi} =
        (U₀ ∩ {w | δ_dir_lo < dist (cliffDirPair w) s24cDirE0 ∧
          dist (cliffDirPair w) s24cDirE0 < δ_dir_hi}) ∩
        ({w | |‖euc4FstCLM w‖ + ‖euc4SndCLM w‖ - a_sum| < δ_a} ∩
         ({w | w_tap < ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖} ∩
          {w | ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ < w_out})) := by ext w; simp; tauto
      rw [hEq]
      exact hO_dir.inter
        ((isOpen_lt (((euc4FstCLM.continuous.norm.add euc4SndCLM.continuous.norm).sub continuous_const).abs)
          continuous_const).inter
         ((isOpen_lt continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
          (isOpen_lt (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)))
    have hStrict_sub : ({w : Euc4 | cliffRhoSq w < (1 / 32 : ℝ) ^ 2} ∩
        {w : Euc4 | |‖euc4FstCLM w‖ + ‖euc4SndCLM w‖ - a_sum| < δ_a ∧
          w_tap < ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ∧
          ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ < w_out ∧
          δ_dir_lo < dist (cliffDirPair w) s24cDirE0 ∧
          dist (cliffDirPair w) s24cDirE0 < δ_dir_hi}) ⊆ K_supp := fun _ hw =>
      ⟨hw.2.1.le, hw.2.2.1.le, hw.2.2.2.1.le, hw.2.2.2.2.1.le, hw.2.2.2.2.2.le⟩
    have hnot_all : ¬ (|‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - a_sum| < δ_a ∧
        w_tap < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
        ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < w_out ∧
        δ_dir_lo < dist (cliffDirPair z) s24cDirE0 ∧
        dist (cliffDirPair z) s24cDirE0 < δ_dir_hi) := fun hall =>
      hz.2 (interior_maximal hStrict_sub hOpen_strict ⟨hnz.1.trans_lt (by norm_num), hall⟩)
    have hψ0 : ψ z = 0 := by
      dsimp only [ψ, χ_sum, χ_dir, χ_diff]
      by_cases h1 : |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - a_sum| < δ_a
      · by_cases h2 : w_tap < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖
        · by_cases h3 : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < w_out
          · by_cases h4 : δ_dir_lo < dist (cliffDirPair z) s24cDirE0
            · have h5 : δ_dir_hi ≤ dist (cliffDirPair z) s24cDirE0 :=
                not_lt.mp fun h => hnot_all ⟨h1, h2, h3, h4, h⟩
              rw [s24c_trapBump_zero_right (by linarith) h5, mul_zero, zero_mul]
            · rw [s24c_trapBump_zero_left (by linarith) (not_lt.mp h4), mul_zero, zero_mul]
          · rw [s24c_trapBump_zero_right hwhi_out (not_lt.mp h3), mul_zero]
        · rw [s24c_trapBump_zero_left hwtap_mid (not_lt.mp h2), mul_zero]
      · have hge := not_lt.mp h1
        rcases le_or_gt (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖) a_sum with hle | hgt
        · have hl : ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ ≤ a_sum - δ_a := by
            rw [abs_of_nonpos (by linarith)] at hge; linarith
          rw [s24c_trapBump_zero_left (by linarith) hl, zero_mul, zero_mul]
        · have hr : a_sum + δ_a ≤ ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ := by
            rw [abs_of_pos (by linarith)] at hge; linarith
          rw [s24c_trapBump_zero_right (by linarith) hr, zero_mul, zero_mul]
    dsimp only [push]; rw [hψ0, mul_zero]
    exact s24c_parDiffShift_zero (norm_pos_iff.mp hnz.2.2.1) (norm_pos_iff.mp hnz.2.2.2)
  have hpush_in_outer : ∀ z ∈ K_supp, push z ∈ T_outer := fun z hz => by
    have hτψ0 : 0 ≤ τ * ψ z := mul_nonneg hτ0.le (hψ_bounds z).1
    have hτψ16 : τ * ψ z ≤ 1 / 16 := (mul_le_of_le_one_right hτ0.le (hψ_bounds z).2).trans hτ16
    obtain ⟨_, _, hsum, hdiff, hdir⟩ :=
      s24c_parDiffShift_props (hTouter_cliff z (hKsupp_sub_outer hz)) hτψ0 hτψ16
    refine ⟨by rw [hsum]; exact hz.1, ?_, ?_, by rw [hdir]; exact hz.2.2.2⟩
    · rw [hdiff]
      have h1 : τ * ψ z ≤ τ := mul_le_of_le_one_right hτ0.le (hψ_bounds z).2
      linarith [hz.2.1]
    · rw [hdiff]; linarith [hz.2.2.1]
  have hpush_sub4 : ∀ z ∈ K_supp, push z ∈ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    hTouter_sub4 _ (hpush_in_outer z hz)
  obtain ⟨H, hH_cont, hH_K, hH_out⟩ :=
    s24c_06c5b_continuous_chart_patch C hC4 hKsupp_cpt hKsupp_sub4 hpush_cont hpush_bdy hpush_sub4
  -- Helper: any `z ∈ T_outer` with `z ∉ s24cModelNarrowShellC c` MUST have `‖fst z‖ - ‖snd z‖ < 0`:
  have hOuter_neg_of_not_shell : ∀ z ∈ T_outer, z ∉ s24cModelNarrowShellC c →
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 0 := fun z hz hnot => by
    by_contra hge; push Not at hge
    have hcr := s24c_crossTubeBox_cliffRhoSq ha hδa hwlo_bd hwout100 hz
    have hrho : cliffRhoSq z ≤ cliffR0 ^ 2 := by
      rw [cliffR0_sq]; exact hcr.1.trans (by norm_num)
    exact hnot ⟨⟨hrho, by linarith, hcr.2.1.le⟩, hz.2.2.1.trans hwout_le_c⟩
  refine ⟨fun p => H (f p), hH_cont.comp_continuousOn hf_cont, fun p hp => ?_, ?_, ?_⟩
  · exact hH_out (f p) fun hmem => Set.disjoint_left.mp hf_bdry_miss ⟨p, hp, rfl⟩
      (Set.image_mono hKsupp_sub_outer hmem)
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ((hO | hP) | hIn)
    · dsimp only at hO
      by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
      · rcases h1 with ⟨z, hz, hzEq⟩
        rw [← hzEq, hH_K z hz] at hO
        exact Set.disjoint_left.mp hOuter_disj_other ⟨push z, hpush_in_outer z hz, rfl⟩ hO
      · rw [hH_out (f p) h1] at hO
        exact Set.disjoint_left.mp hf_avoid_other ⟨p, hp, rfl⟩ hO
    · dsimp only at hP
      by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
      · rcases h1 with ⟨z, hz, hzEq⟩
        rw [← hzEq, hH_K z hz] at hP
        rcases Set.mem_iUnion.mp hP with ⟨m, w, hw, hwEq⟩
        by_cases hml : m = l
        · subst m
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (s24cModelNarrowShellC_subset_ball2 c hw))
          have hEqw := C.scaledEmbed_injOn hC4 hw4 (hpush_sub4 z hz) hwEq
          have hz_not : z ∉ s24cModelNarrowShellC c := fun hz_in =>
            Set.disjoint_left.mp hf_avoid_par ⟨p, hp, rfl⟩
              (hzEq ▸ Set.mem_iUnion.mpr ⟨l, z, hz_in, rfl⟩)
          have hz_neg := hOuter_neg_of_not_shell z (hKsupp_sub_outer hz) hz_not
          have hτψ0 : 0 ≤ τ * ψ z := mul_nonneg hτ0.le (hψ_bounds z).1
          have hτψ16 : τ * ψ z ≤ 1 / 16 := (mul_le_of_le_one_right hτ0.le (hψ_bounds z).2).trans hτ16
          have hdiff := (s24c_parDiffShift_props (hTouter_cliff z (hKsupp_sub_outer hz)) hτψ0 hτψ16).2.2.2.1
          have hw_ge : 0 ≤ ‖euc4FstCLM (push z)‖ - ‖euc4SndCLM (push z)‖ := by
            rw [← hEqw]; linarith [hw.1.2.1]
          dsimp only [push] at hw_ge; rw [hdiff] at hw_ge; linarith
        · have hwl_img : C.scaledEmbed (push z) ∈ C.imgBall :=
            C.scaledEmbed_subset_imgBall hC4 ⟨push z, hpush_sub4 z hz, rfl⟩
          have hwm_img : (Qv.Q.cornerChart m).chart.scaledEmbed w ∈ (Qv.Q.cornerChart m).chart.imgBall :=
            (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨w, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (s24cModelNarrowShellC_subset_ball2 c hw)), rfl⟩
          exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hml) hwm_img (hwEq ▸ hwl_img)
      · rw [hH_out (f p) h1] at hP
        exact Set.disjoint_left.mp hf_avoid_par ⟨p, hp, rfl⟩ hP
    · dsimp only at hIn
      rcases hIn with ⟨w, hw, hwEq⟩
      by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
      · rcases h1 with ⟨z, hz, hzEq⟩
        rw [← hzEq, hH_K z hz] at hwEq
        have hEq_pz : w = push z :=
          C.scaledEmbed_injOn hC4 (hKsupp_sub4 (hTinner_sub_K hw)) (hpush_sub4 z hz) hwEq
        have hz_not : z ∉ s24cModelNarrowShellC c := fun hz_in =>
          Set.disjoint_left.mp hf_avoid_par ⟨p, hp, rfl⟩
            (hzEq ▸ Set.mem_iUnion.mpr ⟨l, z, hz_in, rfl⟩)
        have hz_neg := hOuter_neg_of_not_shell z (hKsupp_sub_outer hz) hz_not
        have hτψ0 : 0 ≤ τ * ψ z := mul_nonneg hτ0.le (hψ_bounds z).1
        have hτψ16 : τ * ψ z ≤ 1 / 16 := (mul_le_of_le_one_right hτ0.le (hψ_bounds z).2).trans hτ16
        obtain ⟨_, _, hsum, hdiff, hdir⟩ :=
          s24c_parDiffShift_props (hTouter_cliff z (hKsupp_sub_outer hz)) hτψ0 hτψ16
        rw [hEq_pz] at hw
        have hz_sum : |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - a_sum| ≤ δ_a / 2 := by
          have := hw.1; dsimp only [push] at this; rwa [hsum] at this
        have hz_dir : 2 * δ_dir_lo ≤ dist (cliffDirPair z) s24cDirE0 ∧
            dist (cliffDirPair z) s24cDirE0 ≤ δ_dir_hi / 2 := by
          have := hw.2.2.2; dsimp only [push] at this; rwa [hdir] at this
        have hw_mid_le : w_mid ≤ (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) - 2 * (τ * ψ z) := by
          have := hw.2.1; dsimp only [push] at this; rwa [hdiff] at this
        by_cases hmid : w_mid ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖
        · have hχ1 : χ_sum z = 1 :=
            s24c_trapBump_one (by linarith) (by linarith) (by linarith [(abs_le.mp hz_sum).1])
              (by linarith [(abs_le.mp hz_sum).2])
          have hχ2 : χ_dir z = 1 :=
            s24c_trapBump_one (by linarith) (by linarith) hz_dir.1 hz_dir.2
          have hχ3 : χ_diff z = 1 :=
            s24c_trapBump_one hwtap_mid hwhi_out hmid (by linarith)
          have hψ1 : ψ z = 1 := by dsimp only [ψ]; rw [hχ1, hχ2, hχ3, mul_one, mul_one]
          rw [hψ1, mul_one] at hw_mid_le; linarith
        · linarith
      · rw [hH_out (f p) h1] at hwEq
        exact h1 ⟨w, hTinner_sub_K hw, hwEq⟩
  · rintro _ ⟨p, hp, rfl⟩
    dsimp only
    by_cases h1 : f p ∈ C.scaledEmbed '' K_supp
    · rcases h1 with ⟨z, hz, hzEq⟩
      rw [← hzEq, hH_K z hz]
      exact hOuter_shell ⟨push z, hpush_in_outer z hz, rfl⟩
    · rw [hH_out (f p) h1]
      exact hf_shell ⟨p, hp, rfl⟩

end ManifoldCrossingClear

end DiffShift

#print axioms s24c_06c5b_fullTorProtected_narrowShellC
#print axioms s24c_06c5b_exact_sep_of_narrowShellC_stepC
#print axioms s24c_06c5b_continuous_chart_patch
#print axioms s24c_06c5b_clear_boundary_ball_preserve_narrowShell
#print axioms s24c_06c5b_clear_crossing_slice_preserve_narrowShell

end Poincare4DModern.Core
