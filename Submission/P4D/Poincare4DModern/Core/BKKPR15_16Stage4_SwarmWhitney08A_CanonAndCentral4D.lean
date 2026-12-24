import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Canon4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney05_CleanCornerChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 08A — Canonical Lift Witness, Unconditional `BadCentral`, and Radial Cap Reparametrization

First half of Module 08 (`Frontier #2 v4 → P1AWhitneyCompletionHyp_v4_canon`), providing four
unconditional geometric engines (all standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Clean Corner-Chart Shrinking & `SwarmCliffordModelLiftEq` Canonical Witness**:
   - `SmoothChart4D.swarmW08Shrink` & `SmoothTransverseChart.swarmW08Shrink`: shrinks any clean
     corner chart by a factor `c ∈ (0, 1]`, preserving `center_eq`, `scale_four`, `imgBall_small`,
     `planeA_subset`, `planeB_subset`, cleanliness on `closedBall 0 4`, AND `ModelWhitneyQuarter`
     normal form (since `ModelWhitneyQuarter` is a cone!).
   - `swarmW08_exists_shrink_disjoint_closed`: shrinks a clean corner chart so its entire `imgBall`
     (hence the lifted Clifford body thickening, puncture, and both raw meridians!) is 100% disjoint
     from any closed set `Z` missing the corner (e.g. a locally finite union of filling discs in
     `M \ obstacleWExt`).
   - `swarmW08_liftEq_of_cleanLift` & `swarmW08_liftEq_of_w05CliffordModel`: proves that whenever a
     `P1APreparedStage3Output_v4` uses `swarmLiftCliffordModel` at a clean corner chart — and in
     particular Module 05's `swarmW05CleanCornerChart` + `swarmW05CliffordModel` — all four fields
     of `SwarmCliffordModelLiftEq Qv` hold unconditionally!
   - `swarmW08_clause1_and_clause5_clifford_of_lift`: packages all 5 Clause-1 puncture fields and
     all 6 Clause-5 Clifford-model agreement fields directly from any `swarmLiftCliffordModel`.

2. **Unconditional `Q.BadCentral` (`P1APreparedStage3Output_piece.swarmW08_badCentral`)**:
   - Proves `Q.BadCentral` (`∀ k, ∀ x ∈ Q.whitneyBad k, ‖(x : Euc 2)‖ < 1 / 2`) **100%
     unconditionally for EVERY `Q : P1APreparedStage3Output_piece η_fill P`**, with ZERO extra
     hypotheses!
   - Cross-disc hits (`l ≠ k`) with `‖x‖ ≥ 1/2` contradict `Q.inner_match` + `Q.foreign_core_clear`.
   - Self-hits (`l = k, x ≠ y`) with `‖x‖ ≥ 1/2` lie in the open protected band
     `Q.bandStart k < ‖x‖ < 1` (`whitney_dp_open` + `bandStart_lt_half`); by the inverse function
     theorem (`whitney_bij_fderiv`) + `Q.band_regular_injective`, every nearby core point near `y`
     would hit the core near `x`, yielding infinitely many self-double-points and contradicting
     `Q.S.whitney_finite_dp k`!

3. **Orientation-Preserving Radial Cap Reparametrization (`SwarmW08CapParam`, `SmoothCap4D.swarmW08Reparam`)**:
   - Proves `SmoothEucDiffeo.det_fderiv_pos_of_fix_outer`: any `SmoothEucDiffeo 2` fixing an outer
     region `{R₀ ≤ ‖u‖}` pointwise has strictly positive Jacobian determinant everywhere (by IVT).
   - Builds `swarmW08_exists_radialShrinkParam`: for any `R < 1`, an explicit `SwarmW08CapParam`
     fixing a boundary collar `{1 - η/4 ≤ ‖u‖}` pointwise, acting as exact linear scaling
     `z ↦ (3 * R') • z` on `closedBall 0 (1/3)` onto `closedBall 0 R'`, mapping all preimages of
     `closedBall 0 R` strictly inside `‖u‖ ≤ 1/3 < 1/2`.
   - Proves `SmoothCap4D.swarmW08Reparam` preserves `SmoothCap4D b` (same boundary, `bij_fderiv`,
     `open_disj_bdy`), exact `Set.range` of framing & core, `IsManifoldTransverseAt 4`, exact
     `manifoldTransverseSign4D orient`, AND **exact pointwise `whitneySegLoop` equality** on the
     linear inner disc `{‖x‖ ≤ 1/3}` (zero homotopy needed!).
   - Proves finiteness of cap intersection preimages (`swarmW08_cap_bad_finite`) and selective
     reparametrization (`swarmW08_exists_cap_central_reparam`) achieving `cap_inter_central` while
     keeping `capB` unchanged (`SwarmW08CapParam.refl`) so `capB_matches_model_collar` is preserved!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Clean Corner-Chart Shrinking & `SwarmCliffordModelLiftEq` Canonical Witness -/

section CleanChartAndCanonLift

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- On ANY `SmoothChart4D` clean for an obstacle `Obs` on `closedBall 0 4`, the lifted shifted
Clifford model body thickening is disjoint from `Obs`. -/
theorem swarmW08_cleanChart_body_clear {Obs : Set M} (C : SmoothChart4D M K)
    (hClean : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, C.scaledEmbed z ∈ Obs → z ∈ PlaneA ∪ PlaneB) :
    Disjoint (C.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hObs
  exact Set.disjoint_left.mp swarmW05_body_disjoint_planes hz
    (hClean z (swarmW05_body_subset_closedBall4 hz) hObs)

/-- On ANY `SmoothChart4D` clean for an obstacle `Obs` on `closedBall 0 4`, the lifted shifted
Clifford model puncture framing is disjoint from `Obs`. -/
theorem swarmW08_cleanChart_puncture_clear {Obs : Set M} (C : SmoothChart4D M K)
    (hClean : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, C.scaledEmbed z ∈ Obs → z ∈ PlaneA ∪ PlaneB) :
    Disjoint (C.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hObs
  exact Set.disjoint_left.mp swarmW05_puncture_disjoint_planes hz
    (hClean z (swarmW05_puncture_subset_closedBall4 hz) hObs)

/-- Shrink both `radius` and `scale` of a `SmoothChart4D` by `c ∈ (0, 1]`. -/
def SmoothChart4D.swarmW08Shrink (C : SmoothChart4D M K) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    SmoothChart4D M K where
  e := C.e
  e_mem_atlas := C.e_mem_atlas
  center := C.center
  radius := c * C.radius
  radius_pos := mul_pos hc0 C.radius_pos
  scale := c * C.scale
  scale_pos := mul_pos hc0 C.scale_pos
  closedBall_subset_target :=
    (Metric.closedBall_subset_closedBall (mul_le_of_le_one_left C.radius_pos.le hc1)).trans
      C.closedBall_subset_target
  disjoint_K :=
    C.disjoint_K.mono_left (Set.image_mono
      (Metric.closedBall_subset_closedBall (mul_le_of_le_one_left C.radius_pos.le hc1)))

lemma SmoothChart4D.swarmW08Shrink_scaledEmbed (C : SmoothChart4D M K) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (z : Euc4) :
    (C.swarmW08Shrink hc0 hc1).scaledEmbed z = C.scaledEmbed (c • z) := by
  change C.e.symm (C.center + (c * C.scale) • z) = C.e.symm (C.center + C.scale • (c • z))
  rw [mul_comm, mul_smul]

lemma SmoothChart4D.swarmW08Shrink_imgBall_subset (C : SmoothChart4D M K) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (C.swarmW08Shrink hc0 hc1).imgBall ⊆ C.imgBall :=
  Set.image_mono (Metric.closedBall_subset_closedBall (mul_le_of_le_one_left C.radius_pos.le hc1))

/-- `ModelWhitneyQuarter` is a cone invariant under positive scalar multiplication. -/
lemma swarmW08_smul_mem_whitneyQuarter_iff {c : ℝ} (hc : 0 < c) {z : Euc4} :
    c • z ∈ DiffTop.ModelWhitneyQuarter ↔ z ∈ DiffTop.ModelWhitneyQuarter := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have h0' : 0 ≤ c * z 0 := h0
    have h1' : c * z 1 = 0 := h1
    have h2' : 0 ≤ c * z 2 := h2
    have h3' : c * z 3 = 0 := h3
    exact ⟨nonneg_of_mul_nonneg_right h0' hc, (mul_eq_zero.mp h1').resolve_left hc.ne',
      nonneg_of_mul_nonneg_right h2' hc, (mul_eq_zero.mp h3').resolve_left hc.ne'⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨mul_nonneg hc.le h0, by change c * z 1 = 0; rw [h1, mul_zero],
      mul_nonneg hc.le h2, by change c * z 3 = 0; rw [h3, mul_zero]⟩

/-- Shrink a `SmoothTransverseChart` by `c ∈ (0, 1]`, preserving center, `4 * scale < radius`,
control smallness, and both coordinate-plane inclusions. -/
def SmoothTransverseChart.swarmW08Shrink {δ : ControlRadius} {A B : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    SmoothTransverseChart r δ K A B p where
  chart := T.chart.swarmW08Shrink hc0 hc1
  center_eq := by
    rw [T.chart.swarmW08Shrink_scaledEmbed hc0 hc1, smul_zero, T.center_eq]
  scale_four := by
    change 4 * (c * T.chart.scale) < c * T.chart.radius
    have h := mul_lt_mul_of_pos_left T.scale_four hc0
    linarith
  imgBall_small := T.imgBall_small.mono (T.chart.swarmW08Shrink_imgBall_subset hc0 hc1)
  planeA_subset := by
    rintro _ ⟨z, ⟨hzA, hz1⟩, rfl⟩
    rw [T.chart.swarmW08Shrink_scaledEmbed hc0 hc1]
    refine T.planeA_subset ⟨c • z, ⟨swarmW05_smul_mem_planeA hzA, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hz1 ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith [norm_nonneg z]
  planeB_subset := by
    rintro _ ⟨z, ⟨hzB, hz1⟩, rfl⟩
    rw [T.chart.swarmW08Shrink_scaledEmbed hc0 hc1]
    refine T.planeB_subset ⟨c • z, ⟨swarmW05_smul_mem_planeB hzB, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hz1 ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith [norm_nonneg z]

lemma SmoothTransverseChart.swarmW08Shrink_scaledEmbed {δ : ControlRadius} {A B : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (z : Euc4) :
    (T.swarmW08Shrink hc0 hc1).chart.scaledEmbed z = T.chart.scaledEmbed (c • z) :=
  T.chart.swarmW08Shrink_scaledEmbed hc0 hc1 z

/-- Shrinking preserves cleanliness on `closedBall 0 4`. -/
theorem SmoothTransverseChart.swarmW08Shrink_clean {δ : ControlRadius} {A B Obs : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hClean : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, T.chart.scaledEmbed z ∈ Obs → z ∈ PlaneA ∪ PlaneB) :
    ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (T.swarmW08Shrink hc0 hc1).chart.scaledEmbed z ∈ Obs → z ∈ PlaneA ∪ PlaneB := by
  intro z hz hObs
  rw [T.swarmW08Shrink_scaledEmbed hc0 hc1] at hObs
  have hcz : c • z ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith [norm_nonneg z]
  rcases hClean (c • z) hcz hObs with hA | hB
  · exact Or.inl (swarmW05_mem_planeA_of_smul hc0.ne' hA)
  · exact Or.inr (swarmW05_mem_planeB_of_smul hc0.ne' hB)

/-- Shrinking preserves `ModelWhitneyQuarter` normal form on `closedBall 0 4`. -/
theorem SmoothTransverseChart.swarmW08Shrink_quarterNormalForm {δ : ControlRadius}
    {A B D : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hQ : D ∩ T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      T.chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) :
    D ∩ (T.swarmW08Shrink hc0 hc1).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      (T.swarmW08Shrink hc0 hc1).chart.scaledEmbed ''
        (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) := by
  have hInj := T.chart.scaledEmbed_injOn T.scale_four.le
  have hcz_mem : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, c • z ∈ Metric.closedBall (0 : Euc4) 4 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith [norm_nonneg z]
  ext q
  constructor
  · rintro ⟨hqD, z, hz4, rfl⟩
    rw [T.swarmW08Shrink_scaledEmbed hc0 hc1] at hqD ⊢
    have hmem : T.chart.scaledEmbed (c • z) ∈
        D ∩ T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
      ⟨hqD, c • z, hcz_mem z hz4, rfl⟩
    rw [hQ] at hmem
    obtain ⟨w, ⟨hwQ, hw4⟩, hEq⟩ := hmem
    have hzw : w = c • z := hInj hw4 (hcz_mem z hz4) hEq
    rw [hzw] at hwQ
    exact ⟨z, ⟨(swarmW08_smul_mem_whitneyQuarter_iff hc0).mp hwQ, hz4⟩,
      T.swarmW08Shrink_scaledEmbed hc0 hc1 z⟩
  · rintro ⟨z, ⟨hzQ, hz4⟩, rfl⟩
    rw [T.swarmW08Shrink_scaledEmbed hc0 hc1]
    have hmem : T.chart.scaledEmbed (c • z) ∈
        T.chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) :=
      ⟨c • z, ⟨(swarmW08_smul_mem_whitneyQuarter_iff hc0).mpr hzQ, hcz_mem z hz4⟩, rfl⟩
    rw [← hQ] at hmem
    exact ⟨hmem.1, z, hz4, T.swarmW08Shrink_scaledEmbed hc0 hc1 z⟩

/-- Any `SmoothTransverseChart` centered at `p ∉ Z` (`Z` closed) can be shrunk so its ENTIRE
`imgBall` (hence any lifted Clifford body, puncture, and raw meridians inside it) misses `Z`. -/
theorem swarmW08_exists_shrink_disjoint_closed {δ : ControlRadius} {A B Z : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) (hZ : IsClosed Z) (hpZ : p ∉ Z) :
    ∃ (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1),
      Disjoint (T.swarmW08Shrink hc0 hc1).chart.imgBall Z := by
  have hc_tgt : T.chart.center ∈ T.chart.e.target :=
    T.chart.closedBall_subset_target (Metric.mem_closedBall_self T.chart.radius_pos.le)
  have hcont : ContinuousAt T.chart.e.symm T.chart.center :=
    T.chart.e.continuousAt_symm hc_tgt
  have hval : T.chart.e.symm T.chart.center = p := by
    simpa [SmoothChart4D.scaledEmbed_zero] using T.center_eq
  have hnhds : T.chart.e.symm ⁻¹' Zᶜ ∈ 𝓝 T.chart.center :=
    hcont.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds (by simpa [hval] using hpZ))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let c : ℝ := min 1 (ε / (2 * T.chart.radius))
  have hc0 : 0 < c := lt_min zero_lt_one (div_pos hε_pos (by linarith [T.chart.radius_pos]))
  have hc1 : c ≤ 1 := min_le_left _ _
  refine ⟨c, hc0, hc1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzZ
  have hdist : dist z T.chart.center < ε := by
    have h1 : dist z T.chart.center ≤ c * T.chart.radius := Metric.mem_closedBall.mp hz
    have h2 : c * T.chart.radius ≤ ε / 2 := by
      have hc_le : c ≤ ε / (2 * T.chart.radius) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hc_le T.chart.radius_pos.le
      have hrad : T.chart.radius ≠ 0 := T.chart.radius_pos.ne'
      have hEq : ε / (2 * T.chart.radius) * T.chart.radius = ε / 2 := by field_simp
      linarith
    linarith
  exact hε_sub (Metric.mem_ball.mpr hdist) hzZ

private lemma heq_swarmLiftCliffordModel_of_chart_eq {Obs : Set M}
    {C₁ C₂ : SmoothChart4D M K} (hC : C₁ = C₂)
    (hR₁ : 4 * C₁.scale < C₁.radius) (hR₂ : 4 * C₂.scale < C₂.radius)
    (hKObs : K ⊆ Obs)
    (hB₁ : Disjoint (C₁.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs)
    (hB₂ : Disjoint (C₂.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs)
    (hP₁ : Disjoint (C₁.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs)
    (hP₂ : Disjoint (C₂.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs) :
    HEq (swarmLiftCliffordModel C₁ hR₁ hKObs hB₁ hP₁)
        (swarmLiftCliffordModel C₂ hR₂ hKObs hB₂ hP₂) := by
  subst hC
  exact HEq.rfl

private lemma swarmW08_clause1_and_clause5_aux {Obs : Set M} {C : SmoothChart4D M K}
    {hKObs : K ⊆ Obs} (Wk : SwarmLiftedCliffordModel C hKObs)
    {bQ : FramedDiskBoundary M Obs} (hb : Wk.b_Sigma = bQ)
    (modQ : SmoothModelSurfaceStage4D bQ) (hMod : HEq Wk.model modQ)
    (bodyQ : ThickenedSurface4D bQ) (hBodyQ : modQ.toThickened = bodyQ)
    (hgQ : bodyQ.genus = 1)
    (puncQ : CInfFramedDisc bQ) (hPunc : Wk.punctureCap.disc.framing = puncQ.framing) :
    ∃ (pCap : SmoothCap4D bQ),
      pCap.disc.framing = puncQ.framing ∧
      Function.Injective puncQ.framing ∧
      Disjoint (puncQ.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) bodyQ.thickening ∧
      (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
        ∀ (u v : Euc 2), r₀ < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
          euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v) ∈ modQ.baseOpenDom ∧
          pCap.disc.extMap (euc2ProdToEuc4 (u, v)) =
            modQ.baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v))) ∧
      (∀ p : attachingRegion, Wk.b_Sigma.map p = bQ.map p) ∧
      Wk.model.toThickened.thickening = bodyQ.thickening ∧
      Wk.punctureCap.disc.framing = puncQ.framing ∧
      (∀ p : attachingRegion,
        (Wk.model.toThickened.basisA ((0 : Fin 1).cast Wk.genus_one.symm)).map p =
          (bodyQ.basisA ((0 : Fin 1).cast hgQ.symm)).map p) ∧
      (∀ p : attachingRegion,
        (Wk.model.toThickened.basisB ((0 : Fin 1).cast Wk.genus_one.symm)).map p =
          (bodyQ.basisB ((0 : Fin 1).cast hgQ.symm)).map p) := by
  subst hb
  have hMeq : Wk.model = modQ := eq_of_heq hMod
  subst hMeq
  subst hBodyQ
  refine ⟨Wk.punctureCap, hPunc, hPunc ▸ Wk.puncture_inj,
    hPunc ▸ Wk.puncture_open_disj_body,
    ⟨1 / 2, by norm_num, by norm_num, Wk.puncture_seam_smooth⟩,
    fun _ => rfl, rfl, hPunc, fun _ => rfl, fun _ => rfl⟩

/-- **Canonical Lift Witness from ANY Clean Corner Chart**:
Whenever `Qv : P1APreparedStage3Output_v4 η_fill P` has clean corner charts on `closedBall 0 4` and
`Qv.clifford_model k = swarmLiftCliffordModel ...`, `SwarmCliffordModelLiftEq Qv` holds
unconditionally! -/
theorem swarmW08_liftEq_of_cleanLift [SecondCountableTopology M] {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Qv : P1APreparedStage3Output_v4 η_fill P)
    (hClean : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P Qv.Q.S.F' →
        z ∈ PlaneA ∪ PlaneB)
    (hEq : ∀ k, Qv.clifford_model k =
      swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (swarmW08_cleanChart_body_clear (Qv.Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Qv.Q.cornerChart k).chart (hClean k))) :
    SwarmCliffordModelLiftEq Qv :=
  swarmLiftCliffordModel_satisfies_liftEq Qv
    (fun k => swarmW08_cleanChart_body_clear (Qv.Q.cornerChart k).chart (hClean k))
    (fun k => swarmW08_cleanChart_puncture_clear (Qv.Q.cornerChart k).chart (hClean k))
    hEq

/-- **Canonical Lift Witness for Module 05's `swarmW05CliffordModel`**:
Whenever a `P1APreparedStage3Output_v4 η_fill P` uses Module 05's `swarmW05CleanCornerChart` and
`swarmW05CliffordModel`, all four fields of `SwarmCliffordModelLiftEq Qv` hold unconditionally! -/
theorem swarmW08_liftEq_of_w05CliffordModel [SecondCountableTopology M] {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Qv : P1APreparedStage3Output_v4 η_fill P)
    (hChart : ∀ k, Qv.Q.cornerChart k =
      swarmW05CleanCornerChart Qv.Q.S (stage4PieceRadius_A3 η_fill) Qv.Q.cornerSide k)
    (hModel : ∀ k, HEq (Qv.clifford_model k)
      (swarmW05CliffordModel Qv.Q.S (stage4PieceRadius_A3 η_fill) Qv.Q.cornerSide k)) :
    SwarmCliffordModelLiftEq Qv := by
  have hClean : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P Qv.Q.S.F' →
        z ∈ PlaneA ∪ PlaneB := fun k z hz hObs => by
    rw [hChart k] at hObs
    exact swarmW05CleanCornerChart_clean Qv.Q.S (stage4PieceRadius_A3 η_fill) Qv.Q.cornerSide k z hz hObs
  refine swarmW08_liftEq_of_cleanLift Qv hClean fun k => ?_
  apply eq_of_heq
  refine (hModel k).trans ?_
  exact heq_swarmLiftCliffordModel_of_chart_eq (congrArg SmoothTransverseChart.chart (hChart k).symm)
    _ _ _ _ _ _ _

/-- **Direct Canonical Lift Witness**: when a `P1APreparedStage3Output_v4` is built directly from
`W k := swarmLiftCliffordModel (Qv.Q.cornerChart k).chart ...` (for example `swarmW05CliffordModel`),
all four fields of `SwarmCliffordModelLiftEq Qv` follow immediately from the four structural
identifications with `W k`. -/
theorem swarmW08_liftEq_of_directFields [SecondCountableTopology M] {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Qv : P1APreparedStage3Output_v4 η_fill P)
    (hObsBody : ∀ k, Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hObsPunc : ∀ k, Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hBody : ∀ k, (Qv.Q.transverseSurface k).body.thickening =
      (swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (hObsBody k) (hObsPunc k)).model.toThickened.thickening)
    (hPunc : ∀ k p, (Qv.Q.torusPuncture k).framing p =
      (swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (hObsBody k) (hObsPunc k)).punctureCap.disc.framing p)
    (hBasisA : ∀ k (p : attachingRegion),
      (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      ((swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (hObsBody k) (hObsPunc k)).model.toThickened.basisA swarmModelIdx0).map p)
    (hBasisB : ∀ k (p : attachingRegion),
      (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      ((swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (hObsBody k) (hObsPunc k)).model.toThickened.basisB swarmModelIdx0).map p) :
    SwarmCliffordModelLiftEq Qv where
  body_thickening_eq k := hBody k
  puncture_framing_eq k p := hPunc k p
  basisA_map_eq k p := hBasisA k p
  basisB_map_eq k p := hBasisB k p

/-- **Clause 1 + Clause 5 Clifford-Model Bundle from `SwarmLiftedCliffordModel`**:
Given any `Q : P1APreparedStage3Output_piece η_fill P` whose `b_Sigma`, `transverse_model`, and
`torusPuncture` match a `SwarmLiftedCliffordModel` `W k` (e.g. `swarmW05CliffordModel` or any
`swarmLiftCliffordModel`), discharges ALL 5 Clause-1 puncture fields AND ALL 6 Clause-5
Clifford-model agreement fields at once! -/
theorem swarmW08_clause1_and_clause5_of_liftedModel [SecondCountableTopology M] {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (Q : P1APreparedStage3Output_piece η_fill P)
    (W : ∀ k, SwarmLiftedCliffordModel (Q.cornerChart k).chart
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F'))
    (hb : ∀ k, (W k).b_Sigma = Q.b_Sigma k)
    (hModel : ∀ k, HEq (W k).model (Q.transverse_model k))
    (hPunc : ∀ k, (W k).punctureCap.disc.framing = (Q.torusPuncture k).framing) :
    ∃ (torusPuncture_cap : ∀ k, SmoothCap4D (Q.b_Sigma k)),
      (∀ k, (torusPuncture_cap k).disc.framing = (Q.torusPuncture k).framing) ∧
      (∀ k, Function.Injective (Q.torusPuncture k).framing) ∧
      (∀ k, Disjoint ((Q.torusPuncture k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Q.transverseSurface k).body.thickening) ∧
      (∀ k, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
        ∀ (u v : Euc 2), r₀ < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
          euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v) ∈ (Q.transverse_model k).baseOpenDom ∧
          (torusPuncture_cap k).disc.extMap (euc2ProdToEuc4 (u, v)) =
            (Q.transverse_model k).baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v))) ∧
      (∀ k (p : attachingRegion), (W k).b_Sigma.map p = (Q.b_Sigma k).map p) ∧
      (∀ k, (W k).model.toThickened.thickening = (Q.transverseSurface k).body.thickening) ∧
      (∀ k, (W k).punctureCap.disc.framing = (Q.torusPuncture k).framing) ∧
      (∀ k (p : attachingRegion),
        ((W k).model.toThickened.basisA ((0 : Fin 1).cast (W k).genus_one.symm)).map p =
          (preparedCapBoundary (Q.transverseSurface k)
            (Sum.inl ((0 : Fin 1).cast (Q.genus_one k).symm))).map p) ∧
      (∀ k (p : attachingRegion),
        ((W k).model.toThickened.basisB ((0 : Fin 1).cast (W k).genus_one.symm)).map p =
          (preparedCapBoundary (Q.transverseSurface k)
            (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm))).map p) := by
  classical
  have hall (k : Q.S.κ) := swarmW08_clause1_and_clause5_aux (W k) (hb k) (Q.transverse_model k)
    (hModel k) (Q.transverseSurface k).body (Q.transverse_model_eq k) (Q.genus_one k)
    (Q.torusPuncture k) (hPunc k)
  choose pCap h1 h2 h3 h4 h5 h6 h7 h8 h9 using hall
  exact ⟨pCap, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end CleanChartAndCanonLift

/-! ## Section 2: Unconditional `Q.BadCentral` for Every `P1APreparedStage3Output_piece` -/

section UnconditionalBadCentral

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Unconditional `BadCentral` Theorem**:
For **EVERY** `Q : P1APreparedStage3Output_piece η_fill P` (with ZERO extra hypotheses!), every
Whitney double-point preimage `x ∈ Q.whitneyBad k` satisfies `‖(x : Euc 2)‖ < 1 / 2`!
- Cross-disc hits (`l ≠ k`) with `‖x‖ ≥ 1/2` land on `outerCollar k` by `Q.inner_match`,
  contradicting `Q.foreign_core_clear l k`.
- Self-hits (`l = k, x ≠ y`) with `‖x‖ ≥ 1/2` lie in the open protected band
  `Q.bandStart k < ‖x‖ < 1`; by the inverse function theorem (`whitney_bij_fderiv`) and
  `Q.band_regular_injective`, every core point in an open ball around `y` would hit the core near
  `x`, contradicting `Q.S.whitney_finite_dp k`! -/
theorem P1APreparedStage3Output_piece.swarmW08_badCentral
    (Q : P1APreparedStage3Output_piece η_fill P) : Q.BadCentral := by
  intro k x hx
  rcases hx with ⟨l, y, hne, hEq⟩
  by_contra hge
  push Not at hge
  by_cases hkl : k = l
  · subst l
    have hxy : x ≠ y := fun h => hne (by subst h; rfl)
    have hopen := Q.S.whitney_dp_open k x y hxy hEq
    have hx_lt1 : ‖(x : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen.1
    have hy_lt1 : ‖(y : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen.2
    have hband_lt : Q.bandStart k < ‖(x : Euc 2)‖ := lt_of_lt_of_le (Q.bandStart_lt_half k) hge
    -- Apply the inverse function theorem to `(Q.S.whitney k).extMap` at `(x, 0)`.
    let f : Euc4 → M := (Q.S.whitney k).extMap
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let z0 : Euc4 := handleToEuc4 p0
    have hf_z0 : f z0 = (Q.S.whitney k).core x := (Q.S.whitney k).extMap_eq p0
    let e := chartAt Euc4 (f z0)
    have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (f z0)
    have hz0_src : f z0 ∈ e.source := mem_chart_source Euc4 (f z0)
    let g : Euc4 → Euc4 := e ∘ f
    have hg_cd : ContDiffAt ℝ ∞ g z0 := by
      have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (f z0) :=
        (contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hz0_src)
      exact contMDiffAt_iff_contDiffAt.mp (he_cd.comp z0 ((Q.S.whitney k).contMDiff_extMap z0))
    have hbij : Function.Bijective (fderiv ℝ g z0) := Q.S.whitney_bij_fderiv k p0
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ g z0).toLinearMap hbij).toContinuousLinearEquiv
    have hL_coe : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ g z0 := by
      ext v; rfl
    have hg_strict : HasStrictFDerivAt g (L : Euc4 →L[ℝ] Euc4) z0 := by
      rw [hL_coe]
      exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hg_strict.toOpenPartialHomeomorph g
    have hz0_ph : z0 ∈ ph.source := hg_strict.mem_toOpenPartialHomeomorph_source
    have hxy_pos : 0 < ‖(x : Euc 2) - (y : Euc 2)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hxy (Subtype.ext h))
    -- Small open box around `z0` inside the protected band, inside `handleInterior`, away from `y`.
    let U : Set Euc4 :=
      {z : Euc4 | Q.bandStart k < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1 ∧
        ‖(x : Euc 2) - (y : Euc 2)‖ / 2 < ‖euc4FstCLM z - (y : Euc 2)‖} ∩
      ph.source ∩ (f ⁻¹' e.source)
    have hU_open : IsOpen U := by
      refine (((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))).inter
        ph.open_source).inter (e.open_source.preimage (Q.S.whitney k).contMDiff_extMap.continuous)
    have hz0_U : z0 ∈ U := by
      have hf1 : euc4FstCLM z0 = (x : Euc 2) := by
        change (euc4ToEuc2Prod (handleToEuc4 p0)).1 = (x : Euc 2)
        rw [euc4ToEuc2Prod_handleToEuc4]
      have hf2 : euc4SndCLM z0 = 0 := by
        change (euc4ToEuc2Prod (handleToEuc4 p0)).2 = 0
        rw [euc4ToEuc2Prod_handleToEuc4]
      refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hz0_ph⟩, hz0_src⟩
      · rwa [hf1]
      · rwa [hf1]
      · rw [hf2, norm_zero]; norm_num
      · rw [hf1]; linarith
    -- Image of `U` under `f` contains an open neighborhood `V` of `f z0 = core y` in `M`.
    let V_euc : Set Euc4 := ph.target ∩ (ph.symm ⁻¹' U) ∩ e.target
    have hVeuc_open : IsOpen V_euc :=
      (ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hU_open).inter e.open_target
    have hgz0_Veuc : g z0 ∈ V_euc := by
      have hph_z0 : ph z0 = g z0 := rfl
      refine ⟨⟨hph_z0 ▸ ph.map_source hz0_ph, ?_⟩, e.map_source hz0_src⟩
      change ph.symm (ph z0) ∈ U
      rw [ph.left_inv hz0_ph]
      exact hz0_U
    let V : Set M := e.source ∩ e ⁻¹' V_euc
    have hV_open : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hVeuc_open
    have hfy_V : (Q.S.whitney k).core y ∈ V := by
      have hy_eq : (Q.S.whitney k).core y = f z0 := hEq.symm.trans hf_z0.symm
      rw [hy_eq]
      exact ⟨hz0_src, hgz0_Veuc⟩
    -- Pull `V` back along `(Q.S.whitney k).core` to an open ball around `y` in `ClosedD2`.
    have hcore_nhds : (Q.S.whitney k).core ⁻¹' V ∈ 𝓝 y :=
      (Q.S.whitney k).core.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hfy_V)
    obtain ⟨δ_V, hδV_pos, hδV_sub⟩ := Metric.mem_nhds_iff.mp hcore_nhds
    let δ : ℝ := min δ_V (min (1 - ‖(y : Euc 2)‖) (‖(x : Euc 2) - (y : Euc 2)‖ / 2))
    have hδ_pos : 0 < δ := lt_min hδV_pos (lt_min (by linarith) (half_pos hxy_pos))
    -- Construct an injection from the infinite interval `(0, δ)` into `ClosedD2`, all landing in `V`.
    let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    let yOf : Set.Ioo (0 : ℝ) δ → ClosedD2 := fun t =>
      ⟨(y : Euc 2) + t.1 • e0, by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖t.1 • e0‖ = t.1 := by
          rw [norm_smul, Real.norm_of_nonneg t.2.1.le, he0_norm, mul_one]
        have h2 : t.1 < 1 - ‖(y : Euc 2)‖ :=
          lt_of_lt_of_le t.2.2 ((min_le_right _ _).trans (min_le_left _ _))
        linarith [norm_add_le (y : Euc 2) (t.1 • e0)]⟩
    have hyOf_inj : Function.Injective yOf := fun t₁ t₂ h => by
      have h1 : (y : Euc 2) + t₁.1 • e0 = (y : Euc 2) + t₂.1 • e0 := congrArg Subtype.val h
      have h2 : t₁.1 • e0 = t₂.1 • e0 := add_left_cancel h1
      have h3 := congrArg (fun v : Euc 2 => v 0) h2
      have he00 : e0 0 = 1 := by simp [e0]
      simp only [PiLp.smul_apply, smul_eq_mul, he00, mul_one] at h3
      exact Subtype.ext h3
    -- Every `yOf t` is the second coordinate of a genuine self-double-point `(x', yOf t)`.
    have hmem_dp : ∀ t : Set.Ioo (0 : ℝ) δ,
        yOf t ∈ Prod.snd '' {p : ClosedD2 × ClosedD2 |
          p.1 ≠ p.2 ∧ (Q.S.whitney k).core p.1 = (Q.S.whitney k).core p.2} := by
      intro t
      have hdist_y : dist (yOf t) y < δ_V := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖(y : Euc 2) + t.1 • e0 - (y : Euc 2)‖ < δ_V
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, he0_norm, mul_one]
        exact lt_of_lt_of_le t.2.2 (min_le_left _ _)
      have hcore_V : (Q.S.whitney k).core (yOf t) ∈ V := hδV_sub (Metric.mem_ball.mpr hdist_y)
      let z : Euc4 := ph.symm (e ((Q.S.whitney k).core (yOf t)))
      have hz_U : z ∈ U := hcore_V.2.1.2
      have hfz_eq : f z = (Q.S.whitney k).core (yOf t) := by
        have hph_r : ph z = e ((Q.S.whitney k).core (yOf t)) := ph.right_inv hcore_V.2.1.1
        have hgz : e (f z) = e ((Q.S.whitney k).core (yOf t)) := hph_r
        exact e.injOn hz_U.2 hcore_V.1 hgz
      let x' : ClosedD2 := ⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz_U.1.1.2.1.le⟩
      let v' : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz_U.1.1.2.2.1.le⟩
      have hz_handle : handleToEuc4 (x', v') = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hfram_eq : (Q.S.whitney k).framing (x', v') =
          (Q.S.whitney k).framing (yOf t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← (Q.S.whitney k).extMap_eq (x', v'), hz_handle]
        exact hfz_eq
      -- `v'` must be `0`, else `Q.band_regular_injective` contradicts `v' ≠ 0`.
      have hv0 : (v' : Euc 2) = 0 := by
        by_contra hvne
        have hpeq := Q.band_regular_injective k (x', v')
          (yOf t, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hz_U.1.1.1.le) (Or.inl rfl) (Or.inl hvne) hfram_eq
        exact hvne (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq)
      have hv'_eq : v' = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv0
      have hcore_eq : (Q.S.whitney k).core x' = (Q.S.whitney k).core (yOf t) := by
        change (Q.S.whitney k).framing (x', ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← hv'_eq]
        exact hfram_eq
      have hx'_ne : x' ≠ yOf t := by
        intro hEq'
        have hdist1 : ‖(x : Euc 2) - (y : Euc 2)‖ / 2 < ‖(x' : Euc 2) - (y : Euc 2)‖ :=
          hz_U.1.1.2.2.2
        have hdist2 : ‖(yOf t : Euc 2) - (y : Euc 2)‖ < ‖(x : Euc 2) - (y : Euc 2)‖ / 2 := by
          change ‖(y : Euc 2) + t.1 • e0 - (y : Euc 2)‖ < _
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, he0_norm, mul_one]
          exact lt_of_lt_of_le t.2.2 ((min_le_right _ _).trans (min_le_right _ _))
        rw [hEq'] at hdist1
        linarith
      exact ⟨(x', yOf t), ⟨hx'_ne, hcore_eq⟩, rfl⟩
    -- Contradiction: `Set.range yOf` is infinite, yet lies inside a finite set!
    have hfin : (Set.range yOf).Finite :=
      ((Q.S.whitney_finite_dp k).image Prod.snd).subset (by rintro _ ⟨t, rfl⟩; exact hmem_dp t)
    have hinf_dom : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
    have hinf_sub : (Set.univ : Set (Set.Ioo (0 : ℝ) δ)).Infinite := by
      intro hfinU
      exact hinf_dom (by
        have h := hfinU.image (Subtype.val : Set.Ioo (0 : ℝ) δ → ℝ)
        rwa [Set.image_univ, Subtype.range_coe_subtype] at h)
    exact (hinf_sub.image hyOf_inj.injOn) (by simpa [Set.image_univ] using hfin)
  · -- Cross-disc hit (`k ≠ l`) with `1/2 ≤ ‖x‖`: `core x` lies on `outerCollar k`, contradicting `foreign_core_clear`.
    have hx_le1 : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    let u : ClosedD2 := ⟨(1 / 2 : ℝ) • (x : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith⟩
    have hu_norm : ‖(u : Euc 2)‖ = (1 / 2 : ℝ) * ‖(x : Euc 2)‖ := by
      change ‖(1 / 2 : ℝ) • (x : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    let p : outerCollarAnnulus :=
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), by
        change (1 / 4 : ℝ) ≤ ‖(u : Euc 2)‖
        rw [hu_norm]; linarith⟩
    have hp_le : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(u : Euc 2)‖ ≤ 1 / 2
      rw [hu_norm]; linarith
    have hinner : preparedInnerHandle p hp_le = (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      apply Prod.ext
      · apply Subtype.ext
        change (2 : ℝ) • ((1 / 2 : ℝ) • (x : Euc 2)) = (x : Euc 2)
        rw [smul_smul]; norm_num
      · rfl
    have hcol : (Q.S.whitney l).core y ∈ Set.range (Q.S.outerCollar k).collarMap := by
      refine ⟨p, ?_⟩
      rw [Q.inner_match k p hp_le, hinner]
      exact hEq
    exact Set.disjoint_left.mp (Q.foreign_core_clear l k (Ne.symm hkl)) ⟨y, rfl⟩ hcol

end UnconditionalBadCentral

/-! ## Section 3: Orientation-Preserving Radial Cap Reparametrization (`cap_inter_central`) -/

section CapRadialReparam

/-- Explicit 2×2 determinant formula on `Euc 2 →L[ℝ] Euc 2` in the standard orthonormal basis. -/
lemma swarmW08_det_euc2_formula (L : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det L.toLinearMap =
      L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 *
        L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 -
      L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 *
        L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  have hb (j : Fin 2) : b.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hrep (v : Euc 2) (i : Fin 2) : b.toBasis.repr v i = v i := by
    simp [b]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb, hrep]

/-- Any `SmoothEucDiffeo 2` fixing `{u : Euc 2 | R₀ ≤ ‖u‖}` pointwise is orientation-preserving
(`det(Dψ(u)) > 0`) at EVERY point `u : Euc 2`! -/
theorem SmoothEucDiffeo.swarmW08_det_pos_of_fix_outer (ψ : SmoothEucDiffeo 2) (R₀ : ℝ)
    (hfix : ∀ u : Euc 2, R₀ ≤ ‖u‖ → ψ.toEquiv u = u) (u : Euc 2) :
    0 < LinearMap.det (fderiv ℝ ψ.toEquiv u).toLinearMap := by
  let g : Euc 2 → ℝ := fun z => LinearMap.det (fderiv ℝ ψ.toEquiv z).toLinearMap
  have hfd_cont : Continuous (fderiv ℝ ψ.toEquiv) :=
    ψ.contDiff_toFun.continuous_fderiv (by simp)
  have hg_cont : Continuous g := by
    have hEq : g = fun z =>
        fderiv ℝ ψ.toEquiv z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 *
          fderiv ℝ ψ.toEquiv z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 -
        fderiv ℝ ψ.toEquiv z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 *
          fderiv ℝ ψ.toEquiv z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 :=
      funext fun z => swarmW08_det_euc2_formula (fderiv ℝ ψ.toEquiv z)
    rw [hEq]
    have hcomp (i j : Fin 2) : Continuous (fun z : Euc 2 =>
        fderiv ℝ ψ.toEquiv z (EuclideanSpace.single i (1 : ℝ)) j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) (EuclideanSpace.single i (1 : ℝ))).continuous.comp
          hfd_cont))
    exact ((hcomp 0 0).mul (hcomp 1 1)).sub ((hcomp 1 0).mul (hcomp 0 1))
  have hg_ne : ∀ z : Euc 2, g z ≠ 0 := fun z => by
    have h1 : DifferentiableAt ℝ ψ.toEquiv z := (ψ.contDiff_toFun.differentiable (by simp)) z
    have h2 : DifferentiableAt ℝ ψ.toEquiv.symm (ψ.toEquiv z) :=
      (ψ.contDiff_invFun.differentiable (by simp)) (ψ.toEquiv z)
    have hcomp : (fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv z)).comp (fderiv ℝ ψ.toEquiv z) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp z h2 h1]
      have hId : (ψ.toEquiv.symm ∘ ψ.toEquiv) = id := funext ψ.toEquiv.symm_apply_apply
      rw [hId, fderiv_id]
    intro h0
    have hprod : LinearMap.det ((fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv z)).toLinearMap.comp
        (fderiv ℝ ψ.toEquiv z).toLinearMap) = 1 := by
      have hlm : (fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv z)).toLinearMap.comp
          (fderiv ℝ ψ.toEquiv z).toLinearMap = LinearMap.id :=
        congrArg ContinuousLinearMap.toLinearMap hcomp
      rw [hlm, LinearMap.det_id]
    dsimp only [g] at h0
    rw [LinearMap.det_comp, h0, mul_zero] at hprod
    exact zero_ne_one hprod
  -- Evaluate at an outer point `u₀` where `ψ =ᶠ id`.
  let u0 : Euc 2 := (max R₀ 0 + 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu0_norm : ‖u0‖ = max R₀ 0 + 2 := by
    have hs1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Euc 2)‖ = 1 := by simp
    rw [norm_smul, Real.norm_of_nonneg (by linarith [le_max_right R₀ 0]), hs1, mul_one]
  have hev : (ψ.toEquiv : Euc 2 → Euc 2) =ᶠ[𝓝 u0] id := by
    filter_upwards [Metric.ball_mem_nhds u0 zero_lt_one] with z hz
    have hge : R₀ ≤ ‖z‖ := by
      have hd : ‖z - u0‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have htri : ‖u0‖ ≤ ‖z‖ + ‖z - u0‖ := by
        have := norm_add_le z (u0 - z)
        rw [add_sub_cancel, norm_sub_rev] at this
        exact this
      linarith [le_max_left R₀ 0]
    exact hfix z hge
  have hgu0 : g u0 = 1 := by
    change LinearMap.det (fderiv ℝ ψ.toEquiv u0).toLinearMap = 1
    rw [hev.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hle
  push Not at hle
  have hlt : g u < 0 := lt_of_le_of_ne hle (hg_ne u)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g u) (g u0) := ⟨hlt.le, by linarith⟩
  have hzero := isPreconnected_univ.intermediate_value (Set.mem_univ u) (Set.mem_univ u0)
    hg_cont.continuousOn h0_mem
  obtain ⟨z, _, hz0⟩ := hzero
  exact hg_ne z hz0

/-- Smooth 2D boundary-collar-fixing reparametrization of `ClosedD2`, generalizing
`SwarmInteriorPunctureParam` to an arbitrary outer boundary collar `{fixR ≤ ‖u‖}` (`fixR < 1`). -/
structure SwarmW08CapParam where
  ψ : SmoothEucDiffeo 2
  fixR : ℝ
  fixR_lt : fixR < 1
  fix : ∀ u : Euc 2, fixR ≤ ‖u‖ → ψ.toEquiv u = u

namespace SwarmW08CapParam

/-- The trivial identity reparametrization (used e.g. to keep `capB` untouched for
`capB_matches_model_collar`). -/
def refl : SwarmW08CapParam where
  ψ := SmoothEucDiffeo.refl 2
  fixR := 0
  fixR_lt := zero_lt_one
  fix := fun _ _ => rfl

variable (a : SwarmW08CapParam)

theorem det_pos (u : Euc 2) :
    0 < LinearMap.det (fderiv ℝ a.ψ.toEquiv u).toLinearMap :=
  a.ψ.swarmW08_det_pos_of_fix_outer a.fixR a.fix u

theorem fix_inv (u : Euc 2) (hu : a.fixR ≤ ‖u‖) : a.ψ.toEquiv.symm u = u := by
  apply a.ψ.toEquiv.injective
  rw [Equiv.apply_symm_apply, a.fix u hu]

theorem mapsTo_closed : MapsTo a.ψ.toEquiv ClosedD2 ClosedD2 := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix_inv (a.ψ.toEquiv u) (by linarith [a.fixR_lt])
  rw [a.ψ.toEquiv.symm_apply_apply] at h
  rw [← h] at hh
  linarith

theorem mapsTo_inv_closed : MapsTo a.ψ.toEquiv.symm ClosedD2 ClosedD2 := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix (a.ψ.toEquiv.symm u) (by linarith [a.fixR_lt])
  rw [a.ψ.toEquiv.apply_symm_apply] at h
  rw [← h] at hh
  linarith

theorem mapsTo_open : MapsTo a.ψ.toEquiv OpenD2 OpenD2 := by
  intro u hu
  rw [mem_ball_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix_inv (a.ψ.toEquiv u) (by linarith [a.fixR_lt])
  rw [a.ψ.toEquiv.symm_apply_apply] at h
  rw [← h] at hh
  linarith

theorem mapsTo_inv_open : MapsTo a.ψ.toEquiv.symm OpenD2 OpenD2 := by
  intro u hu
  rw [mem_ball_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix (a.ψ.toEquiv.symm u) (by linarith [a.fixR_lt])
  rw [a.ψ.toEquiv.apply_symm_apply] at h
  rw [← h] at hh
  linarith

def discEquiv : ClosedD2 ≃ ClosedD2 where
  toFun u := ⟨a.ψ.toEquiv u.1, a.mapsTo_closed u.2⟩
  invFun u := ⟨a.ψ.toEquiv.symm u.1, a.mapsTo_inv_closed u.2⟩
  left_inv u := Subtype.ext (a.ψ.toEquiv.symm_apply_apply u.1)
  right_inv u := Subtype.ext (a.ψ.toEquiv.apply_symm_apply u.1)

theorem continuous_discEquiv : Continuous a.discEquiv :=
  (a.ψ.contDiff_toFun.continuous.comp continuous_subtype_val).subtype_mk _

def handleEquiv : StandardHandle ≃ StandardHandle :=
  Equiv.prodCongr a.discEquiv (Equiv.refl _)

theorem continuous_handleEquiv : Continuous a.handleEquiv :=
  (a.continuous_discEquiv.comp continuous_fst).prodMk continuous_snd

theorem handleEquiv_fix_boundary (p : attachingRegion) : a.handleEquiv p.1 = p.1 := by
  refine Prod.ext (Subtype.ext (a.fix p.1.1.1 ?_)) rfl
  rw [mem_sphere_zero_iff_norm.mp p.2]
  exact a.fixR_lt.le

def baseLift : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (a.ψ.toEquiv (euc4FstCLM z), euc4SndCLM z)
      invFun := fun z => euc2ProdToEuc4 (a.ψ.toEquiv.symm (euc4FstCLM z), euc4SndCLM z)
      left_inv z := by
        change euc2ProdToEuc4
          (a.ψ.toEquiv.symm (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, a.ψ.toEquiv.symm_apply_apply]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv z := by
        change euc2ProdToEuc4
          (a.ψ.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, a.ψ.toEquiv.apply_symm_apply]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((a.ψ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((a.ψ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

theorem baseLift_apply (u v : Euc 2) :
    a.baseLift.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (a.ψ.toEquiv u, v) := by
  change euc2ProdToEuc4 (a.ψ.toEquiv (euc4ToEuc2Prod _).1, (euc4ToEuc2Prod _).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

theorem baseLift_handle (p : StandardHandle) :
    a.baseLift.toEquiv (handleToEuc4 p) = handleToEuc4 (a.handleEquiv p) :=
  a.baseLift_apply p.1.1 p.2.1

end SwarmW08CapParam

/-- **Radial Centralizing Cap Reparametrization Constructor**:
For ANY radius `R < 1`, constructs an explicit `SwarmW08CapParam` `a` (via `exists_2d_disc_moving_diffeo`)
and a constant `s > 0` such that:
1. `∀ u, ‖a.ψ.toEquiv u‖ ≤ R → ‖u‖ ≤ 1 / 3` (hence `‖u‖ < 1 / 2`!),
2. On `closedBall 0 (1 / 3)`, `a.ψ.toEquiv` is **EXACT LINEAR SCALING** `u ↦ s • u`, so it preserves
   straight segments `closedD2Seg` pointwise! -/
theorem swarmW08_exists_radialShrinkParam {R : ℝ} (hR : R < 1) :
    ∃ (a : SwarmW08CapParam) (s : ℝ),
      0 < s ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 / 3 → a.ψ.toEquiv u = s • u) ∧
      (∀ u : Euc 2, ‖a.ψ.toEquiv u‖ ≤ R → ‖u‖ ≤ 1 / 3) := by
  let R' : ℝ := (max R (1 / 2) + 1) / 2
  have hR'_gt_R : R < R' := by
    dsimp only [R']
    have : R ≤ max R (1 / 2) := le_max_left _ _
    linarith
  have hR'_gt_half : (1 / 2 : ℝ) < R' := by
    dsimp only [R']
    have : (1 / 2 : ℝ) ≤ max R (1 / 2) := le_max_right _ _
    linarith
  have hR'_lt1 : R' < 1 := by
    dsimp only [R']
    have : max R (1 / 2) < 1 := max_lt hR (by norm_num)
    linarith
  let η : ℝ := (1 - R') / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  let u0 : Fin 1 → Euc 2 := fun _ => 0
  let δ0 : Fin 1 → ℝ := fun _ => R'
  let ρ0 : Fin 1 → ℝ := fun _ => 1 / 3
  obtain ⟨ψ, hfix, hmove⟩ := exists_2d_disc_moving_diffeo hη0 hη1 u0 u0 δ0 ρ0
    (fun _ => by linarith) (fun _ => by norm_num)
    (fun _ => by simp only [u0, δ0, η, norm_zero, zero_add]; linarith)
    (fun _ => by simp only [u0, ρ0, η, norm_zero, zero_add]; linarith)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  let a : SwarmW08CapParam :=
    { ψ := ψ
      fixR := 1 - η / 4
      fixR_lt := by linarith
      fix := hfix }
  refine ⟨a, 3 * R', by linarith, ?_, ?_⟩
  · intro u hu
    let w : Euc 2 := (3 : ℝ) • u
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hm := hmove 0 w hw
    simp only [u0, δ0, ρ0, zero_add] at hm
    have h3u : (1 / 3 : ℝ) • w = u := by
      dsimp only [w]; rw [smul_smul]; norm_num
    rw [h3u] at hm
    change ψ.toEquiv u = (3 * R') • u
    rw [hm]
    dsimp only [w]
    rw [smul_smul]
    congr 1; ring
  · intro u hu
    have hR'_pos : 0 < R' := by linarith
    let w : Euc 2 := R'⁻¹ • ψ.toEquiv u
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR'_pos.le),
        inv_mul_le_iff₀ hR'_pos, mul_one]
      exact hu.trans hR'_gt_R.le
    have hm := hmove 0 w hw
    simp only [u0, δ0, ρ0, zero_add] at hm
    have hRw : R' • w = ψ.toEquiv u := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hR'_pos.ne', one_smul]
    rw [hRw] at hm
    have hu_eq : (1 / 3 : ℝ) • w = u := ψ.toEquiv.injective hm
    rw [← hu_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    linarith

section CapAction

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Reparametrize a `SmoothCap4D b` by `a : SwarmW08CapParam`, keeping the EXACT boundary `b`,
framing/core image, smoothness, derivative bijectivity, and `open_disj_bdy`. -/
def SmoothCap4D.swarmW08Reparam (C : SmoothCap4D b) (a : SwarmW08CapParam) : SmoothCap4D b where
  disc :=
    { framing := C.disc.framing.comp ⟨a.handleEquiv, a.continuous_handleEquiv⟩
      agrees_boundary := fun p => by
        change C.disc.framing (a.handleEquiv p.1) = b.map p
        rw [a.handleEquiv_fix_boundary p]
        exact C.disc.agrees_boundary p
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hUinj⟩ := C.disc.locally_injective (a.handleEquiv p)
        exact ⟨a.handleEquiv ⁻¹' U, a.continuous_handleEquiv.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy hEq => a.handleEquiv.injective (hUinj hx hy hEq)⟩
      extMap := C.disc.extMap ∘ a.baseLift.toEquiv
      contMDiff_extMap := C.disc.contMDiff_extMap.comp a.baseLift.contDiff_toFun.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (a.baseLift.toEquiv (handleToEuc4 p)) = C.disc.framing (a.handleEquiv p)
        rw [a.baseLift_handle]
        exact C.disc.extMap_eq _ }
  bij_fderiv := fun p => by
    let z := handleToEuc4 p
    let w := handleToEuc4 (a.handleEquiv p)
    have hw : a.baseLift.toEquiv z = w := a.baseLift_handle p
    have hd : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap w) ∘ C.disc.extMap) w := by
      have h := (contMDiffAt_iff.mp (C.disc.contMDiff_extMap w)).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (h.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (C.disc.extMap (a.baseLift.toEquiv z)) ∘ C.disc.extMap) ∘
        a.baseLift.toEquiv) z)
    rw [hw, fderiv_comp z (by rwa [hw]) (a.baseLift.contDiff_toFun.differentiable (by simp) z), hw]
    exact (C.bij_fderiv (a.handleEquiv p)).comp (a.baseLift.bijective_fderiv z)
  open_disj_bdy := C.open_disj_bdy.mono_left (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨a.handleEquiv p, a.mapsTo_open hp, rfl⟩)

lemma SmoothCap4D.swarmW08Reparam_refl_framing (C : SmoothCap4D b) :
    (C.swarmW08Reparam SwarmW08CapParam.refl).disc.framing = C.disc.framing := by
  ext p; rfl

lemma SmoothCap4D.swarmW08Reparam_range_framing (C : SmoothCap4D b) (a : SwarmW08CapParam) :
    Set.range (C.swarmW08Reparam a).disc.framing = Set.range C.disc.framing := by
  ext x; constructor
  · rintro ⟨p, rfl⟩; exact ⟨a.handleEquiv p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨a.handleEquiv.symm p, by
      change C.disc.framing (a.handleEquiv (a.handleEquiv.symm p)) = _
      rw [Equiv.apply_symm_apply]⟩

lemma SmoothCap4D.swarmW08Reparam_core_eq (C : SmoothCap4D b) (a : SwarmW08CapParam) (x : ClosedD2) :
    (C.swarmW08Reparam a).disc.core x = C.disc.core (a.discEquiv x) := rfl

lemma SmoothCap4D.swarmW08Reparam_range_core (C : SmoothCap4D b) (a : SwarmW08CapParam) :
    Set.range (C.swarmW08Reparam a).disc.core = Set.range C.disc.core := by
  ext x; constructor
  · rintro ⟨u, rfl⟩; exact ⟨a.discEquiv u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨a.discEquiv.symm u, by rw [C.swarmW08Reparam_core_eq, Equiv.apply_symm_apply]⟩

lemma SmoothCap4D.swarmW08Reparam_core_open (C : SmoothCap4D b) (a : SwarmW08CapParam) :
    (C.swarmW08Reparam a).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} =
      C.disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a.discEquiv u, mem_ball_zero_iff.mp (a.mapsTo_open (mem_ball_zero_iff.mpr hu)), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a.discEquiv.symm u,
      mem_ball_zero_iff.mp (a.mapsTo_inv_open (mem_ball_zero_iff.mpr hu)),
      by rw [C.swarmW08Reparam_core_eq, Equiv.apply_symm_apply]⟩

lemma SmoothCap4D.swarmW08Reparam_discCoreMap4D (C : SmoothCap4D b) (a : SwarmW08CapParam) :
    discCoreMap4D (C.swarmW08Reparam a).disc = discCoreMap4D C.disc ∘ a.ψ.toEquiv := by
  funext u
  change C.disc.extMap (a.baseLift.toEquiv (euc2ProdToEuc4 (u, 0))) =
    C.disc.extMap (euc2ProdToEuc4 (a.ψ.toEquiv u, 0))
  rw [a.baseLift_apply]

private lemma manifoldTransverseSign4D_comp_pos_det
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M}
    (hα : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α)
    (hβ : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β)
    (a₁ a₂ : SwarmW08CapParam) (x y : Euc 2)
    (hEq : α (a₁.ψ.toEquiv x) = β (a₂.ψ.toEquiv y)) :
    manifoldTransverseSign4D orient (α ∘ a₁.ψ.toEquiv) (β ∘ a₂.ψ.toEquiv) x y =
      manifoldTransverseSign4D orient α β (a₁.ψ.toEquiv x) (a₂.ψ.toEquiv y) := by
  have hDiffA (u : Euc 2) (m : M) (hm : α u = m) :
      DifferentiableAt ℝ (chartAt Euc4 m ∘ α) u := by
    have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (α u) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas m)).contMDiffAt
        ((chartAt Euc4 m).open_source.mem_nhds (hm ▸ mem_chart_source Euc4 m))
    exact (contMDiffAt_iff_contDiffAt.mp (he_cd.comp u (hα u))).differentiableAt (by simp)
  have hDiffB (u : Euc 2) (m : M) (hm : β u = m) :
      DifferentiableAt ℝ (chartAt Euc4 m ∘ β) u := by
    have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (β u) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas m)).contMDiffAt
        ((chartAt Euc4 m).open_source.mem_nhds (hm ▸ mem_chart_source Euc4 m))
    exact (contMDiffAt_iff_contDiffAt.mp (he_cd.comp u (hβ u))).differentiableAt (by simp)
  have hstep1 :
      manifoldTransverseSign4D orient (α ∘ a₁.ψ.toEquiv) (β ∘ a₂.ψ.toEquiv) x y =
      manifoldTransverseSign4D orient (α ∘ a₁.ψ.toEquiv) β x (a₂.ψ.toEquiv y) := by
    let e := chartAt Euc4 (α (a₁.ψ.toEquiv x))
    change orient.chartSign e (α (a₁.ψ.toEquiv x)) *
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ (α ∘ a₁.ψ.toEquiv)) ((e ∘ β) ∘ a₂.ψ.toEquiv) x y =
      orient.chartSign e (α (a₁.ψ.toEquiv x)) *
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ (α ∘ a₁.ψ.toEquiv)) (e ∘ β) x (a₂.ψ.toEquiv y)
    exact congrArg (orient.chartSign e (α (a₁.ψ.toEquiv x)) * ·)
      (transverseSign_comp_right_pos_det
        (hDiffB (a₂.ψ.toEquiv y) (α (a₁.ψ.toEquiv x)) hEq.symm)
        (a₂.ψ.contDiff_toFun.differentiable (by simp) y) (a₂.det_pos y))
  have hstep2 :
      manifoldTransverseSign4D orient (α ∘ a₁.ψ.toEquiv) β x (a₂.ψ.toEquiv y) =
      manifoldTransverseSign4D orient α β (a₁.ψ.toEquiv x) (a₂.ψ.toEquiv y) := by
    rw [← manifoldTransverseSign4D_swap orient (show (α ∘ a₁.ψ.toEquiv) x = β (a₂.ψ.toEquiv y) from hEq),
      ← manifoldTransverseSign4D_swap orient hEq]
    let e := chartAt Euc4 (β (a₂.ψ.toEquiv y))
    change orient.chartSign e (β (a₂.ψ.toEquiv y)) *
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ β) ((e ∘ α) ∘ a₁.ψ.toEquiv) (a₂.ψ.toEquiv y) x =
      orient.chartSign e (β (a₂.ψ.toEquiv y)) *
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ β) (e ∘ α) (a₂.ψ.toEquiv y) (a₁.ψ.toEquiv x)
    exact congrArg (orient.chartSign e (β (a₂.ψ.toEquiv y)) * ·)
      (transverseSign_comp_right_pos_det
        (hDiffA (a₁.ψ.toEquiv x) (β (a₂.ψ.toEquiv y)) hEq)
        (a₁.ψ.contDiff_toFun.differentiable (by simp) x) (a₁.det_pos x))
  exact hstep1.trans hstep2

/-- Reparametrization by `SwarmW08CapParam` preserves `manifoldTransverseSign4D orient` EXACTLY! -/
theorem SmoothCap4D.swarmW08Reparam_manifoldTransverseSign4D
    (orient : SmoothOrientation4D M) {b₁ b₂ : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (a₁ a₂ : SwarmW08CapParam) (x y : Euc 2)
    (hEq : discCoreMap4D (C₁.swarmW08Reparam a₁).disc x =
      discCoreMap4D (C₂.swarmW08Reparam a₂).disc y) :
    manifoldTransverseSign4D orient
        (discCoreMap4D (C₁.swarmW08Reparam a₁).disc)
        (discCoreMap4D (C₂.swarmW08Reparam a₂).disc) x y =
      manifoldTransverseSign4D orient
        (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) (a₁.ψ.toEquiv x) (a₂.ψ.toEquiv y) := by
  rw [C₁.swarmW08Reparam_discCoreMap4D a₁, C₂.swarmW08Reparam_discCoreMap4D a₂] at hEq ⊢
  exact manifoldTransverseSign4D_comp_pos_det orient
    (swarmW03_contMDiff_discCoreMap4D C₁.disc)
    (swarmW03_contMDiff_discCoreMap4D C₂.disc) a₁ a₂ x y hEq

/-- Reparametrization by `SwarmW08CapParam` preserves `IsManifoldTransverseAt 4`! -/
theorem SmoothCap4D.swarmW08Reparam_transverse
    {b₁ b₂ : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (a₁ a₂ : SwarmW08CapParam) (x y : Euc 2)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc)
      (a₁.ψ.toEquiv x) (a₂.ψ.toEquiv y)) :
    IsManifoldTransverseAt 4
      (discCoreMap4D (C₁.swarmW08Reparam a₁).disc)
      (discCoreMap4D (C₂.swarmW08Reparam a₂).disc) x y := by
  intro hEq
  rw [C₁.swarmW08Reparam_discCoreMap4D a₁, C₂.swarmW08Reparam_discCoreMap4D a₂] at hEq ⊢
  have hEq' : discCoreMap4D C₁.disc (a₁.ψ.toEquiv x) = discCoreMap4D C₂.disc (a₂.ψ.toEquiv y) := hEq
  have hspan : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D C₁.disc (a₁.ψ.toEquiv x)) ∘
        discCoreMap4D C₁.disc) (a₁.ψ.toEquiv x)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D C₁.disc (a₁.ψ.toEquiv x)) ∘
        discCoreMap4D C₂.disc) (a₂.ψ.toEquiv y)).toLinearMap = ⊤ := htr hEq'
  have hsm₁ := swarmW03_contMDiff_discCoreMap4D C₁.disc (a₁.ψ.toEquiv x)
  have hsm₂ := swarmW03_contMDiff_discCoreMap4D C₂.disc (a₂.ψ.toEquiv y)
  let m := discCoreMap4D C₁.disc (a₁.ψ.toEquiv x)
  have he_cd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (discCoreMap4D C₁.disc (a₁.ψ.toEquiv x)) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas m)).contMDiffAt
      ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source Euc4 m))
  have he_cd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (discCoreMap4D C₂.disc (a₂.ψ.toEquiv y)) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas m)).contMDiffAt
      ((chartAt Euc4 m).open_source.mem_nhds (hEq' ▸ mem_chart_source Euc4 m))
  have hd₁ : DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D C₁.disc) (a₁.ψ.toEquiv x) :=
    (contMDiffAt_iff_contDiffAt.mp (he_cd1.comp _ hsm₁)).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D C₂.disc) (a₂.ψ.toEquiv y) :=
    (contMDiffAt_iff_contDiffAt.mp (he_cd2.comp _ hsm₂)).differentiableAt (by simp)
  have hfd₁ : fderiv ℝ (chartAt Euc4 m ∘ (discCoreMap4D C₁.disc ∘ a₁.ψ.toEquiv)) x =
      (fderiv ℝ (chartAt Euc4 m ∘ discCoreMap4D C₁.disc) (a₁.ψ.toEquiv x)).comp
        (fderiv ℝ a₁.ψ.toEquiv x) :=
    fderiv_comp x hd₁ (a₁.ψ.contDiff_toFun.differentiable (by simp) x)
  have hfd₂ : fderiv ℝ (chartAt Euc4 m ∘ (discCoreMap4D C₂.disc ∘ a₂.ψ.toEquiv)) y =
      (fderiv ℝ (chartAt Euc4 m ∘ discCoreMap4D C₂.disc) (a₂.ψ.toEquiv y)).comp
        (fderiv ℝ a₂.ψ.toEquiv y) :=
    fderiv_comp y hd₂ (a₂.ψ.contDiff_toFun.differentiable (by simp) y)
  have hrg₁ : LinearMap.range (fderiv ℝ (chartAt Euc4 m ∘ (discCoreMap4D C₁.disc ∘ a₁.ψ.toEquiv)) x).toLinearMap =
      LinearMap.range (fderiv ℝ (chartAt Euc4 m ∘ discCoreMap4D C₁.disc) (a₁.ψ.toEquiv x)).toLinearMap := by
    rw [hfd₁]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (a₁.ψ.bijective_fderiv x).2)
  have hrg₂ : LinearMap.range (fderiv ℝ (chartAt Euc4 m ∘ (discCoreMap4D C₂.disc ∘ a₂.ψ.toEquiv)) y).toLinearMap =
      LinearMap.range (fderiv ℝ (chartAt Euc4 m ∘ discCoreMap4D C₂.disc) (a₂.ψ.toEquiv y)).toLinearMap := by
    rw [hfd₂]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (a₂.ψ.bijective_fderiv y).2)
  change LinearMap.range (fderiv ℝ (chartAt Euc4 m ∘ (discCoreMap4D C₁.disc ∘ a₁.ψ.toEquiv)) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 m ∘ (discCoreMap4D C₂.disc ∘ a₂.ψ.toEquiv)) y).toLinearMap = ⊤
  rw [hrg₁, hrg₂]
  exact hspan

/-- **Exact Pointwise `whitneySegLoop` Preservation** under linear-inner-ball radial reparametrization!
Whenever `a₁` acts linearly (`u ↦ s₁ • u`) on the segment `x₁ → x₂` and `a₂` acts linearly
(`u ↦ s₂ • u`) on the segment `y₁ → y₂` (including `SwarmW08CapParam.refl` with `s = 1`!),
the reparametrized `whitneySegLoop` is **POINTWISE IDENTICAL** to the original `whitneySegLoop`! -/
theorem SmoothCap4D.swarmW08Reparam_whitneySegLoop_eq
    {b₁ b₂ : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (a₁ a₂ : SwarmW08CapParam) {s₁ s₂ r₁ r₂ : ℝ}
    (hlin₁ : ∀ u : Euc 2, ‖u‖ ≤ r₁ → a₁.ψ.toEquiv u = s₁ • u)
    (hlin₂ : ∀ u : Euc 2, ‖u‖ ≤ r₂ → a₂.ψ.toEquiv u = s₂ • u)
    (x₁ x₂ y₁ y₂ : ClosedD2)
    (hx₁ : ‖(x₁ : Euc 2)‖ ≤ r₁) (hx₂ : ‖(x₂ : Euc 2)‖ ≤ r₁)
    (hy₁ : ‖(y₁ : Euc 2)‖ ≤ r₂) (hy₂ : ‖(y₂ : Euc 2)‖ ≤ r₂)
    (h₁ : (C₁.swarmW08Reparam a₁).disc.core x₁ = (C₂.swarmW08Reparam a₂).disc.core y₁)
    (h₂ : (C₁.swarmW08Reparam a₁).disc.core x₂ = (C₂.swarmW08Reparam a₂).disc.core y₂) :
    whitneySegLoop (C₁.swarmW08Reparam a₁).disc.core (C₂.swarmW08Reparam a₂).disc.core
        x₁ x₂ y₁ y₂ h₁ h₂ =
      whitneySegLoop C₁.disc.core C₂.disc.core
        (a₁.discEquiv x₁) (a₁.discEquiv x₂) (a₂.discEquiv y₁) (a₂.discEquiv y₂) h₁ h₂ := by
  ext z
  unfold whitneySegLoop
  simp only [ContinuousMap.coe_mk]
  have hseg_lin : ∀ (a : SwarmW08CapParam) (s R : ℝ)
      (_hlin : ∀ u : Euc 2, ‖u‖ ≤ R → a.ψ.toEquiv u = s • u)
      (u₁ u₂ : ClosedD2) (_hu₁ : ‖(u₁ : Euc 2)‖ ≤ R) (_hu₂ : ‖(u₂ : Euc 2)‖ ≤ R)
      (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      a.discEquiv (closedD2Seg u₁ u₂ t ht0 ht1) =
        closedD2Seg (a.discEquiv u₁) (a.discEquiv u₂) t ht0 ht1 := by
    intro a s R hlin u₁ u₂ hu₁ hu₂ t ht0 ht1
    apply Subtype.ext
    have hnorm : ‖((1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2))‖ ≤ R := by
      calc ‖(1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2)‖
          ≤ ‖(1 - t) • (u₁ : Euc 2)‖ + ‖t • (u₂ : Euc 2)‖ := norm_add_le _ _
        _ = (1 - t) * ‖(u₁ : Euc 2)‖ + t * ‖(u₂ : Euc 2)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * R + t * R := by nlinarith
        _ = R := by ring
    change a.ψ.toEquiv ((1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2)) =
      (1 - t) • a.ψ.toEquiv u₁.1 + t • a.ψ.toEquiv u₂.1
    rw [hlin _ hnorm, hlin u₁.1 hu₁, hlin u₂.1 hu₂, smul_add, smul_comm, smul_comm s t]
  split_ifs
  · rw [C₁.swarmW08Reparam_core_eq a₁, hseg_lin a₁ s₁ r₁ hlin₁ x₁ x₂ hx₁ hx₂]
  · rw [C₂.swarmW08Reparam_core_eq a₂, hseg_lin a₂ s₂ r₂ hlin₂ y₁ y₂ hy₁ hy₂]

end CapAction

/-! ### Finiteness of Cap Intersections & Centralizing Reparametrization of a Cap Family -/

section CapFamilyCentral

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- All cap-cap and cap-self intersection preimages on a single cap `(k, j)`. -/
def swarmW08CapBad (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) : Set ClosedD2 :=
  {x : ClosedD2 | ∃ (l : Q.S.κ) (j' : PreparedCapIndex (Q.transverseSurface l)) (y : ClosedD2),
    (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ ∧
    (capSmooth k j).disc.core x = (capSmooth l j').disc.core y}

/-- From `cap_transverse` and `Q.transverse_lf`, EVERY cap `(k, j)` has only FINITELY MANY
cap-cap and cap-self intersection preimages! -/
theorem swarmW08_cap_bad_finite (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) :
    (swarmW08CapBad Q capSmooth k j).Finite := by
  classical
  have hsub_carr : ∀ (l : Q.S.κ) (j' : PreparedCapIndex (Q.transverseSurface l)),
      Set.range (capSmooth l j').disc.core ⊆ (Q.transverseSurface l).carrier := fun l j' => by
    refine (capSmooth l j').disc.range_core_subset.trans ?_
    rw [capSmooth_eq l j']
    rcases j' with i | i
    · exact (subset_iUnion (fun a => Set.range ((Q.transverseSurface l).capA a).framing) i).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun a => Set.range ((Q.transverseSurface l).capB a).framing) i).trans
        subset_union_right
  let J : Set Q.S.κ := {l | ((Q.transverseSurface l).carrier ∩ (Q.transverseSurface k).carrier).Nonempty}
  have hJ : J.Finite :=
    Q.transverse_lf.finite_nonempty_inter_compact (Q.transverseSurface k).isCompact_carrier
  have hfin_pair : ∀ (l : Q.S.κ) (j' : PreparedCapIndex (Q.transverseSurface l)),
      {p : ClosedD2 × ClosedD2 |
        (⟨k, (j, p.1)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠
          ⟨l, (j', p.2)⟩ ∧
        (capSmooth k j).disc.core p.1 = (capSmooth l j').disc.core p.2}.Finite := by
    intro l j'
    by_cases hkj : (⟨k, j⟩ : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m)) = ⟨l, j'⟩
    · have hkl : k = l := congrArg Sigma.fst hkj
      subst hkl
      have hjj : j = j' := eq_of_heq (Sigma.mk.inj_iff.mp hkj).2
      subst hjj
      -- Self-intersections of a single smooth immersion with self-transverse double points are finite!
      have hself_fin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧
          discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2}.Finite := by
        have hloc : ∀ x ∈ ClosedD2, ∃ U ∈ 𝓝 x, Set.InjOn (discCoreMap4D (capSmooth k j).disc) U := by
          intro x hx
          let p0 : StandardHandle := (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          let f := (capSmooth k j).disc.extMap
          let z0 := handleToEuc4 p0
          let e := chartAt Euc4 (f z0)
          have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (f z0) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 (f z0)))
          have hg_cd : ContDiffAt ℝ ∞ (e ∘ f) z0 :=
            contMDiffAt_iff_contDiffAt.mp (he_cd.comp z0 ((capSmooth k j).disc.contMDiff_extMap z0))
          have hbij := (capSmooth k j).bij_fderiv p0
          let L : Euc4 ≃L[ℝ] Euc4 :=
            (LinearEquiv.ofBijective (fderiv ℝ (e ∘ f) z0).toLinearMap hbij).toContinuousLinearEquiv
          have hg_strict : HasStrictFDerivAt (e ∘ f) (L : Euc4 →L[ℝ] Euc4) z0 := by
            have hEqL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ f) z0 := by ext v; rfl
            rw [hEqL]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
          let ph := hg_strict.toOpenPartialHomeomorph (e ∘ f)
          have hz0_ph : z0 ∈ ph.source := hg_strict.mem_toOpenPartialHomeomorph_source
          have hcont0 : Continuous (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
            contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)
          refine ⟨(fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' ph.source,
            hcont0.continuousAt.preimage_mem_nhds (ph.open_source.mem_nhds hz0_ph), ?_⟩
          intro u₁ hu₁ u₂ hu₂ hEq
          have hEq' : ph (euc2ProdToEuc4 (u₁, 0)) = ph (euc2ProdToEuc4 (u₂, 0)) := congrArg e hEq
          have h4 := ph.injOn hu₁ hu₂ hEq'
          have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        -- Every off-diagonal coincidence is isolated by transversality + compactness of `ClosedD2 × ClosedD2`!
        let S_off : Set (Euc 2 × Euc 2) :=
          {p | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧
            discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2}
        have hS_cpt : IsCompact S_off := by
          have hcl : IsClosed S_off := by
            rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
            intro p hp
            by_cases hmem : p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2
            · by_cases hEq : discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2
              · have hp12 : p.1 = p.2 := by
                  by_contra hne; exact hp ⟨hmem.1, hmem.2, hne, hEq⟩
                obtain ⟨U, hU, hUinj⟩ := hloc p.1 hmem.1
                have hU' : U ∈ 𝓝 p.2 := hp12 ▸ hU
                refine Filter.mem_of_superset (prod_mem_nhds hU hU') fun q hq hqS => ?_
                exact hqS.2.2.1 (hUinj hq.1 hq.2 hqS.2.2.2)
              · have hop : IsOpen {q : Euc 2 × Euc 2 |
                    discCoreMap4D (capSmooth k j).disc q.1 ≠ discCoreMap4D (capSmooth k j).disc q.2} :=
                  (isClosed_eq ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_fst)
                    ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_snd)).isOpen_compl
                exact Filter.mem_of_superset (hop.mem_nhds hEq) fun q hq hqS => hq hqS.2.2.2
            · have hop : IsOpen ((ClosedD2 ×ˢ ClosedD2)ᶜ : Set (Euc 2 × Euc 2)) :=
                ((isClosed_closedBall (x := (0 : Euc 2)) (ε := 1)).prod
                  (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isOpen_compl
              exact Filter.mem_of_superset (hop.mem_nhds hmem) fun q hq hqS => hq ⟨hqS.1, hqS.2.1⟩
          exact ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset
            hcl (fun p hp => ⟨hp.1, hp.2.1⟩)
        -- Cover `S_off` by finite open neighborhoods each containing at most one point of `S_off`!
        have hiso : ∀ p ∈ S_off, ∃ V : Set (Euc 2 × Euc 2), IsOpen V ∧ p ∈ V ∧ (V ∩ S_off).Finite := by
          intro p hp
          let e := chartAt Euc4 (discCoreMap4D (capSmooth k j).disc p.1)
          have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (discCoreMap4D (capSmooth k j).disc p.1)
          have hsrc : discCoreMap4D (capSmooth k j).disc p.1 ∈ e.source := mem_chart_source Euc4 _
          have hsm := swarmW03_contMDiff_discCoreMap4D (capSmooth k j).disc
          let U1 : Set (Euc 2) := (discCoreMap4D (capSmooth k j).disc) ⁻¹' e.source
          have hU1_open : IsOpen U1 := e.open_source.preimage hsm.continuous
          have hp1_U1 : p.1 ∈ U1 := hsrc
          have hp2_U1 : p.2 ∈ U1 := by
            change discCoreMap4D (capSmooth k j).disc p.2 ∈ e.source
            rw [← hp.2.2.2]
            exact hsrc
          have hcd : ContDiffOn ℝ 1 (e ∘ discCoreMap4D (capSmooth k j).disc) U1 :=
            (contMDiffOn_iff_contDiffOn.mp
              ((contMDiffOn_of_mem_maximalAtlas he_max).comp hsm.contMDiffOn (fun _ hx => hx))).of_le
              (by simp)
          have htr_p : IsTransverseAt (e ∘ discCoreMap4D (capSmooth k j).disc)
              (e ∘ discCoreMap4D (capSmooth k j).disc) p.1 p.2 := by
            have hmt := hTrans k k j j ⟨p.1, hp.1⟩ ⟨p.2, hp.2.1⟩ (fun h => by
              have := congrArg (fun z : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2 => z.2.2) h
              exact hp.2.2.1 (congrArg Subtype.val this))
            exact (isManifoldTransverseAt_iff_chart (hsm p.1) (hsm p.2) he_max hsrc (hp.2.2.2 ▸ hsrc)).mp hmt
          -- By IFT on `diffMap (e ∘ α) (e ∘ α)` at `(p.1, p.2)`, `p` is isolated in `S_off`!
          let F : Euc4 → Euc4 := diffMap (show 2 + 2 = 4 by norm_num)
            (e ∘ discCoreMap4D (capSmooth k j).disc) (e ∘ discCoreMap4D (capSmooth k j).disc)
          let zP : Euc4 := prodEucEquiv (show 2 + 2 = 4 by norm_num) (p.1, p.2)
          have hd1 : DifferentiableAt ℝ (e ∘ discCoreMap4D (capSmooth k j).disc) (projLeft (show 2 + 2 = 4 by norm_num) zP) := by
            simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hp1_U1)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (e ∘ discCoreMap4D (capSmooth k j).disc) (projRight (show 2 + 2 = 4 by norm_num) zP) := by
            simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hp2_U1)).differentiableAt one_ne_zero
          have hF_cd : ContDiffAt ℝ 1 F zP := by
            have h1 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D (capSmooth k j).disc) (projLeft (show 2 + 2 = 4 by norm_num) z)) zP :=
              (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp1_U1))).comp zP
                (projLeft (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
            have h2 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D (capSmooth k j).disc) (projRight (show 2 + 2 = 4 by norm_num) z)) zP :=
              (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp2_U1))).comp zP
                (projRight (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
            exact h1.sub h2
          have hdet_ne : LinearMap.det (fderiv ℝ F zP).toLinearMap ≠ 0 := by
            rw [fderiv_diffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) hd1 hd2]
            simpa [zP] using htr_p (congrArg e hp.2.2.2)
          have hF_bij : Function.Bijective (fderiv ℝ F zP) := by
            have hsurj : Function.Surjective (fderiv ℝ F zP).toLinearMap :=
              LinearMap.range_eq_top.mp ((det_ne_zero_iff_range_eq_top (fderiv ℝ F zP)).mp hdet_ne)
            exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
          let LF : Euc4 ≃L[ℝ] Euc4 :=
            (LinearEquiv.ofBijective (fderiv ℝ F zP).toLinearMap hF_bij).toContinuousLinearEquiv
          have hF_strict : HasStrictFDerivAt F (LF : Euc4 →L[ℝ] Euc4) zP := by
            have hEqL : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ F zP := by ext v; rfl
            rw [hEqL]; exact hF_cd.hasStrictFDerivAt_fderiv one_ne_zero
          let phF := hF_strict.toOpenPartialHomeomorph F
          let V : Set (Euc 2 × Euc 2) := (prodEucEquiv (show 2 + 2 = 4 by norm_num)) ⁻¹' phF.source
          have hV_open : IsOpen V := phF.open_source.preimage (prodEucEquiv (show 2 + 2 = 4 by norm_num)).continuous
          have hpV : p ∈ V := hF_strict.mem_toOpenPartialHomeomorph_source
          refine ⟨V, hV_open, hpV, (Set.finite_singleton p).subset ?_⟩
          intro q hq
          have hFq : F (prodEucEquiv (show 2 + 2 = 4 by norm_num) q) =
              F (prodEucEquiv (show 2 + 2 = 4 by norm_num) p) := by
            change e (discCoreMap4D (capSmooth k j).disc q.1) - e (discCoreMap4D (capSmooth k j).disc q.2) =
              e (discCoreMap4D (capSmooth k j).disc p.1) - e (discCoreMap4D (capSmooth k j).disc p.2)
            rw [hq.2.2.2.2, hp.2.2.2, sub_self, sub_self]
          have hEq4 := phF.injOn hq.1 hpV hFq
          exact Set.mem_singleton_iff.mpr ((prodEucEquiv (show 2 + 2 = 4 by norm_num)).injective hEq4)
        choose V hV_open hpV hV_fin using fun (p : S_off) => hiso p.1 p.2
        let Ucov : (Euc 2 × Euc 2) → Set (Euc 2 × Euc 2) := fun p =>
          if hp : p ∈ S_off then V ⟨p, hp⟩ else ∅
        obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hS_cpt.elim_finite_subcover_image
          (c := Ucov)
          (fun p hp => by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hV_open ⟨p, hp⟩)
          (fun p hp => mem_iUnion₂.mpr ⟨p, hp, by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hpV ⟨p, hp⟩⟩)
        refine (ht_fin.biUnion (t := fun p => Ucov p ∩ S_off) fun p hp => by
          dsimp only [Ucov]; rw [dite_eq_left (ht_sub hp)]; exact hV_fin ⟨p, ht_sub hp⟩).subset ?_
        intro q hq
        obtain ⟨p, hpt, hqU⟩ := mem_iUnion₂.mp (ht_cov hq)
        exact mem_iUnion₂.mpr ⟨p, hpt, hqU, hq⟩
      let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
      have hf : Function.Injective f := fun p q hpq =>
        Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
      refine (hself_fin.preimage hf.injOn).subset ?_
      rintro ⟨x, y⟩ ⟨hne, hEq⟩
      refine ⟨x.2, y.2, fun hxy => hne (by rw [Subtype.ext hxy]), ?_⟩
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
      exact hEq
    · -- Distinct caps: directly apply `finite_manifold_transverse_intersections`!
      have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
          discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth l j').disc p.2}.Finite :=
        finite_manifold_transverse_intersections (by norm_num)
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
          (fun x hx y hy => hTrans k l j j' ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hkj
            (congrArg (fun z : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m) × ClosedD2 =>
              (⟨z.1, z.2.1⟩ : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m))) h)))
      let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
      have hf : Function.Injective f := fun p q hpq =>
        Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
      refine (hfin.preimage hf.injOn).subset ?_
      rintro ⟨x, y⟩ ⟨_, hEq⟩
      refine ⟨x.2, y.2, ?_⟩
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
      exact hEq
  -- Sum over the finite set `J` of meeting transverse surfaces and the finite `PreparedCapIndex` on each.
  refine (hJ.biUnion fun l _ =>
    (Set.toFinite (Set.univ : Set (PreparedCapIndex (Q.transverseSurface l)))).biUnion
      fun j' _ => (hfin_pair l j').image Prod.fst).subset ?_
  rintro x ⟨l, j', y, hne, hEq⟩
  have hl : l ∈ J := ⟨(capSmooth k j).disc.core x,
    hsub_carr l j' ⟨y, hEq.symm⟩, hsub_carr k j ⟨x, rfl⟩⟩
  exact mem_biUnion hl (mem_biUnion (Set.mem_univ j') ⟨(x, y), ⟨hne, hEq⟩, rfl⟩)

/-- **Selective Centralizing Cap Reparametrization (Preserving `capB_matches_model_collar`!)**:
Given a family of `SmoothCap4D` caps whose cap-cap and cap-self intersections are transverse and lie
in `OpenD2` (`‖x‖ < 1`), AND where `capB` (`Sum.inr _`) already avoids cap intersections on its
model collar `{1/2 ≤ ‖x‖}`:
reparametrizes ONLY `capA` (`Sum.inl _`) via `swarmW08_exists_radialShrinkParam` (keeping `capB`
identically `SwarmW08CapParam.refl`, hence preserving `capB_matches_model_collar` verbatim!),
producing reparametrized `SmoothCap4D` caps satisfying:
- exact same `Set.range framing` and `Set.range core`,
- `capB` framing **unchanged** (`(cap' k (Sum.inr i)).disc.framing = (cap k (Sum.inr i)).disc.framing`),
- `cap_transverse`,
- **`cap_inter_central`** (`‖x‖ < 1/2 ∧ ‖y‖ < 1/2` at EVERY cap-cap and cap-self hit!),
- exact preservation of `manifoldTransverseSign4D P.orient`,
- AND exact pointwise `whitneySegLoop` preservation at EVERY cap-cap and cap-self hit pair! -/
theorem swarmW08_exists_cap_central_reparam (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (hOpenA : ∀ k (i : Fin (Q.transverseSurface k).body.genus)
      (x : ClosedD2), x ∈ swarmW08CapBad Q capSmooth k (Sum.inl i) → ‖(x : Euc 2)‖ < 1)
    (hCentralB : ∀ k (i : Fin (Q.transverseSurface k).body.genus)
      (x : ClosedD2), x ∈ swarmW08CapBad Q capSmooth k (Sum.inr i) → ‖(x : Euc 2)‖ < 1 / 2) :
    ∃ (a : ∀ k, PreparedCapIndex (Q.transverseSurface k) → SwarmW08CapParam)
      (s rLin : ∀ k, PreparedCapIndex (Q.transverseSurface k) → ℝ),
      (∀ k (i : Fin (Q.transverseSurface k).body.genus), a k (Sum.inr i) = SwarmW08CapParam.refl) ∧
      (∀ k j u, ‖u‖ ≤ rLin k j → (a k j).ψ.toEquiv u = s k j • u) ∧
      (∀ k j x, (a k j).discEquiv x ∈ swarmW08CapBad Q capSmooth k j → ‖(x : Euc 2)‖ ≤ rLin k j) ∧
      let cap' := fun k j => (capSmooth k j).swarmW08Reparam (a k j)
      (∀ k j, Set.range (cap' k j).disc.framing = Set.range (capSmooth k j).disc.framing) ∧
      (∀ k l j j' x y,
        (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
        IsManifoldTransverseAt 4 (discCoreMap4D (cap' k j).disc)
          (discCoreMap4D (cap' l j').disc) x.1 y.1) ∧
      (∀ k l j j' x y,
        (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
        (cap' k j).disc.core x = (cap' l j').disc.core y →
        ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2) := by
  classical
  -- For each `A`-cap `(k, i)`, bound the finite set `swarmW08CapBad` strictly below `1`.
  have hExA : ∀ k (i : Fin (Q.transverseSurface k).body.genus),
      ∃ (aA : SwarmW08CapParam) (sA : ℝ),
        (∀ u : Euc 2, ‖u‖ ≤ 1 / 3 → aA.ψ.toEquiv u = sA • u) ∧
        (∀ x : ClosedD2, aA.discEquiv x ∈ swarmW08CapBad Q capSmooth k (Sum.inl i) →
          ‖(x : Euc 2)‖ ≤ 1 / 3) := by
    intro k i
    have hfin := swarmW08_cap_bad_finite Q capSmooth capSmooth_eq hTrans k (Sum.inl i)
    let F : Finset ClosedD2 := hfin.toFinset
    let R : ℝ := if hne : F.Nonempty then F.sup' hne (fun x => ‖(x : Euc 2)‖) else 0
    have hR_lt1 : R < 1 := by
      dsimp only [R]
      split_ifs with hne
      · rw [Finset.sup'_lt_iff]
        intro x hx
        exact hOpenA k i x (hfin.mem_toFinset.mp hx)
      · norm_num
    obtain ⟨aA, sA, _, hlinA, hpullA⟩ := swarmW08_exists_radialShrinkParam hR_lt1
    refine ⟨aA, sA, hlinA, fun x hx => hpullA x.1 ?_⟩
    have hmemF : aA.discEquiv x ∈ F := hfin.mem_toFinset.mpr hx
    dsimp only [R]
    rw [dite_eq_left ⟨aA.discEquiv x, hmemF⟩]
    exact Finset.le_sup' (fun z : ClosedD2 => ‖(z : Euc 2)‖) hmemF
  choose aA sA hlinA hpullA using hExA
  let a : ∀ k, PreparedCapIndex (Q.transverseSurface k) → SwarmW08CapParam :=
    fun k j => Sum.elim (aA k) (fun _ => SwarmW08CapParam.refl) j
  let s : ∀ k, PreparedCapIndex (Q.transverseSurface k) → ℝ :=
    fun k j => Sum.elim (sA k) (fun _ => 1) j
  let rLin : ∀ k, PreparedCapIndex (Q.transverseSurface k) → ℝ :=
    fun k j => Sum.elim (fun _ => (1 / 3 : ℝ)) (fun _ => (1 : ℝ)) j
  have hlin : ∀ k j u, ‖u‖ ≤ rLin k j → (a k j).ψ.toEquiv u = s k j • u := by
    intro k j u hu
    rcases j with i | i
    · exact hlinA k i u hu
    · change u = (1 : ℝ) • u; simp
  have hpull : ∀ k j x, (a k j).discEquiv x ∈ swarmW08CapBad Q capSmooth k j →
      ‖(x : Euc 2)‖ ≤ rLin k j := by
    intro k j x hx
    rcases j with i | i
    · exact hpullA k i x hx
    · exact norm_le_one_of_closedD2 x
  have hcent : ∀ k j x, (a k j).discEquiv x ∈ swarmW08CapBad Q capSmooth k j →
      ‖(x : Euc 2)‖ < 1 / 2 := by
    intro k j x hx
    rcases j with i | i
    · linarith [hpullA k i x hx]
    · exact hCentralB k i x hx
  refine ⟨a, s, rLin, fun _ _ => rfl, hlin, hpull, fun k j => (capSmooth k j).swarmW08Reparam_range_framing _, ?_, ?_⟩
  · intro k l j j' x y hne
    refine (capSmooth k j).swarmW08Reparam_transverse (capSmooth l j') (a k j) (a l j') x.1 y.1 ?_
    refine hTrans k l j j' ((a k j).discEquiv x) ((a l j').discEquiv y) ?_
    intro hEq
    apply hne
    have hkl : k = l := congrArg Sigma.fst hEq
    subst hkl
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    have hjj : j = j' := congrArg Prod.fst h2
    subst hjj
    have hxy : x = y := (a k j).discEquiv.injective (congrArg Prod.snd h2)
    subst hxy
    rfl
  · intro k l j j' x y hne hHit
    have hne' : (⟨k, (j, (a k j).discEquiv x)⟩ :
        Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠
        ⟨l, (j', (a l j').discEquiv y)⟩ := by
      intro hEq
      apply hne
      have hkl : k = l := congrArg Sigma.fst hEq
      subst hkl
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have hjj : j = j' := congrArg Prod.fst h2
      subst hjj
      have hxy : x = y := (a k j).discEquiv.injective (congrArg Prod.snd h2)
      subst hxy
      rfl
    have hHit' : (capSmooth k j).disc.core ((a k j).discEquiv x) =
        (capSmooth l j').disc.core ((a l j').discEquiv y) := hHit
    exact ⟨hcent k j x ⟨l, j', (a l j').discEquiv y, hne', hHit'⟩,
      hcent l j' y ⟨k, j, (a k j).discEquiv x, hne'.symm, hHit'.symm⟩⟩

end CapFamilyCentral

end CapRadialReparam

#print axioms swarmW08_cleanChart_body_clear
#print axioms swarmW08_cleanChart_puncture_clear
#print axioms SmoothChart4D.swarmW08Shrink
#print axioms SmoothTransverseChart.swarmW08Shrink
#print axioms SmoothTransverseChart.swarmW08Shrink_clean
#print axioms SmoothTransverseChart.swarmW08Shrink_quarterNormalForm
#print axioms swarmW08_exists_shrink_disjoint_closed
#print axioms swarmW08_liftEq_of_cleanLift
#print axioms swarmW08_liftEq_of_w05CliffordModel
#print axioms swarmW08_liftEq_of_directFields
#print axioms swarmW08_clause1_and_clause5_of_liftedModel
#print axioms P1APreparedStage3Output_piece.swarmW08_badCentral
#print axioms SmoothEucDiffeo.swarmW08_det_pos_of_fix_outer
#print axioms swarmW08_exists_radialShrinkParam
#print axioms SmoothCap4D.swarmW08Reparam
#print axioms SmoothCap4D.swarmW08Reparam_manifoldTransverseSign4D
#print axioms SmoothCap4D.swarmW08Reparam_transverse
#print axioms SmoothCap4D.swarmW08Reparam_whitneySegLoop_eq
#print axioms swarmW08_cap_bad_finite
#print axioms swarmW08_exists_cap_central_reparam

end Poincare4DModern.Core
