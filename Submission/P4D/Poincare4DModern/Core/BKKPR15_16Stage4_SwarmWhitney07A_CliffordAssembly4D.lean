import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney05_CleanCornerChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostFramingThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 07A — Clifford Torus Data, Meridian Regularity, Enhanced Clean Corner Charts, and Canonical Clifford Assembly

First module of the Module 07 (Piece Clifford, Transverse Surface, Caps, and Meridian Tubing)
assembly for Frontier #2 `v4` (`P1APreparedStage3Output_piece` / `P1APreparedStage3Output_v4` /
`SwarmCliffordModelLiftEq`).

Main exports (all unconditional, zero `sorry`, `[propext, Classical.choice, Quot.sound]`):
1. **Explicit `ManifoldCliffordTorusData`** (`swarmW07CliffordData C hR`): definitional equalities
   `torus = C.scaledEmbed '' CliffordTorus 1`, `tubNhd = C.scaledEmbed '' cliffordTubularNhd 1`,
   `capA = C.scaledEmbed '' meridionalDiscA 1`, `capB = C.scaledEmbed '' meridionalDiscB 1`
   (discharging `clifford`, `clifford_torus`, `clifford_capA`, `clifford_capB` by `rfl`).
2. **Shifted Meridian Regularity & Obstacle Localization**:
   - `swarmDiskShift2D_bijective_fderiv`, `swarmMeridianAExt_bijective_fderiv`,
     `swarmMeridianBExt_bijective_fderiv`, and lifted `swarmLift_meridianA_bij_fderiv`,
     `swarmLift_meridianB_bij_fderiv` (everywhere regular on `StandardHandle`).
   - `swarmModelMeridianA_framing_mem_planes_iff` and `swarmModelMeridianB_framing_mem_planes_iff`:
     the ENTIRE 4D meridian framings meet `PlaneA ∪ PlaneB` ONLY over `p.1 = 0`.
3. **Enhanced Clean Corner Charts (`SwarmW07CleanCornerChart`, `swarmW07_exists_cleanCornerCharts`)**:
   unconditionally for EVERY `S : Stage3CleanDualOutput P δ_3`, every control radius `δ`, and every
   `cornerSide : S.κ → Bool`, produces a family of clean `SmoothTransverseChart`s at every Whitney
   corner whose `imgBall`s are pairwise disjoint, locally finite, disjoint from
   `⋃ i, Set.range (S.G' i).core`, and whose scaled radius-4 balls avoid `K ∪ ⋃ ∂` and all other
   double points of `S.F'`.
4. **Unconditional `meridian_unique_sheet_hit` & Quarter-Normal-Form `body_transverse`**:
   - `swarmW07_meridian_unique_sheet_hit`: proves BOTH uniqueness and `IsManifoldTransverseAt 4`
     for both lifted shifted meridians (`A` and `B`) from cleanliness + no-other-double-point +
     `S.F'_bij` (using immersion into a 2D coordinate plane).
   - `swarmW07_body_transverse_of_quarterNormalForm`: proves `body_transverse` directly from
     `hQNF_own` + `S.whitney_bij_fderiv` + `q k ∉ range (S.b_W k).map` (no extra derivative
     hypothesis needed).
5. **Canonical Clifford Package (`SwarmW07CliffordPackage`, `swarmW07BuildCliffordPackage`)**:
   wires the EXACT canonical constructor `swarmLiftCliffordModel` (matching `swarmW05CliffordModel`
   verbatim when applied to `swarmW05CleanCornerChart`, and guaranteeing `SwarmCliffordModelLiftEq`
   by `rfl`) into all Clifford, punctured-torus, transverse-body, hit-point, and `v4` Clauses 1, 2, 5
   fields.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Explicit `ManifoldCliffordTorusData` with Definitional Set Equalities -/

section CliffordData

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW07_mem_closedBall4_of_sq {z : Euc4}
    (h1 : z 0 ^ 2 + z 1 ^ 2 ≤ 8) (h2 : z 2 ^ 2 + z 3 ^ 2 ≤ 8) :
    z ∈ Metric.closedBall (0 : Euc4) 4 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg z]

private lemma swarmW07_cliffordTorus_subset_closedBall4 :
    DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun _ hz =>
  swarmW07_mem_closedBall4_of_sq (by linarith [hz.1]) (by linarith [hz.2])

private lemma swarmW07_cliffordTubNhd_subset_ball4 :
    DiffTop.cliffordTubularNhd 1 ⊆ Metric.ball (0 : Euc4) 4 := fun z hz => by
  rw [Metric.mem_ball, dist_zero_right]
  have h : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := hz
  have h1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) < 3 / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]
  have h2 : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) < 3 / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
  have hs1 : z 0 ^ 2 + z 1 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 0 ^ 2 + z 1 ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (z 0 ^ 2 + z 1 ^ 2)]
  have hs2 : z 2 ^ 2 + z 3 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 2 ^ 2 + z 3 ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (z 2 ^ 2 + z 3 ^ 2)]
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg z]

private lemma swarmW07_meridionalDiscA_subset_closedBall4 :
    DiffTop.meridionalDiscA 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
  swarmW07_mem_closedBall4_of_sq (by linarith [hz.1]) (by rw [hz.2.1, hz.2.2]; norm_num)

private lemma swarmW07_meridionalDiscB_subset_closedBall4 :
    DiffTop.meridionalDiscB 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
  swarmW07_mem_closedBall4_of_sq (by rw [hz.1, hz.2.1]; norm_num) (by linarith [hz.2.2])

/-- Explicit chart-lifted `ManifoldCliffordTorusData` with definitional equalities for
`torus`, `tubNhd`, `capA`, and `capB` (avoiding the opaque `Nonempty` of
`manifold_clifford_torus_in_chart`). -/
def swarmW07CliffordData {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    ManifoldCliffordTorusData C := by
  have hRle : 4 * C.scale ≤ C.radius := hR.le
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball h4lt.le
  have hT_sub := swarmW07_cliffordTorus_subset_closedBall4
  have hN_ball := swarmW07_cliffordTubNhd_subset_ball4
  have hN_sub : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    hN_ball.trans Metric.ball_subset_closedBall
  have hA_sub := swarmW07_meridionalDiscA_subset_closedBall4
  have hB_sub := swarmW07_meridionalDiscB_subset_closedBall4
  have hPA_sub : DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    inter_subset_right
  have hPB_sub : DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    inter_subset_right
  have hW_sub : DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 ⊆
      Metric.closedBall (0 : Euc4) 4 := inter_subset_right
  have hEmb4 : Topology.IsEmbedding ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) :=
    C.scaledEmbed_isEmbedding hRle
  have hSubHomeo : ∀ S : Set Euc4, S ⊆ Metric.closedBall (0 : Euc4) 4 →
      Nonempty (S ≃ₜ (C.scaledEmbed '' S : Set M)) := fun S hS => by
    let f : S → (C.scaledEmbed '' S : Set M) := fun z => ⟨C.scaledEmbed z.1, ⟨z.1, z.2, rfl⟩⟩
    have hf_emb : Topology.IsEmbedding f := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      have hcomp : (Subtype.val ∘ f : S → M) =
          ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) ∘
            (fun z : S => ⟨z.1, hS z.2⟩) := rfl
      rw [hcomp]
      refine hEmb4.comp ?_
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact Topology.IsEmbedding.subtypeVal
    have hf_surj : Function.Surjective f := fun ⟨_, z, hz, hy⟩ => ⟨⟨z, hz⟩, Subtype.ext hy⟩
    exact ⟨hf_emb.toHomeomorphOfSurjective hf_surj⟩
  have hT_cpt : IsCompact (DiffTop.CliffordTorus 1) :=
    isCompact_iff_compactSpace.mpr (DiffTop.cliffordTorus_homeomorph_torus zero_lt_one).symm.compactSpace
  have hA_cpt : IsCompact (DiffTop.meridionalDiscA 1) :=
    isCompact_iff_compactSpace.mpr (DiffTop.meridionalDiscA_homeomorph_D2 zero_lt_one).symm.compactSpace
  have hB_cpt : IsCompact (DiffTop.meridionalDiscB 1) :=
    isCompact_iff_compactSpace.mpr (DiffTop.meridionalDiscB_homeomorph_D2 zero_lt_one).symm.compactSpace
  have h0_mem : (0 : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 := Metric.mem_closedBall_self (by norm_num)
  have hptB_mem : (WithLp.toLp 2 ![0, 0, 1, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    swarmW07_mem_closedBall4_of_sq (by norm_num) (by norm_num)
  have hptA_mem : (WithLp.toLp 2 ![1, 0, 0, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    swarmW07_mem_closedBall4_of_sq (by norm_num) (by norm_num)
  have hcore_mem : (WithLp.toLp 2 ![1, 0, 1, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 :=
    swarmW07_mem_closedBall4_of_sq (by norm_num) (by norm_num)
  exact {
    torus := C.scaledEmbed '' DiffTop.CliffordTorus 1
    tubNhd := C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
    capA := C.scaledEmbed '' DiffTop.meridionalDiscA 1
    capB := C.scaledEmbed '' DiffTop.meridionalDiscB 1
    sheetA := C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)
    sheetB := C.scaledEmbed '' (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4)
    whitneySheet := C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
    ptA := C.scaledEmbed (WithLp.toLp 2 ![1, 0, 0, 0])
    ptB := C.scaledEmbed (WithLp.toLp 2 ![0, 0, 1, 0])
    corePt := C.scaledEmbed (WithLp.toLp 2 ![1, 0, 1, 0])
    torus_subset := Set.image_mono hT_sub
    tubNhd_subset := Set.image_mono hN_sub
    capA_subset := Set.image_mono hA_sub
    capB_subset := Set.image_mono hB_sub
    isCompact_torus := C.scaledEmbed_isCompact hRle hT_sub hT_cpt
    isOpen_tubNhd := C.scaledEmbed_isOpen_of_subset_ball
      (DiffTop.isOpen_cliffordTubularNhd 1) (hN_ball.trans hB4_sub)
    torus_subset_tubNhd := Set.image_mono (DiffTop.cliffordTorus_subset_tubularNhd zero_lt_one)
    isCompact_capA := C.scaledEmbed_isCompact hRle hA_sub hA_cpt
    isCompact_capB := C.scaledEmbed_isCompact hRle hB_sub hB_cpt
    torus_disjoint_sheets := by
      rw [← Set.image_union]
      exact C.scaledEmbed_disjoint hRle hT_sub (union_subset hPA_sub hPB_sub)
        ((DiffTop.cliffordTorus_disjoint_planes zero_lt_one).mono_right
          (union_subset_union inter_subset_left inter_subset_left))
    tubNhd_disjoint_sheets := by
      rw [← Set.image_union]
      exact C.scaledEmbed_disjoint hRle hN_sub (union_subset hPA_sub hPB_sub)
        ((DiffTop.cliffordTubularNhd_disjoint_planes zero_lt_one).mono_right
          (union_subset_union inter_subset_left inter_subset_left))
    capA_disjoint_sheetA := C.scaledEmbed_disjoint hRle hA_sub hPA_sub
      ((DiffTop.meridionalDiscA_disjoint_planeA zero_lt_one).mono_right inter_subset_left)
    capA_inter_sheetB := by
      rw [C.scaledEmbed_image_inter hRle hA_sub hPB_sub, ← inter_assoc,
        DiffTop.meridionalDiscA_inter_planeB 1,
        inter_eq_left.mpr (singleton_subset_iff.mpr hptB_mem), Set.image_singleton]
    capB_disjoint_sheetB := C.scaledEmbed_disjoint hRle hB_sub hPB_sub
      ((DiffTop.meridionalDiscB_disjoint_planeB zero_lt_one).mono_right inter_subset_left)
    capB_inter_sheetA := by
      rw [C.scaledEmbed_image_inter hRle hB_sub hPA_sub, ← inter_assoc,
        DiffTop.meridionalDiscB_inter_planeA 1,
        inter_eq_left.mpr (singleton_subset_iff.mpr hptA_mem), Set.image_singleton]
    capA_inter_capB := by
      rw [C.scaledEmbed_image_inter hRle hA_sub hB_sub, DiffTop.meridionalDiscA_inter_B_eq_pt 1,
        Set.image_singleton]
    sheetA_inter_sheetB := by
      rw [C.scaledEmbed_image_inter hRle hPA_sub hPB_sub]
      have hset : (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4) ∩
          (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4) = {0} := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩
          have hz : z ∈ DiffTop.PlaneA ∩ DiffTop.PlaneB := ⟨hA, hB⟩
          rwa [DiffTop.planeA_inter_planeB, mem_singleton_iff] at hz
        · rintro rfl
          have h0 : (0 : Euc4) ∈ DiffTop.PlaneA ∩ DiffTop.PlaneB := by
            rw [DiffTop.planeA_inter_planeB]; rfl
          exact ⟨⟨h0.1, h0_mem⟩, ⟨h0.2, h0_mem⟩⟩
      rw [hset, Set.image_singleton]
    torus_inter_whitney := by
      rw [C.scaledEmbed_image_inter hRle hT_sub hW_sub, ← inter_assoc,
        DiffTop.cliffordTorus_inter_whitney_eq_singleton zero_lt_one,
        inter_eq_left.mpr (singleton_subset_iff.mpr hcore_mem), Set.image_singleton]
    whitney_transverse_det := (DiffTop.cliffordTorus_whitney_transverse zero_lt_one).2.2
    disjoint_K := C.disjoint_K.mono_left (union_subset (union_subset (union_subset
      ((Set.image_mono hT_sub).trans (C.scaledEmbed_subset_imgBall hRle))
      ((Set.image_mono hN_sub).trans (C.scaledEmbed_subset_imgBall hRle)))
      ((Set.image_mono hA_sub).trans (C.scaledEmbed_subset_imgBall hRle)))
      ((Set.image_mono hB_sub).trans (C.scaledEmbed_subset_imgBall hRle)))
    torus_homeo := (hSubHomeo _ hT_sub).map fun eT_M =>
      eT_M.symm.trans (DiffTop.cliffordTorus_homeomorph_torus zero_lt_one)
    tubNhd_homeo := by
      obtain ⟨eT_M⟩ := hSubHomeo _ hT_sub
      obtain ⟨eN_M⟩ := hSubHomeo _ hN_sub
      exact ⟨(eT_M.symm.prodCongr (Homeomorph.refl _)).trans
        ((DiffTop.cliffordTorus_tubular_homeomorph zero_lt_one).trans eN_M)⟩
    capA_homeo := (hSubHomeo _ hA_sub).map fun eA_M =>
      eA_M.symm.trans (DiffTop.meridionalDiscA_homeomorph_D2 zero_lt_one)
    capB_homeo := (hSubHomeo _ hB_sub).map fun eB_M =>
      eB_M.symm.trans (DiffTop.meridionalDiscB_homeomorph_D2 zero_lt_one) }

lemma swarmW07CliffordData_torus {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    (swarmW07CliffordData C hR).torus = C.scaledEmbed '' DiffTop.CliffordTorus 1 := rfl

lemma swarmW07CliffordData_tubNhd {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    (swarmW07CliffordData C hR).tubNhd = C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := rfl

lemma swarmW07CliffordData_capA {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    (swarmW07CliffordData C hR).capA = C.scaledEmbed '' DiffTop.meridionalDiscA 1 := rfl

lemma swarmW07CliffordData_capB {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    (swarmW07CliffordData C hR).capB = C.scaledEmbed '' DiffTop.meridionalDiscB 1 := rfl

end CliffordData

/-! ## Section 2: Shifted Meridian Regularity (`bij_fderiv`) & Full Framing Obstacle Localization -/

section MeridianRegularity

private def swarmW07Polar2D (p : Euc 2) : Euc 2 :=
  p 0 • rotAngle2D (p 1) torusBaseE0

private lemma contDiff_swarmW07Polar2D : ContDiff ℝ ∞ swarmW07Polar2D := by
  have hEq : swarmW07Polar2D = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)] := by
    funext p; ext i; fin_cases i <;> simp [swarmW07Polar2D, rotAngle2D, torusBaseE0]
  rw [hEq]
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp0.mul (Real.contDiff_cos.comp hp1)
  · exact hp0.mul (Real.contDiff_sin.comp hp1)

private lemma swarmW07_fderiv_single_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euc 2 → E} {p : Euc 2} (hf : DifferentiableAt ℝ f p) (k : Fin 2) (val : E)
    (hd : HasDerivAt (fun t : ℝ => f (p + t • EuclideanSpace.single k 1)) val 0) :
    fderiv ℝ f p (EuclideanSpace.single k 1) = val := by
  have hg : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add p
  have h0 : p + (0 : ℝ) • EuclideanSpace.single k 1 = p := by simp
  have hdiff0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • EuclideanSpace.single k 1) := by
    rw [h0]; exact hf.hasFDerivAt
  exact (hdiff0.comp_hasDerivAt (0 : ℝ) hg).unique hd

private lemma swarmW07Polar2D_bijective_fderiv {p : Euc 2} (hr : 0 < p 0) :
    Function.Bijective (fderiv ℝ swarmW07Polar2D p) := by
  have hdiff := contDiff_swarmW07Polar2D.differentiable (by simp) p
  have he0 : fderiv ℝ swarmW07Polar2D p (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![Real.cos (p 1), Real.sin (p 1)] := by
    apply swarmW07_fderiv_single_of_hasDerivAt hdiff 0
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · change HasDerivAt (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 0 1)) 0)
        (Real.cos (p 1)) 0
      have hEq : (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 0 1)) 0) =
          fun t => (p 0 + t) * Real.cos (p 1) := by
        funext t; simp [swarmW07Polar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [hEq]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.cos (p 1))
    · change HasDerivAt (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 0 1)) 1)
        (Real.sin (p 1)) 0
      have hEq : (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 0 1)) 1) =
          fun t => (p 0 + t) * Real.sin (p 1) := by
        funext t; simp [swarmW07Polar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [hEq]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.sin (p 1))
  have he1 : fderiv ℝ swarmW07Polar2D p (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 ![-(p 0 * Real.sin (p 1)), p 0 * Real.cos (p 1)] := by
    apply swarmW07_fderiv_single_of_hasDerivAt hdiff 1
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · change HasDerivAt (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 1 1)) 0)
        (-(p 0 * Real.sin (p 1))) 0
      have hEq : (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 1 1)) 0) =
          fun t => p 0 * Real.cos (p 1 + t) := by
        funext t; simp [swarmW07Polar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [hEq]
      simpa [mul_neg] using ((Real.hasDerivAt_cos (p 1 + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (p 1))).const_mul (p 0)
    · change HasDerivAt (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 1 1)) 1)
        (p 0 * Real.cos (p 1)) 0
      have hEq : (fun t : ℝ => (swarmW07Polar2D (p + t • EuclideanSpace.single 1 1)) 1) =
          fun t => p 0 * Real.sin (p 1 + t) := by
        funext t; simp [swarmW07Polar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [hEq]
      simpa using ((Real.hasDerivAt_sin (p 1 + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (p 1))).const_mul (p 0)
  have hinj : Function.Injective (fderiv ℝ swarmW07Polar2D p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
    have h0 : v 0 * Real.cos (p 1) + v 1 * -(p 0 * Real.sin (p 1)) = 0 := by
      simpa using congrArg (fun u : Euc 2 => u 0) hv
    have h1 : v 0 * Real.sin (p 1) + v 1 * (p 0 * Real.cos (p 1)) = 0 := by
      simpa using congrArg (fun u : Euc 2 => u 1) hv
    have hcs := Real.cos_sq_add_sin_sq (p 1)
    have hv0 : v 0 = 0 := by
      have : v 0 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) = 0 := by
        calc v 0 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2)
            = Real.cos (p 1) * (v 0 * Real.cos (p 1) + v 1 * -(p 0 * Real.sin (p 1))) +
              Real.sin (p 1) * (v 0 * Real.sin (p 1) + v 1 * (p 0 * Real.cos (p 1))) := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [hcs, mul_one] at this; exact this
    have hv1 : v 1 = 0 := by
      have : p 0 * v 1 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) = 0 := by
        calc p 0 * v 1 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2)
            = -Real.sin (p 1) * (v 0 * Real.cos (p 1) + v 1 * -(p 0 * Real.sin (p 1))) +
              Real.cos (p 1) * (v 0 * Real.sin (p 1) + v 1 * (p 0 * Real.cos (p 1))) := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [hcs, mul_one] at this
      exact (mul_eq_zero.mp this).resolve_left hr.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- `swarmDiskShift2D` is a global `C^∞` diffeomorphism of `Euc 2` with everywhere bijective `fderiv`. -/
theorem swarmDiskShift2D_bijective_fderiv (u : Euc 2) :
    Function.Bijective (fderiv ℝ swarmDiskShift2D u) := by
  by_cases hu : ‖u‖ < 1 / 2
  · have hev : swarmDiskShift2D =ᶠ[𝓝 u] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with w hw
      exact swarmDiskShift2D_eq_self hw.le
    rw [hev.fderiv_eq, fderiv_id]
    exact Function.bijective_id
  · push Not at hu
    have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr : 0 < ‖u‖ := norm_pos_iff.mpr hne
    obtain ⟨θ, hθ⟩ := euc2_polar_repr hne
    let p : Euc 2 := WithLp.toLp 2 ![‖u‖, θ]
    let G : Euc 2 → Euc 2 := fun q =>
      WithLp.toLp 2 ![q 0, q 1 + swarmDiskCutoff (q 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (q 1))]
    have hp0 : p 0 = ‖u‖ := rfl
    have hp1 : p 1 = θ := rfl
    have hpol_p : swarmW07Polar2D p = u := by rw [swarmW07Polar2D, hp0, hp1, ← hθ]
    have hG_cd : ContDiff ℝ ∞ G := by
      have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      have hcut : ContDiff ℝ ∞ (fun q : Euc 2 => swarmDiskCutoff (q 0 ^ 2)) :=
        Real.smoothTransition.contDiff.comp (contDiff_const.mul ((hq0.pow 2).sub contDiff_const))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact hq0
      · exact hq1.add (hcut.mul (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hq1))))
    have hG_bij : Function.Bijective (fderiv ℝ G p) := by
      have hdiff := hG_cd.differentiable (by simp) p
      have he0_0 : (fderiv ℝ G p (EuclideanSpace.single 0 1)) 0 = 1 := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p hdiff.hasFDerivAt
        have hEq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘ G) =
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by funext q; rfl
        have h1 : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘ G) p =
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
          rw [hEq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
        have h2 := hproj.fderiv
        change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (fderiv ℝ G p (EuclideanSpace.single 0 1))) = 1
        rw [← ContinuousLinearMap.comp_apply, ← h2, h1]
        simp [EuclideanSpace.single]
      have he1 : fderiv ℝ G p (EuclideanSpace.single 1 1) =
          WithLp.toLp 2 ![(0 : ℝ), 1 + swarmDiskCutoff (p 0 ^ 2) * (-(7 / 8 : ℝ) * Real.cos (p 1))] := by
        apply swarmW07_fderiv_single_of_hasDerivAt hdiff 1
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · change HasDerivAt (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 0) 0 0
          have hEq : (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 0) = fun _ => p 0 := by
            funext t; simp [G, EuclideanSpace.single]
          rw [hEq]; exact hasDerivAt_const 0 _
        · change HasDerivAt (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 1)
            (1 + swarmDiskCutoff (p 0 ^ 2) * (-(7 / 8 : ℝ) * Real.cos (p 1))) 0
          have hEq : (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 1) =
              fun t => (p 1 + t) + swarmDiskCutoff (p 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (p 1 + t)) := by
            funext t; simp [G, EuclideanSpace.single]
          rw [hEq]
          have h1 : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
          have h2 : HasDerivAt (fun t : ℝ => 1 / 16 - (7 / 8 : ℝ) * Real.sin (p 1 + t))
              (-(7 / 8 : ℝ) * Real.cos (p 1)) 0 := by
            have hs := ((Real.hasDerivAt_sin (p 1 + 0)).comp (0 : ℝ) h1).const_mul (7 / 8 : ℝ)
            have hsub := (hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).sub hs
            convert hsub using 1
            · funext t; rfl
            · simp only [add_zero]; ring
          exact h1.add (h2.const_mul _)
      have hpos : 0 < 1 + swarmDiskCutoff (p 0 ^ 2) * (-(7 / 8 : ℝ) * Real.cos (p 1)) := by
        obtain ⟨hc0, hc1⟩ := swarmDiskCutoff_mem_Icc (p 0 ^ 2)
        have hcos := abs_le.mp (Real.abs_cos_le_one (p 1))
        nlinarith
      have hinj : Function.Injective (fderiv ℝ G p) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
          ext i; fin_cases i <;> simp [EuclideanSpace.single]
        rw [hv_dec, map_add, map_smul, map_smul, he1] at hv
        have h0 : v 0 * (fderiv ℝ G p (EuclideanSpace.single 0 1)) 0 + v 1 * 0 = 0 := by
          simpa using congrArg (fun x : Euc 2 => x 0) hv
        rw [he0_0, mul_one, mul_zero, add_zero] at h0
        rw [h0, zero_smul, zero_add] at hv
        have h1 : v 1 * (1 + swarmDiskCutoff (p 0 ^ 2) * (-(7 / 8 : ℝ) * Real.cos (p 1))) = 0 := by
          simpa using congrArg (fun x : Euc 2 => x 1) hv
        have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
        ext i; fin_cases i <;> assumption
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev : (swarmDiskShift2D ∘ swarmW07Polar2D) =ᶠ[𝓝 p] (swarmW07Polar2D ∘ G) := by
      have hopen : IsOpen {q : Euc 2 | 0 < q 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      filter_upwards [hopen.mem_nhds (show (0 : ℝ) < p 0 by rwa [hp0])] with q hq
      change swarmDiskShift2D (q 0 • rotAngle2D (q 1) torusBaseE0) =
        q 0 • rotAngle2D (q 1 + swarmDiskCutoff (q 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (q 1)))
          torusBaseE0
      exact swarmDiskShift2D_smul_rotBase hq (q 1)
    have hcomp_eq : (fderiv ℝ swarmDiskShift2D u).comp (fderiv ℝ swarmW07Polar2D p) =
        (fderiv ℝ swarmW07Polar2D (G p)).comp (fderiv ℝ G p) := by
      have h1 := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp p (contDiff_swarmDiskShift2D.differentiable (by simp) _)
            (contDiff_swarmW07Polar2D.differentiable (by simp) p),
          fderiv_comp p (contDiff_swarmW07Polar2D.differentiable (by simp) (G p))
            (hG_cd.differentiable (by simp) p), hpol_p] at h1
      exact h1
    have hRHS_bij : Function.Bijective ((fderiv ℝ swarmW07Polar2D (G p)).comp (fderiv ℝ G p)) :=
      (swarmW07Polar2D_bijective_fderiv (show 0 < (G p) 0 by simpa [G, hp0] using hr)).comp hG_bij
    have hL_bij : Function.Bijective (fderiv ℝ swarmW07Polar2D p) :=
      swarmW07Polar2D_bijective_fderiv (by rwa [hp0])
    rw [← hcomp_eq] at hRHS_bij
    constructor
    · intro a b hab
      obtain ⟨a', rfl⟩ := hL_bij.2 a
      obtain ⟨b', rfl⟩ := hL_bij.2 b
      exact congrArg (fderiv ℝ swarmW07Polar2D p) (hRHS_bij.1 hab)
    · intro y
      obtain ⟨x, hx⟩ := hRHS_bij.2 y
      exact ⟨fderiv ℝ swarmW07Polar2D p x, hx⟩

private lemma swarmW07_cos_sub_sin_pos {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma swarmW07_cos_add_sin_pos {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t + Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).1
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma swarmW07_normalMap_bij {sgn sgn2 : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hsgn2 : sgn2 = 1 ∨ sgn2 = -1) {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    let F : Euc 2 → Euc 2 := fun v =>
      (1 + sgn * (Real.cos (v 1 / 8) + sgn2 * Real.sin (v 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle (v 0 / 8)) torusBaseE0
    Function.Bijective (fderiv ℝ F w) := by
  intro F
  let G : Euc 2 → Euc 2 := fun v =>
    WithLp.toLp 2 ![1 + sgn * (Real.cos (v 1 / 8) + sgn2 * Real.sin (v 1 / 8)) / 64,
      swarmShiftAngle (v 0 / 8)]
  have hFG : F = swarmW07Polar2D ∘ G := by
    funext v; simp [F, G, swarmW07Polar2D]
  have hw1 : |w 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hrad_pos : 0 < (G w) 0 := by
    change 0 < 1 + sgn * (Real.cos (w 1 / 8) + sgn2 * Real.sin (w 1 / 8)) / 64
    have hc := abs_le.mp (Real.abs_cos_le_one (w 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one (w 1 / 8))
    rcases hsgn with rfl | rfl <;> rcases hsgn2 with rfl | rfl <;> linarith
  have hG_cd : ContDiff ℝ ∞ G := by
    have hv0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0 / 8) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const 8
    have hv1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1 / 8) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const 8
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add ((contDiff_const.mul
        ((Real.contDiff_cos.comp hv1).add (contDiff_const.mul (Real.contDiff_sin.comp hv1)))).div_const 64)
    · exact contDiff_swarmShiftAngle.comp hv0
  have hdiff := hG_cd.differentiable (by simp) w
  have he0 : fderiv ℝ G w (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![(0 : ℝ), (1 - (7 / 8 : ℝ) * Real.cos (w 0 / 8)) / 8] := by
    apply swarmW07_fderiv_single_of_hasDerivAt hdiff 0
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · change HasDerivAt (fun t : ℝ => (G (w + t • EuclideanSpace.single 0 1)) 0) 0 0
      have hEq : (fun t : ℝ => (G (w + t • EuclideanSpace.single 0 1)) 0) = fun _ => (G w) 0 := by
        funext t; simp [G, EuclideanSpace.single]
      rw [hEq]; exact hasDerivAt_const 0 _
    · change HasDerivAt (fun t : ℝ => (G (w + t • EuclideanSpace.single 0 1)) 1)
        ((1 - (7 / 8 : ℝ) * Real.cos (w 0 / 8)) / 8) 0
      have hEq : (fun t : ℝ => (G (w + t • EuclideanSpace.single 0 1)) 1) =
          swarmShiftAngle ∘ fun t => (w 0 + t) / 8 := by
        funext t; simp [G, EuclideanSpace.single]
      rw [hEq]
      have hlin : HasDerivAt (fun t : ℝ => (w 0 + t) / 8) (1 / 8) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 0)).div_const 8
      have hc := (hasDerivAt_swarmShiftAngle ((w 0 + 0) / 8)).comp (0 : ℝ) hlin
      simpa [add_zero, div_eq_mul_inv] using hc
  have he1 : fderiv ℝ G w (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 ![sgn * (-Real.sin (w 1 / 8) + sgn2 * Real.cos (w 1 / 8)) / 512, (0 : ℝ)] := by
    apply swarmW07_fderiv_single_of_hasDerivAt hdiff 1
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · change HasDerivAt (fun t : ℝ => (G (w + t • EuclideanSpace.single 1 1)) 0)
        (sgn * (-Real.sin (w 1 / 8) + sgn2 * Real.cos (w 1 / 8)) / 512) 0
      have hEq : (fun t : ℝ => (G (w + t • EuclideanSpace.single 1 1)) 0) =
          fun t => 1 + sgn * (Real.cos ((w 1 + t) / 8) + sgn2 * Real.sin ((w 1 + t) / 8)) / 64 := by
        funext t; simp [G, EuclideanSpace.single]
      rw [hEq]
      have hlin : HasDerivAt (fun t : ℝ => (w 1 + t) / 8) (1 / 8) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 1)).div_const 8
      have hc := (Real.hasDerivAt_cos ((w 1 + 0) / 8)).comp (0 : ℝ) hlin
      have hs := ((Real.hasDerivAt_sin ((w 1 + 0) / 8)).comp (0 : ℝ) hlin).const_mul sgn2
      have hsum := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (((hc.add hs).const_mul sgn).div_const 64)
      convert hsum using 1
      · funext t; simp [Pi.add_apply]
      · simp only [add_zero]; ring
    · change HasDerivAt (fun t : ℝ => (G (w + t • EuclideanSpace.single 1 1)) 1) 0 0
      have hEq : (fun t : ℝ => (G (w + t • EuclideanSpace.single 1 1)) 1) = fun _ => (G w) 1 := by
        funext t; simp [G, EuclideanSpace.single]
      rw [hEq]; exact hasDerivAt_const 0 _
  have hG_bij : Function.Bijective (fderiv ℝ G w) := by
    have ha_ne : (1 - (7 / 8 : ℝ) * Real.cos (w 0 / 8)) / 8 ≠ 0 := by
      have hc := (abs_le.mp (Real.abs_cos_le_one (w 0 / 8))).2; linarith
    have hb_ne : sgn * (-Real.sin (w 1 / 8) + sgn2 * Real.cos (w 1 / 8)) / 512 ≠ 0 := by
      have h1 := swarmW07_cos_sub_sin_pos hw1
      have h2 := swarmW07_cos_add_sin_pos hw1
      rcases hsgn with rfl | rfl <;> rcases hsgn2 with rfl | rfl <;> linarith
    have hinj : Function.Injective (fderiv ℝ G w) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
      have h0 : v 1 * (sgn * (-Real.sin (w 1 / 8) + sgn2 * Real.cos (w 1 / 8)) / 512) = 0 := by
        simpa using congrArg (fun x : Euc 2 => x 0) hv
      have h1 : v 0 * ((1 - (7 / 8 : ℝ) * Real.cos (w 0 / 8)) / 8) = 0 := by
        simpa using congrArg (fun x : Euc 2 => x 1) hv
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_right ha_ne
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_right hb_ne
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [hFG, fderiv_comp w (contDiff_swarmW07Polar2D.differentiable (by simp) (G w)) hdiff]
  exact (swarmW07Polar2D_bijective_fderiv hrad_pos).comp hG_bij

/-- `swarmMeridianAExt` is a smooth immersion at every point of `StandardHandle`. -/
theorem swarmMeridianAExt_bijective_fderiv (p : StandardHandle) :
    Function.Bijective (fderiv ℝ swarmMeridianAExt (handleToEuc4 p)) := by
  set z₀ : Euc4 := handleToEuc4 p
  have hdiff := contDiff_swarmMeridianAExt.differentiable (by simp) z₀
  let g₂ : Euc 2 → Euc 2 := fun w =>
    (1 + (Real.cos (w 1 / 8) - Real.sin (w 1 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0
  have hg₂_bij : Function.Bijective (fderiv ℝ g₂ p.2.1) := by
    have hEq : g₂ = fun w =>
        (1 + (1 : ℝ) * (Real.cos (w 1 / 8) + (-1 : ℝ) * Real.sin (w 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0 := by
      funext w; dsimp only [g₂]; congr 1; ring
    rw [hEq]
    exact swarmW07_normalMap_bij (Or.inl rfl) (Or.inr rfl) (mem_closedBall_zero_iff.mp p.2.2)
  have hw1 : |p.2.1 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1_pos : 0 < 1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64 := by
    linarith [swarmW07_cos_add_sin_pos hw1]
  have hg₂_cd : ContDiff ℝ ∞ g₂ := by
    have hcomp : g₂ = (euc4SndCLM ∘ swarmMeridianAExt) ∘ fun w : Euc 2 => euc2ProdToEuc4 (0, w) := by
      funext w; simp [g₂, swarmMeridianAExt, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hcomp]
    exact (euc4SndCLM.contDiff.comp contDiff_swarmMeridianAExt).comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hinj : Function.Injective (fderiv ℝ swarmMeridianAExt z₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- First show `euc4SndCLM v = 0` from the `euc4SndCLM` block (which is independent of `u`).
    have hsnd_eq : euc4SndCLM ∘ swarmMeridianAExt = g₂ ∘ euc4SndCLM := by
      funext z; simp [g₂, swarmMeridianAExt, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd_fd : euc4SndCLM.comp (fderiv ℝ swarmMeridianAExt z₀) =
        (fderiv ℝ g₂ p.2.1).comp euc4SndCLM := by
      have hL := (euc4SndCLM.hasFDerivAt.comp z₀ hdiff.hasFDerivAt).fderiv
      have hR := ((hg₂_cd.differentiable (by simp) _).hasFDerivAt.comp z₀ euc4SndCLM.hasFDerivAt).fderiv
      have hz2 : euc4SndCLM z₀ = p.2.1 := by
        simp [z₀, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hL, hsnd_eq, hR, hz2]
    have hv2_zero : euc4SndCLM v = 0 := by
      apply hg₂_bij.1
      rw [map_zero]
      have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) hsnd_fd
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [← this, hv, map_zero]
    -- Now `v = euc2ProdToEuc4 (u, 0)` lies in the first factor; differentiate along `u ↦ (u, p.2.1)`.
    let emb1 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    have hv_emb : v = emb1 (euc4FstCLM v) := by
      have h2 : (euc4ToEuc2Prod v).2 = 0 := hv2_zero
      change v = euc2ProdToEuc4 ((euc4ToEuc2Prod v).1, 0)
      rw [← h2, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    let f₁ : Euc 2 → Euc 2 := fun u =>
      (1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64) • swarmDiskShift2D (-u)
    have hf₁_eq : (fun u : Euc 2 => euc4FstCLM (swarmMeridianAExt (euc2ProdToEuc4 (u, p.2.1)))) = f₁ := by
      funext u; simp [f₁, swarmMeridianAExt, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hlin_hfd : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, p.2.1)) emb1 p.1.1 := by
      have hEq : (fun u : Euc 2 => euc2ProdToEuc4 (u, p.2.1)) =
          fun u => emb1 u + euc2ProdToEuc4 (0, p.2.1) := by
        funext u; ext i; fin_cases i <;> simp [emb1, euc2ProdToEuc4CLM, euc2ProdToEuc4]
      rw [hEq]; exact emb1.hasFDerivAt.add_const _
    have hcomp_hfd : HasFDerivAt f₁
        (euc4FstCLM.comp ((fderiv ℝ swarmMeridianAExt z₀).comp emb1)) p.1.1 := by
      rw [← hf₁_eq]
      have hz_eq : euc2ProdToEuc4 (p.1.1, p.2.1) = z₀ := rfl
      have h1 := (euc4FstCLM.hasFDerivAt.comp z₀ hdiff.hasFDerivAt)
      rw [← hz_eq] at h1
      have hcomp := h1.comp p.1.1 hlin_hfd
      rw [ContinuousLinearMap.comp_assoc] at hcomp
      exact hcomp
    have hf₁_zero : fderiv ℝ f₁ p.1.1 (euc4FstCLM v) = 0 := by
      rw [hcomp_hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ← hv_emb, hv, map_zero]
    have hf₁_bij : Function.Bijective (fderiv ℝ f₁ p.1.1) := by
      have h1 : f₁ = ((1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64) •
          ContinuousLinearMap.id ℝ (Euc 2)) ∘ (swarmDiskShift2D ∘ (-ContinuousLinearMap.id ℝ (Euc 2))) := rfl
      have hfd := (((1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64) •
          ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.comp _
          ((contDiff_swarmDiskShift2D.differentiable (by simp) _).hasFDerivAt.comp p.1.1
            (-ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt)).fderiv
      rw [h1, hfd]
      have hsm_bij : Function.Bijective ((1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64) •
          ContinuousLinearMap.id ℝ (Euc 2)) :=
        ⟨fun a b h => smul_right_injective (Euc 2) hr1_pos.ne' h,
         fun y => ⟨(1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64)⁻¹ • y, by
           simp [smul_smul, inv_mul_cancel₀ hr1_pos.ne']⟩⟩
      have hneg_bij : Function.Bijective (-ContinuousLinearMap.id ℝ (Euc 2)) :=
        ⟨fun a b h => neg_inj.mp h, fun y => ⟨-y, by simp⟩⟩
      exact hsm_bij.comp ((swarmDiskShift2D_bijective_fderiv (-p.1.1)).comp hneg_bij)
    have hv1_zero : euc4FstCLM v = 0 := hf₁_bij.1 (hf₁_zero.trans (map_zero _).symm)
    rw [hv_emb, hv1_zero, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- `swarmMeridianBExt` is a smooth immersion at every point of `StandardHandle`. -/
theorem swarmMeridianBExt_bijective_fderiv (p : StandardHandle) :
    Function.Bijective (fderiv ℝ swarmMeridianBExt (handleToEuc4 p)) := by
  set z₀ : Euc4 := handleToEuc4 p
  have hdiff := contDiff_swarmMeridianBExt.differentiable (by simp) z₀
  let g₁ : Euc 2 → Euc 2 := fun w =>
    (1 - (Real.cos (w 1 / 8) + Real.sin (w 1 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0
  have hg₁_bij : Function.Bijective (fderiv ℝ g₁ p.2.1) := by
    have hEq : g₁ = fun w =>
        (1 + (-1 : ℝ) * (Real.cos (w 1 / 8) + (1 : ℝ) * Real.sin (w 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0 := by
      funext w; dsimp only [g₁]; congr 1; ring
    rw [hEq]
    exact swarmW07_normalMap_bij (Or.inr rfl) (Or.inl rfl) (mem_closedBall_zero_iff.mp p.2.2)
  have hr2_pos : 0 < 1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64 := by
    have hc := (abs_le.mp (Real.abs_cos_le_one (p.2.1 1 / 8))).2
    have hs := (abs_le.mp (Real.abs_sin_le_one (p.2.1 1 / 8))).1
    linarith
  have hg₁_cd : ContDiff ℝ ∞ g₁ := by
    have hcomp : g₁ = (euc4FstCLM ∘ swarmMeridianBExt) ∘ fun w : Euc 2 => euc2ProdToEuc4 (0, w) := by
      funext w; simp [g₁, swarmMeridianBExt, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hcomp]
    exact (euc4FstCLM.contDiff.comp contDiff_swarmMeridianBExt).comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hinj : Function.Injective (fderiv ℝ swarmMeridianBExt z₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hfst_eq : euc4FstCLM ∘ swarmMeridianBExt = g₁ ∘ euc4SndCLM := by
      funext z; simp [g₁, swarmMeridianBExt, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hfst_fd : euc4FstCLM.comp (fderiv ℝ swarmMeridianBExt z₀) =
        (fderiv ℝ g₁ p.2.1).comp euc4SndCLM := by
      have hL := (euc4FstCLM.hasFDerivAt.comp z₀ hdiff.hasFDerivAt).fderiv
      have hR := ((hg₁_cd.differentiable (by simp) _).hasFDerivAt.comp z₀ euc4SndCLM.hasFDerivAt).fderiv
      have hz2 : euc4SndCLM z₀ = p.2.1 := by
        simp [z₀, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hL, hfst_eq, hR, hz2]
    have hv2_zero : euc4SndCLM v = 0 := by
      apply hg₁_bij.1
      rw [map_zero]
      have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) hfst_fd
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [← this, hv, map_zero]
    let emb1 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    have hv_emb : v = emb1 (euc4FstCLM v) := by
      have h2 : (euc4ToEuc2Prod v).2 = 0 := hv2_zero
      change v = euc2ProdToEuc4 ((euc4ToEuc2Prod v).1, 0)
      rw [← h2, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    let f₂ : Euc 2 → Euc 2 := fun u =>
      (1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64) • swarmDiskShift2D (-u)
    have hf₂_eq : (fun u : Euc 2 => euc4SndCLM (swarmMeridianBExt (euc2ProdToEuc4 (u, p.2.1)))) = f₂ := by
      funext u; simp [f₂, swarmMeridianBExt, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hlin_hfd : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, p.2.1)) emb1 p.1.1 := by
      have hEq : (fun u : Euc 2 => euc2ProdToEuc4 (u, p.2.1)) =
          fun u => emb1 u + euc2ProdToEuc4 (0, p.2.1) := by
        funext u; ext i; fin_cases i <;> simp [emb1, euc2ProdToEuc4CLM, euc2ProdToEuc4]
      rw [hEq]; exact emb1.hasFDerivAt.add_const _
    have hcomp_hfd : HasFDerivAt f₂
        (euc4SndCLM.comp ((fderiv ℝ swarmMeridianBExt z₀).comp emb1)) p.1.1 := by
      rw [← hf₂_eq]
      have hz_eq : euc2ProdToEuc4 (p.1.1, p.2.1) = z₀ := rfl
      have h1 := (euc4SndCLM.hasFDerivAt.comp z₀ hdiff.hasFDerivAt)
      rw [← hz_eq] at h1
      have hcomp := h1.comp p.1.1 hlin_hfd
      rw [ContinuousLinearMap.comp_assoc] at hcomp
      exact hcomp
    have hf₂_zero : fderiv ℝ f₂ p.1.1 (euc4FstCLM v) = 0 := by
      rw [hcomp_hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ← hv_emb, hv, map_zero]
    have hf₂_bij : Function.Bijective (fderiv ℝ f₂ p.1.1) := by
      have h1 : f₂ = ((1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64) •
          ContinuousLinearMap.id ℝ (Euc 2)) ∘ (swarmDiskShift2D ∘ (-ContinuousLinearMap.id ℝ (Euc 2))) := rfl
      have hfd := (((1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64) •
          ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.comp _
          ((contDiff_swarmDiskShift2D.differentiable (by simp) _).hasFDerivAt.comp p.1.1
            (-ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt)).fderiv
      rw [h1, hfd]
      have hsm_bij : Function.Bijective ((1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64) •
          ContinuousLinearMap.id ℝ (Euc 2)) :=
        ⟨fun a b h => smul_right_injective (Euc 2) hr2_pos.ne' h,
         fun y => ⟨(1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64)⁻¹ • y, by
           simp [smul_smul, inv_mul_cancel₀ hr2_pos.ne']⟩⟩
      have hneg_bij : Function.Bijective (-ContinuousLinearMap.id ℝ (Euc 2)) :=
        ⟨fun a b h => neg_inj.mp h, fun y => ⟨-y, by simp⟩⟩
      exact hsm_bij.comp ((swarmDiskShift2D_bijective_fderiv (-p.1.1)).comp hneg_bij)
    have hv1_zero : euc4FstCLM v = 0 := hf₂_bij.1 (hf₂_zero.trans (map_zero _).symm)
    rw [hv_emb, hv1_zero, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- The ENTIRE 4D framing of `swarmModelMeridianA` meets `PlaneA ∪ PlaneB` ONLY at `p.1 = 0`. -/
theorem swarmModelMeridianA_framing_mem_planes_iff (p : StandardHandle) :
    swarmModelMeridianA.framing p ∈ PlaneA ∪ PlaneB ↔ (p.1 : Euc 2) = 0 := by
  have hhe : euc4ToEuc2Prod (handleToEuc4 p) = (p.1.1, p.2.1) :=
    euc4ToEuc2Prod_euc2ProdToEuc4 (p.1.1, p.2.1)
  have hfst_val : (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).1 =
      (1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64) •
        swarmDiskShift2D (-(p.1 : Euc 2)) := by
    change (euc4ToEuc2Prod (swarmMeridianAExt (handleToEuc4 p))).1 = _
    unfold swarmMeridianAExt
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change (1 + (Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) +
        Real.sin ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8)) / 64) •
      swarmDiskShift2D (-(euc4ToEuc2Prod (handleToEuc4 p)).1) = _
    rw [hhe]
  constructor
  · rintro (hA | hB)
    · exfalso; linarith [(swarmModelMeridianA_framing_pos p).1, hA.1]
    · have hw1 : |p.2.1 1 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hr1_pos : 0 < 1 + (Real.cos (p.2.1 1 / 8) + Real.sin (p.2.1 1 / 8)) / 64 := by
        linarith [swarmW07_cos_add_sin_pos hw1]
      have hfst : (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).1 = 0 := by
        ext i; fin_cases i; exact hB.1; exact hB.2
      rw [hfst_val] at hfst
      have hsh : swarmDiskShift2D (-(p.1 : Euc 2)) = 0 :=
        (smul_eq_zero.mp hfst).resolve_left hr1_pos.ne'
      have hn : ‖(p.1 : Euc 2)‖ = 0 := by
        have := congrArg norm hsh
        rwa [norm_swarmDiskShift2D, norm_neg, norm_zero] at this
      exact norm_eq_zero.mp hn
  · intro hp0
    right
    have h0 : (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).1 = 0 := by
      rw [hfst_val, hp0, neg_zero]; simp [swarmDiskShift2D]
    exact ⟨congrArg (fun v : Euc 2 => v 0) h0, congrArg (fun v : Euc 2 => v 1) h0⟩

/-- The ENTIRE 4D framing of `swarmModelMeridianB` meets `PlaneA ∪ PlaneB` ONLY at `p.1 = 0`. -/
theorem swarmModelMeridianB_framing_mem_planes_iff (p : StandardHandle) :
    swarmModelMeridianB.framing p ∈ PlaneA ∪ PlaneB ↔ (p.1 : Euc 2) = 0 := by
  have hhe : euc4ToEuc2Prod (handleToEuc4 p) = (p.1.1, p.2.1) :=
    euc4ToEuc2Prod_euc2ProdToEuc4 (p.1.1, p.2.1)
  have hsnd_val : (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2 =
      (1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64) •
        swarmDiskShift2D (-(p.1 : Euc 2)) := by
    change (euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).2 = _
    unfold swarmMeridianBExt
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change (1 - (Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) -
        Real.sin ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8)) / 64) •
      swarmDiskShift2D (-(euc4ToEuc2Prod (handleToEuc4 p)).1) = _
    rw [hhe]
  constructor
  · rintro (hA | hB)
    · have hr2_pos : 0 < 1 - (Real.cos (p.2.1 1 / 8) - Real.sin (p.2.1 1 / 8)) / 64 := by
        have hc := (abs_le.mp (Real.abs_cos_le_one (p.2.1 1 / 8))).2
        have hs := (abs_le.mp (Real.abs_sin_le_one (p.2.1 1 / 8))).1
        linarith
      have hsnd : (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2 = 0 := by
        ext i; fin_cases i; exact hA.1; exact hA.2
      rw [hsnd_val] at hsnd
      have hsh : swarmDiskShift2D (-(p.1 : Euc 2)) = 0 :=
        (smul_eq_zero.mp hsnd).resolve_left hr2_pos.ne'
      have hn : ‖(p.1 : Euc 2)‖ = 0 := by
        have := congrArg norm hsh
        rwa [norm_swarmDiskShift2D, norm_neg, norm_zero] at this
      exact norm_eq_zero.mp hn
    · exfalso; linarith [(swarmModelMeridianB_framing_pos p).1, hB.1]
  · intro hp0
    left
    have h0 : (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2 = 0 := by
      rw [hsnd_val, hp0, neg_zero]; simp [swarmDiskShift2D]
    exact ⟨congrArg (fun v : Euc 2 => v 0) h0, congrArg (fun v : Euc 2 => v 1) h0⟩

/-- The entire framing of `swarmModelMeridianA` is disjoint from `swarmModelStage.toThickened.coreSurface`
(in fact from all of `CliffordTorus 1`). -/
lemma swarmModelMeridianA_framing_disjoint_torus :
    Disjoint (Set.range swarmModelMeridianA.framing) (DiffTop.CliffordTorus 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hT
  have hgt := swarmModelMeridianA_snd_norm_gt_one p
  have hsq : ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    linarith [hT.2]
  nlinarith [norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2]

/-- The entire framing of `swarmModelMeridianB` is disjoint from `swarmModelStage.toThickened.coreSurface`
(in fact from all of `CliffordTorus 1`). -/
lemma swarmModelMeridianB_framing_disjoint_torus :
    Disjoint (Set.range swarmModelMeridianB.framing) (DiffTop.CliffordTorus 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hT
  have hlt := swarmModelMeridianB_snd_norm_lt_one p
  have hsq : ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    linarith [hT.2]
  nlinarith [norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2]

/-- Open interior of `swarmModelMeridianA` misses `basisA`. -/
lemma swarmModelMeridianA_open_disj_basis :
    Disjoint (swarmModelMeridianA.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  rw [← swarmModelMeridianA.agrees_boundary q] at hq
  have hpq : q.1 = p := swarmMeridianA_handle_injective hq
  have h1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
  have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at h2; linarith

/-- Open interior of `swarmModelMeridianB` misses `basisB`. -/
lemma swarmModelMeridianB_open_disj_basis :
    Disjoint (swarmModelMeridianB.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  rw [← swarmModelMeridianB.agrees_boundary q] at hq
  have hpq : q.1 = p := swarmMeridianB_handle_injective hq
  have h1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
  have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at h2; linarith

/-- Lifted `meridianA` of `swarmLiftCliffordModel` is an immersion everywhere on `StandardHandle`. -/
theorem swarmLift_meridianA_bij_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) (hKObs : K ⊆ Obs)
    (hObsBody : Disjoint (C.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs)
    (hObsPunc : Disjoint (C.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs)
    (p : StandardHandle) :
    let L := swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc
    Function.Bijective (fderiv ℝ (chartAt Euc4 (L.meridianA.extMap (handleToEuc4 p)) ∘
      L.meridianA.extMap) (handleToEuc4 p)) := by
  intro L
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR
  have hball2 : swarmMeridianAExt (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 :=
    swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩
  have hev : L.meridianA.extMap =ᶠ[𝓝 (handleToEuc4 p)] (φ.map ∘ swarmMeridianAExt) := by
    have hopen : IsOpen (swarmMeridianAExt ⁻¹' Metric.ball (0 : Euc4) 2) :=
      Metric.isOpen_ball.preimage contDiff_swarmMeridianAExt.continuous
    filter_upwards [hopen.mem_nhds hball2] with z hz
    change C.scaledEmbed (a4BallClamp (swarmMeridianAExt z)) = C.scaledEmbed (swarmMeridianAExt z)
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)]
  have hpt : L.meridianA.extMap (handleToEuc4 p) = (φ.map ∘ swarmMeridianAExt) (handleToEuc4 p) :=
    hev.self_of_nhds
  rw [hpt, (hev.fun_comp (chartAt Euc4 ((φ.map ∘ swarmMeridianAExt) (handleToEuc4 p)))).fderiv_eq]
  exact φ.comp_regular contDiff_swarmMeridianAExt.contDiffAt
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hball2)
    (swarmMeridianAExt_bijective_fderiv p)

/-- Lifted `meridianB` of `swarmLiftCliffordModel` is an immersion everywhere on `StandardHandle`. -/
theorem swarmLift_meridianB_bij_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) (hKObs : K ⊆ Obs)
    (hObsBody : Disjoint (C.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs)
    (hObsPunc : Disjoint (C.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs)
    (p : StandardHandle) :
    let L := swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc
    Function.Bijective (fderiv ℝ (chartAt Euc4 (L.meridianB.extMap (handleToEuc4 p)) ∘
      L.meridianB.extMap) (handleToEuc4 p)) := by
  intro L
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR
  have hball2 : swarmMeridianBExt (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 :=
    swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩
  have hev : L.meridianB.extMap =ᶠ[𝓝 (handleToEuc4 p)] (φ.map ∘ swarmMeridianBExt) := by
    have hopen : IsOpen (swarmMeridianBExt ⁻¹' Metric.ball (0 : Euc4) 2) :=
      Metric.isOpen_ball.preimage contDiff_swarmMeridianBExt.continuous
    filter_upwards [hopen.mem_nhds hball2] with z hz
    change C.scaledEmbed (a4BallClamp (swarmMeridianBExt z)) = C.scaledEmbed (swarmMeridianBExt z)
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)]
  have hpt : L.meridianB.extMap (handleToEuc4 p) = (φ.map ∘ swarmMeridianBExt) (handleToEuc4 p) :=
    hev.self_of_nhds
  rw [hpt, (hev.fun_comp (chartAt Euc4 ((φ.map ∘ swarmMeridianBExt) (handleToEuc4 p)))).fderiv_eq]
  exact φ.comp_regular contDiff_swarmMeridianBExt.contDiffAt
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hball2)
    (swarmMeridianBExt_bijective_fderiv p)

end MeridianRegularity

/-! ## Section 3: Enhanced Clean Corner Charts (Pairwise Disjoint, Locally Finite, Dual/DP-Clean) -/

section EnhancedCleanCharts

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- A family of clean corner charts at every Whitney corner of `S`, recording every local isolation
property needed by Module 07 (clean obstacle, no other double point of `S.F'` in `closedBall 0 4`,
boundary/dual avoidance, pairwise disjointness, and local finiteness). -/
structure SwarmW07CleanCornerChart
    (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius) (cornerSide : S.κ → Bool) where
  chart : ∀ k : S.κ, SmoothTransverseChart r δ K
    (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
    (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
    ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint (cornerSide k)))
  clean : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    (chart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB
  planeA : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
    (chart k).chart.scaledEmbed z ∈ Set.range (S.F' (S.whitneyPair k).firstDisc).core
  planeB : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
    (chart k).chart.scaledEmbed z ∈ Set.range (S.F' (S.whitneyPair k).secondDisc).core
  avoids_K_bdy : ∀ k, Disjoint (chart k).chart.imgBall (K ∪ ⋃ j, Set.range (P.boundary j).map)
  no_other_dp : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ≠ 0 →
    ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
      (S.F' i).core x = (chart k).chart.scaledEmbed z →
      (S.F' j).core y ≠ (chart k).chart.scaledEmbed z
  avoids_G : ∀ k i, Disjoint (chart k).chart.imgBall (Set.range (S.G' i).core)
  pairwise_disjoint : Pairwise (Disjoint on fun k => (chart k).chart.imgBall)
  locally_finite : LocallyFinite (fun k => (chart k).chart.imgBall)

/-- Canonical `swarmLiftCliffordModel` attached to a `SwarmW07CleanCornerChart`. -/
lemma SwarmW07CleanCornerChart.body_clear {S : Stage3CleanDualOutput P δ_3}
    {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ) :
    Disjoint ((CC.chart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening)
      (stage3WhitneyObstacle P S.F') := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hObs
  exact Set.disjoint_left.mp swarmW05_body_disjoint_planes hz
    (CC.clean k z (swarmW05_body_subset_closedBall4 hz) hObs)

lemma SwarmW07CleanCornerChart.puncture_clear {S : Stage3CleanDualOutput P δ_3}
    {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ) :
    Disjoint ((CC.chart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing)
      (stage3WhitneyObstacle P S.F') := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hObs
  exact Set.disjoint_left.mp swarmW05_puncture_disjoint_planes hz
    (CC.clean k z (swarmW05_puncture_subset_closedBall4 hz) hObs)

/-- The canonical shifted Clifford lift on `CC.chart k`, built by the EXACT `swarmLiftCliffordModel`
constructor (so `SwarmCliffordModelLiftEq` holds automatically by `rfl`). -/
def SwarmW07CleanCornerChart.cliffordModel {S : Stage3CleanDualOutput P δ_3}
    {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ) :
    SwarmLiftedCliffordModel (CC.chart k).chart (swarmW05_K_subset_obstacle S) :=
  swarmLiftCliffordModel (CC.chart k).chart (CC.chart k).scale_four
    (swarmW05_K_subset_obstacle S) (CC.body_clear k) (CC.puncture_clear k)

private lemma swarmW07_corners_distinct (S : Stage3CleanDualOutput P δ_3)
    {k l : S.κ} {s t : Bool} (hne : (k, s) ≠ (l, t)) :
    (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s) ≠
      (S.F' (S.whitneyPair l).firstDisc).core ((S.whitneyPair l).firstPoint t) := by
  by_cases hkl : k = l
  · subst hkl
    have hst : s ≠ t := fun h => hne (Prod.ext rfl h)
    intro hEq
    have hAB : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint s) : SheetDom ι) ≠
        Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint s) :=
      fun h => (S.whitneyPair k).distinct s (Sum.inl_injective h)
    by_cases hp1 : (S.whitneyPair k).firstPoint s = (S.whitneyPair k).firstPoint t
    · by_cases hp2 : (S.whitneyPair k).secondPoint s = (S.whitneyPair k).secondPoint t
      · have hss := (S.whitneyPair k).signed s
        have hst' := (S.whitneyPair k).signed t
        rw [hp1, hp2] at hss
        rw [hss] at hst'
        cases s <;> cases t <;> simp [signToInt] at hst' hst
      · have hAD : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint s) : SheetDom ι) ≠
            Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint t) := by
          rw [hp1]; exact fun h => (S.whitneyPair k).distinct t (Sum.inl_injective h)
        have hBD : (Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint s) : SheetDom ι) ≠
            Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint t) :=
          fun h => hp2 (congrArg Prod.snd (Sum.inl_injective h))
        exact S.no_triple _ _ _ hAB hAD hBD ((S.whitneyPair k).same_image s)
          (hEq.trans ((S.whitneyPair k).same_image t))
    · have hAC : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint s) : SheetDom ι) ≠
          Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint t) :=
        fun h => hp1 (congrArg Prod.snd (Sum.inl_injective h))
      by_cases hBC : (Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint s) : SheetDom ι) =
          Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint t)
      · have h1 := Sum.inl_injective hBC
        have hd : (S.whitneyPair k).secondDisc = (S.whitneyPair k).firstDisc := congrArg Prod.fst h1
        have hp : (S.whitneyPair k).secondPoint s = (S.whitneyPair k).firstPoint t := congrArg Prod.snd h1
        have hBD : (Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint s) : SheetDom ι) ≠
            Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint t) := by
          rw [hBC]; exact fun h => (S.whitneyPair k).distinct t (Sum.inl_injective h)
        have hAD : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint s) : SheetDom ι) ≠
            Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint t) := by
          intro h
          have hp2 : (S.whitneyPair k).firstPoint s = (S.whitneyPair k).secondPoint t :=
            congrArg Prod.snd (Sum.inl_injective h)
          have hss := (S.whitneyPair k).signed s
          have hst' := (S.whitneyPair k).signed t
          rw [hd] at hss hst'
          rw [hp] at hss
          rw [← hp2] at hst'
          have hswap := manifoldTransverseSign4D_swap P.orient
            (show discCoreMap4D (S.F' (S.whitneyPair k).firstDisc) ((S.whitneyPair k).firstPoint t).1 =
              discCoreMap4D (S.F' (S.whitneyPair k).firstDisc) ((S.whitneyPair k).firstPoint s).1 by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm)
          rw [hss, hst'] at hswap
          cases s <;> cases t <;> simp [signToInt] at hswap hst
        exact S.no_triple _ _ _ hAB hAD hBD ((S.whitneyPair k).same_image s)
          (hEq.trans ((S.whitneyPair k).same_image t))
      · exact S.no_triple _ _ _ hAB hAC hBC ((S.whitneyPair k).same_image s) hEq
  · intro hEq
    have hk : (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s) ∈
        Set.range (S.outerCollar k).collarMap :=
      Set.image_subset_range _ _ (S.whitneyPair_in_collar k s)
    have hl : (S.F' (S.whitneyPair l).firstDisc).core ((S.whitneyPair l).firstPoint t) ∈
        Set.range (S.outerCollar l).collarMap :=
      Set.image_subset_range _ _ (S.whitneyPair_in_collar l t)
    exact Set.disjoint_left.mp (S.outerCollar_pw hkl) hk (hEq ▸ hl)

/-- **Unconditional Enhanced Clean Corner Charts**: for EVERY `S : Stage3CleanDualOutput P δ_3`,
every control radius `δ`, and every `cornerSide : S.κ → Bool`, there exists a
`SwarmW07CleanCornerChart S δ cornerSide`. -/
theorem swarmW07_exists_cleanCornerCharts (S : Stage3CleanDualOutput P δ_3)
    (δ : ControlRadius) (cornerSide : S.κ → Bool) :
    Nonempty (SwarmW07CleanCornerChart S δ cornerSide) := by
  classical
  let pt (k : S.κ) (s : Bool) : M :=
    (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s)
  -- Step 1: Pairwise disjoint open neighborhoods `U k` around `{pt k (cornerSide k)}`,
  -- chosen inside open neighborhoods witnessing local finiteness!
  have hpt_lf : LocallyFinite (fun k : S.κ => ({pt k (cornerSide k)} : Set M)) :=
    S.outerCollar_lf.subset fun k => Set.singleton_subset_iff.mpr
      (Set.image_subset_range _ _ (S.whitneyPair_in_collar k (cornerSide k)))
  have hpt_pw : Pairwise (Disjoint on fun k : S.κ => ({pt k (cornerSide k)} : Set M)) :=
    fun k l hkl => Set.disjoint_singleton.mpr (swarmW07_corners_distinct S fun h => hkl (congrArg Prod.fst h))
  obtain ⟨U_vor, hU_open, hU_sub, hU_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
      (fun k => ({pt k (cornerSide k)} : Set M)) hpt_lf (fun _ => isClosed_singleton)
      (fun _ => Set.singleton_nonempty _) hpt_pw
  -- Step 2: Closed set of all `G'` cores (misses every corner by `S.no_triple`).
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let G_union : Set M := ⋃ i : ι, Set.range (S.G' i).core
  have hG_closed : IsClosed G_union :=
    (S.FG'_lf.subset fun i => (S.G' i).range_core_subset.trans Set.subset_union_right).isClosed_iUnion
      fun i => (isCompact_range (S.G' i).core.continuous).isClosed
  have hpt_not_G (k : S.κ) : pt k (cornerSide k) ∉ G_union := by
    intro hmem
    obtain ⟨i, u, hu⟩ := Set.mem_iUnion.mp hmem
    have hAB : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint (cornerSide k)) : SheetDom ι) ≠
        Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint (cornerSide k)) :=
      fun h => (S.whitneyPair k).distinct (cornerSide k) (Sum.inl_injective h)
    exact S.no_triple _ _ (Sum.inr (i, u) : SheetDom ι) hAB (by simp) (by simp)
      ((S.whitneyPair k).same_image (cornerSide k)) hu.symm
  -- Step 3: For each `k`, closed set of ALL other corners `{pt l t | (l, t) ≠ (k, cornerSide k)}`.
  have hAllCorners_lf : LocallyFinite (fun ks : S.κ × Bool => ({pt ks.1 ks.2} : Set M)) := by
    intro x
    obtain ⟨W, hW, hfin⟩ := S.outerCollar_lf x
    refine ⟨W, hW, (hfin.prod (Set.toFinite (Set.univ : Set Bool))).subset ?_⟩
    rintro ⟨l, t⟩ ⟨y, hy_eq, hyW⟩
    rw [Set.mem_singleton_iff] at hy_eq
    refine ⟨⟨pt l t, Set.image_subset_range _ _ (S.whitneyPair_in_collar l t), hy_eq ▸ hyW⟩, trivial⟩
  let otherCorners (k : S.κ) : Set M :=
    ⋃ (ks : {ks : S.κ × Bool // ks ≠ (k, cornerSide k)}), ({pt ks.1.1 ks.1.2} : Set M)
  have hOther_closed (k : S.κ) : IsClosed (otherCorners k) :=
    (hAllCorners_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ => isClosed_singleton
  have hpt_not_other (k : S.κ) : pt k (cornerSide k) ∉ otherCorners k := by
    intro hmem
    obtain ⟨⟨⟨l, t⟩, hne⟩, heq⟩ := Set.mem_iUnion.mp hmem
    exact swarmW07_corners_distinct S hne (Set.mem_singleton_iff.mp heq).symm
  -- Step 4: Build a clean transverse chart at each `k` with `K_big k := (K ∪ ⋃ ∂) ∪ G_union ∪ otherCorners k ∪ (U_vor k)ᶜ`!
  have hbuild : ∀ k : S.κ, ∃ T : SmoothTransverseChart r δ K
      (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
      (Set.range (S.F' (S.whitneyPair k).secondDisc).core) (pt k (cornerSide k)),
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        T.chart.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
        T.chart.scaledEmbed z ∈ Set.range (S.F' (S.whitneyPair k).firstDisc).core) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
        T.chart.scaledEmbed z ∈ Set.range (S.F' (S.whitneyPair k).secondDisc).core) ∧
      Disjoint T.chart.imgBall ((K ∪ ⋃ j, Set.range (P.boundary j).map) ∪ G_union ∪ otherCorners k ∪ (U_vor k)ᶜ) := by
    intro k
    have hopen := swarmW03_pair_points_open S k (cornerSide k)
    have hEq : discCoreMap4D (S.F' (S.whitneyPair k).firstDisc) ((S.whitneyPair k).firstPoint (cornerSide k)).1 =
        discCoreMap4D (S.F' (S.whitneyPair k).secondDisc) ((S.whitneyPair k).secondPoint (cornerSide k)).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (S.whitneyPair k).same_image (cornerSide k)
    let K_big : Set M :=
      (K ∪ ⋃ j, Set.range (P.boundary j).map) ∪ G_union ∪ otherCorners k ∪ (U_vor k)ᶜ
    have hKbig_cl : IsClosed K_big :=
      ((P.isClosed_K_union_bdy.union hG_closed).union (hOther_closed k)).union (hU_open k).isClosed_compl
    have hpKbig : pt k (cornerSide k) ∉ K_big := by
      rintro (((hKB | hG) | hO) | hUc)
      · exact swarmW03_core_not_mem_obstacle S _ _ hopen.1 hKB
      · exact hpt_not_G k hG
      · exact hpt_not_other k hO
      · exact hUc (hU_sub k (Set.mem_singleton _))
    obtain ⟨T, hclean, hA4, hB4⟩ := swarmW05_exists_cleanTransverseChart P.continuous_r δ hKbig_cl
      (swarmW03_contMDiff_discCoreMap4D (S.F' (S.whitneyPair k).firstDisc))
      (swarmW03_contMDiff_discCoreMap4D (S.F' (S.whitneyPair k).secondDisc))
      Metric.isOpen_ball Metric.isOpen_ball hopen.1 hopen.2 hEq
      (discCoreMap4D_eq_core _ _) hpKbig (swarmW03_pair_transverse S k (cornerSide k))
      (Obs := stage3WhitneyObstacle P S.F')
      (fun ρ hρ => ⟨_, swarmW05Rest_closed S _ _ _ _ ρ, swarmW05_corner_not_mem_rest S k (cornerSide k) hρ,
        swarmW05_obstacle_subset S _ _ _ _ ρ⟩)
    have hK_sub_Kbig : K ⊆ K_big :=
      Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
    refine ⟨T.monoSheets hK_sub_Kbig
      (swarmW03_discCoreMap4D_image_openD2_subset _)
      (swarmW03_discCoreMap4D_image_openD2_subset _),
      hclean,
      fun z hz hzA => swarmW03_discCoreMap4D_image_openD2_subset _ (hA4 z hz hzA),
      fun z hz hzB => swarmW03_discCoreMap4D_image_openD2_subset _ (hB4 z hz hzB),
      T.chart.disjoint_K⟩
  choose T hclean hA4 hB4 hdisjBig using hbuild
  -- Shrink each `T k`? No! `imgBall ⊆ U_vor k` is ALREADY guaranteed because `imgBall` avoids `(U_vor k)ᶜ`,
  -- AND `T k.imgBall` is locally finite because `U_vor k` is pairwise disjoint (so we can pick `U_vor k`
  -- inside a locally-finite neighborhood — wait: `imgBall ⊆ U_vor k` with `U_vor` pairwise disjoint
  -- does NOT alone imply `LocallyFinite U_vor` unless `U_vor k ⊆ V_lf k` for a locally-finite cover!
  -- Fix: intersect `U_vor k` with `S.outerCollar`'s locally finite envelope via `r`-proximity!).
  -- Wait: `S.outerCollar_lf` + `T k.imgBall_small` gives `LocallyFinite (fun k => (T k).chart.imgBall)`
  -- IMMEDIATELY from `locallyFinite_of_proper_r_proximity`!!
  have hT_sub_U (k : S.κ) : (T k).chart.imgBall ⊆ U_vor k := fun y hy => by
    by_contra hnot
    exact Set.disjoint_left.mp (hdisjBig k) hy (Or.inr hnot)
  have hT_lf : LocallyFinite (fun k : S.κ => (T k).chart.imgBall) := by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hpt_lf ?_
    intro R
    let J : Set HalfLine := {t | t.1 ≤ R}
    have hJ : IsCompact J := by
      have heq : J = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R := by ext t; exact ⟨fun h => ⟨t.2, h⟩, And.right⟩
      rw [heq]; exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    obtain ⟨d, hd⟩ := (hJ.image δ.continuous_toFun).bddAbove
    refine ⟨R + d, fun k y hy hyR => ?_⟩
    refine ⟨pt k (cornerSide k), Set.mem_singleton _, ?_⟩
    have hpt_in : pt k (cornerSide k) ∈ (T k).chart.imgBall := by
      have h0 : (T k).chart.scaledEmbed 0 ∈ (T k).chart.imgBall :=
        (T k).chart.scaledEmbed_subset_imgBall (T k).scale_four.le
          ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩
      rwa [(T k).center_eq] at h0
    have hdist := (T k).imgBall_small y hy (pt k (cornerSide k)) hpt_in
    have hd_le : δ (r y) ≤ d := hd ⟨r y, hyR, rfl⟩
    have habs : (r (pt k (cornerSide k))).1 - (r y).1 ≤ dist (r y) (r (pt k (cornerSide k))) := by
      rw [dist_comm]; exact (le_abs_self _).trans (le_of_eq (Real.dist_eq _ _).symm)
    linarith
  refine ⟨{
    chart := T
    clean := hclean
    planeA := hA4
    planeB := hB4
    avoids_K_bdy := fun k => (hdisjBig k).mono_right
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
    no_other_dp := fun k z hz hz0 i j x y hne hx hy => by
      have hEq : (S.F' i).core x = (S.F' j).core y := hx.trans hy.symm
      obtain ⟨m, t, hmt⟩ := S.whitneyPair_covers i j x y hne hEq
      have hmt_eq : pt m t = (T k).chart.scaledEmbed z := hmt.symm.trans hx
      by_cases hsame : (m, t) = (k, cornerSide k)
      · have hm : m = k := congrArg Prod.fst hsame
        have ht : t = cornerSide k := congrArg Prod.snd hsame
        subst m; subst t
        have h0 : (T k).chart.scaledEmbed 0 = (T k).chart.scaledEmbed z :=
          ((T k).center_eq).trans hmt_eq
        exact hz0 (((T k).chart.scaledEmbed_injOn (T k).scale_four.le
          (Metric.mem_closedBall_self (by norm_num)) hz h0).symm)
      · have hmem_other : (T k).chart.scaledEmbed z ∈ otherCorners k :=
          Set.mem_iUnion.mpr ⟨⟨(m, t), hsame⟩, Set.mem_singleton_iff.mpr hmt_eq.symm⟩
        have hmem_img : (T k).chart.scaledEmbed z ∈ (T k).chart.imgBall :=
          (T k).chart.scaledEmbed_subset_imgBall (T k).scale_four.le ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp (hdisjBig k) hmem_img (Or.inl (Or.inr hmem_other))
    avoids_G := fun k i => (hdisjBig k).mono_right
      (((Set.subset_iUnion (fun i => Set.range (S.G' i).core) i).trans Set.subset_union_right).trans
        (Set.subset_union_left.trans Set.subset_union_left))
    pairwise_disjoint := fun k l hkl => (hU_pw hkl).mono (hT_sub_U k) (hT_sub_U l)
    locally_finite := hT_lf }⟩

end EnhancedCleanCharts

/-! ## Section 4: Immersion-into-2D-Plane Transversality, `meridian_unique_sheet_hit`, `body_transverse`, and Clifford Package -/

section TransversalityAndCliffordPackage

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

private def swarmW07ScaleCLE {c : ℝ} (hc : c ≠ 0) : Euc4 ≃L[ℝ] Euc4 where
  toFun v := c • v
  invFun v := c⁻¹ • v
  left_inv v := inv_smul_smul₀ hc v
  right_inv v := smul_inv_smul₀ hc v
  map_add' u v := smul_add c u v
  map_smul' a v := smul_comm c a v
  continuous_toFun := (continuous_const : Continuous fun _ : Euc4 => c).smul continuous_id
  continuous_invFun := (continuous_const : Continuous fun _ : Euc4 => c⁻¹).smul continuous_id

omit [SecondCountableTopology M] in
/-- **Key Transversality Principle**: If two smooth immersions `f, g : Euc 2 → M` agree at
`f x = g y = C.scaledEmbed z₀` (`z₀ ∈ ball 0 4`), and in the scaled chart coordinates `C.scaledEmbed⁻¹`,
`f` maps a neighborhood of `x` into a 2D subspace `V₁ ≤ Euc4` while `g` maps a neighborhood of `y`
into a complementary 2D subspace `V₂ ≤ Euc4` (`V₁ ⊔ V₂ = ⊤`), then `IsManifoldTransverseAt 4 f g x y`! -/
theorem swarmW07_isManifoldTransverseAt_of_subspaces
    {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {f g : Euc 2 → M} {x y : Euc 2} {z₀ : Euc4} (hz₀ : z₀ ∈ Metric.ball (0 : Euc4) 4)
    (hf_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hg_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g y)
    (hf_eq : f x = C.scaledEmbed z₀) (hg_eq : g y = C.scaledEmbed z₀)
    (hf_inj : Function.Injective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x))
    (hg_inj : Function.Injective (fderiv ℝ (chartAt Euc4 (g y) ∘ g) y))
    (V₁ V₂ : Submodule ℝ Euc4) (hdim1 : Module.finrank ℝ V₁ = 2) (hdim2 : Module.finrank ℝ V₂ = 2)
    (hsup : V₁ ⊔ V₂ = ⊤)
    (hf_sub : ∀ᶠ u in 𝓝 x, ∃ z ∈ Metric.ball (0 : Euc4) 4, f u = C.scaledEmbed z ∧ z - z₀ ∈ V₁)
    (hg_sub : ∀ᶠ v in 𝓝 y, ∃ z ∈ Metric.ball (0 : Euc4) 4, g v = C.scaledEmbed z ∧ z - z₀ ∈ V₂) :
    IsManifoldTransverseAt 4 f g x y := by
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball h4lt.le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hsrc : C.scaledEmbed z₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz₀))))
  -- Chart-invariance of `IsManifoldTransverseAt` via `C.e`!
  rw [isManifoldTransverseAt_iff_chart hf_sm hg_sm C.e_mem_atlas (hf_eq ▸ hsrc) (hg_eq ▸ hsrc)]
  -- Scale+translate `C.e` to `invC` via the bijective affine map `A(w) = C.scale⁻¹ • (w - C.center)`.
  let L_sc : Euc4 ≃L[ℝ] Euc4 := swarmW07ScaleCLE (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center)) (L_sc : Euc4 →L[ℝ] Euc4) w := by
    have h1 : HasFDerivAt (fun t : Euc4 => t - C.center) (ContinuousLinearMap.id ℝ Euc4) w :=
      (hasFDerivAt_id w).sub_const C.center
    have h2 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => by simp [L_sc, swarmW07ScaleCLE]
    rw [← h2]
    exact h1.const_smul C.scale⁻¹
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z₀) :=
    (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
  have hef_diff : DifferentiableAt ℝ (C.e ∘ f) x :=
    (contMDiffAt_iff_contDiffAt.mp ((hf_eq ▸ he_sm).comp x hf_sm)).differentiableAt (by simp)
  have heg_diff : DifferentiableAt ℝ (C.e ∘ g) y :=
    (contMDiffAt_iff_contDiffAt.mp ((hg_eq ▸ he_sm).comp y hg_sm)).differentiableAt (by simp)
  -- Helper: chart-invariance of injectivity of `fderiv`.
  have hchart_inj : ∀ {α : Euc 2 → M} {a : Euc 2},
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α a → α a = C.scaledEmbed z₀ →
      Function.Injective (fderiv ℝ (chartAt Euc4 (α a) ∘ α) a) →
      Function.Injective (fderiv ℝ (invC ∘ α) a) := by
    intro α a hα_sm hα_eq hα_inj
    let c := chartAt Euc4 (α a)
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α a)
    have hc_src : α a ∈ c.source := mem_chart_source Euc4 (α a)
    have he_src : α a ∈ C.e.source := hα_eq ▸ hsrc
    have ht_cd : ContDiffAt ℝ ∞ (c ∘ C.e.symm) (C.e (α a)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e (α a)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_target.mem_nhds (C.e.map_source he_src))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.e.symm (C.e (α a))) := by
        rw [C.e.left_inv he_src]
        exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hc_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have heα_diff : DifferentiableAt ℝ (C.e ∘ α) a :=
      (contMDiffAt_iff_contDiffAt.mp ((hα_eq ▸ he_sm).comp a hα_sm)).differentiableAt (by simp)
    have hev : c ∘ α =ᶠ[𝓝 a] (c ∘ C.e.symm) ∘ (C.e ∘ α) := by
      filter_upwards [hα_sm.continuousAt.preimage_mem_nhds (C.e.open_source.mem_nhds he_src)] with u hu
      change c (α u) = c (C.e.symm (C.e (α u)))
      rw [C.e.left_inv hu]
    have hfd_c : fderiv ℝ (c ∘ α) a =
        (fderiv ℝ (c ∘ C.e.symm) (C.e (α a))).comp (fderiv ℝ (C.e ∘ α) a) := by
      rw [hev.fderiv_eq]
      exact ((ht_cd.differentiableAt (by simp)).hasFDerivAt.comp a heα_diff.hasFDerivAt).fderiv
    have hce_inj : Function.Injective (fderiv ℝ (C.e ∘ α) a) := by
      intro u₁ u₂ hu
      apply hα_inj
      rw [hfd_c]; exact congrArg (fderiv ℝ (c ∘ C.e.symm) (C.e (α a))) hu
    have hfd_inv : fderiv ℝ (invC ∘ α) a = (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ α) a) :=
      ((hA_hfd (C.e (α a))).comp a heα_diff.hasFDerivAt).fderiv
    rw [hfd_inv]
    exact L_sc.injective.comp hce_inj
  -- Helper: if `invC ∘ α` stays in `z₀ + V` near `a`, then `range (fderiv (invC ∘ α) a) = V`!
  have hrange_eq : ∀ {α : Euc 2 → M} {a : Euc 2} {V : Submodule ℝ Euc4},
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α a → α a = C.scaledEmbed z₀ →
      Function.Injective (fderiv ℝ (invC ∘ α) a) → Module.finrank ℝ V = 2 →
      (∀ᶠ u in 𝓝 a, ∃ z ∈ Metric.ball (0 : Euc4) 4, α u = C.scaledEmbed z ∧ z - z₀ ∈ V) →
      LinearMap.range (fderiv ℝ (invC ∘ α) a).toLinearMap = V := by
    intro α a V hα_sm hα_eq hinj hdimV hsub
    have hinv_diff : DifferentiableAt ℝ (invC ∘ α) a := by
      have heα_diff : DifferentiableAt ℝ (C.e ∘ α) a :=
        (contMDiffAt_iff_contDiffAt.mp ((hα_eq ▸ he_sm).comp a hα_sm)).differentiableAt (by simp)
      exact ((hA_hfd (C.e (α a))).comp a heα_diff.hasFDerivAt).differentiableAt
    have hle : LinearMap.range (fderiv ℝ (invC ∘ α) a).toLinearMap ≤ V := by
      rintro _ ⟨v, rfl⟩
      -- Show `∀ φ : StrongDual ℝ Euc4, (∀ w ∈ V, φ w = 0) → φ (fderiv (invC ∘ α) a v) = 0`,
      -- or directly via the closedness of `V` and the limit `(invC (α (a + t v)) - z₀) / t → fderiv v`!
      have hV_cl : IsClosed (V : Set Euc4) := Submodule.closed_of_finiteDimensional V
      have hline : HasDerivAt (fun t : ℝ => invC (α (a + t • v))) (fderiv ℝ (invC ∘ α) a v) 0 := by
        have hg : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
        have h0 : a + (0 : ℝ) • v = a := by simp
        have hd0 : HasFDerivAt (invC ∘ α) (fderiv ℝ (invC ∘ α) a) (a + (0 : ℝ) • v) := by
          rw [h0]; exact hinv_diff.hasFDerivAt
        exact hd0.comp_hasDerivAt 0 hg
      have hslope := hline.tendsto_slope_zero
      have h0val : invC (α (a + (0 : ℝ) • v)) = z₀ := by
        simp [hα_eq, hinv_left z₀ hz₀]
      have hev_V : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t⁻¹ • (invC (α (a + t • v)) - z₀) ∈ (V : Set Euc4) := by
        have hcont_l : ContinuousAt (fun t : ℝ => a + t • v) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hmem_l : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
            ∃ z ∈ Metric.ball (0 : Euc4) 4, α (a + t • v) = C.scaledEmbed z ∧ z - z₀ ∈ V :=
          hcont_l.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hsub)
        filter_upwards [nhdsWithin_le_nhds hmem_l] with t ⟨z, hz4, hαz, hzV⟩
        rw [hαz, hinv_left z hz4]
        exact V.smul_mem t⁻¹ hzV
      rw [h0val] at hslope
      simp only [zero_add] at hslope
      exact hV_cl.mem_of_tendsto hslope hev_V
    have hfin_range : Module.finrank ℝ (LinearMap.range (fderiv ℝ (invC ∘ α) a).toLinearMap) = 2 := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_range, hdimV])
  have hf_inv_inj := hchart_inj hf_sm hf_eq hf_inj
  have hg_inv_inj := hchart_inj hg_sm hg_eq hg_inj
  have hf_rng := hrange_eq hf_sm hf_eq hf_inv_inj hdim1 hf_sub
  have hg_rng := hrange_eq hg_sm hg_eq hg_inv_inj hdim2 hg_sub
  -- Map back from `invC` to `C.e` via `L_sc.symm`!
  have hfd_f : fderiv ℝ (invC ∘ f) x = (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ f) x) :=
    ((hA_hfd (C.e (f x))).comp x hef_diff.hasFDerivAt).fderiv
  have hfd_g : fderiv ℝ (invC ∘ g) y = (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ g) y) :=
    ((hA_hfd (C.e (g y))).comp y heg_diff.hasFDerivAt).fderiv
  intro _
  have hmap_top : Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ f) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ g) y).toLinearMap) = ⊤ := by
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
    change LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ f) x)).toLinearMap ⊔
      LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ g) y)).toLinearMap = ⊤
    rw [← hfd_f, ← hfd_g, hf_rng, hg_rng, hsup]
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : (L_sc : Euc4 →ₗ[ℝ] Euc4) w ∈ Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ f) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ g) y).toLinearMap) := by
    rw [hmap_top]; trivial
  obtain ⟨u, hu, huw⟩ := hw
  exact (L_sc.injective huw) ▸ hu

private def swarmW07Subspace02 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 1 = 0 ∧ z 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private def swarmW07Subspace13 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 0 = 0 ∧ z 2 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private def swarmW07PlaneASubmodule : Submodule ℝ Euc4 where
  carrier := PlaneA
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private def swarmW07PlaneBSubmodule : Submodule ℝ Euc4 where
  carrier := PlaneB
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma swarmW07_finrank_subspace02 : Module.finrank ℝ swarmW07Subspace02 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW07Subspace02 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 2]
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW07_finrank_subspace13 : Module.finrank ℝ swarmW07Subspace13 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW07Subspace13 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![0, u 0, 0, u 1], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 1, z.1 3]
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW07_finrank_planeA : Module.finrank ℝ swarmW07PlaneASubmodule = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW07PlaneASubmodule := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, u 1, 0, 0], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 1]
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW07_finrank_planeB : Module.finrank ℝ swarmW07PlaneBSubmodule = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW07PlaneBSubmodule := {
    toFun := fun u => ⟨WithLp.toLp 2 ![0, 0, u 0, u 1], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 2, z.1 3]
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW07_sup_02_13 : swarmW07Subspace02 ⊔ swarmW07Subspace13 = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hdec : z = (WithLp.toLp 2 ![z 0, 0, z 2, 0] : Euc4) + WithLp.toLp 2 ![0, z 1, 0, z 3] := by
    ext i; fin_cases i <;> simp
  rw [hdec]
  exact Submodule.add_mem_sup (show (WithLp.toLp 2 ![z 0, 0, z 2, 0] : Euc4) ∈ swarmW07Subspace02 from ⟨rfl, rfl⟩)
    (show (WithLp.toLp 2 ![0, z 1, 0, z 3] : Euc4) ∈ swarmW07Subspace13 from ⟨rfl, rfl⟩)

private lemma swarmW07_sup_planeA_planeB : swarmW07PlaneASubmodule ⊔ swarmW07PlaneBSubmodule = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hdec : z = (WithLp.toLp 2 ![z 0, z 1, 0, 0] : Euc4) + WithLp.toLp 2 ![0, 0, z 2, z 3] := by
    ext i; fin_cases i <;> simp
  rw [hdec]
  exact Submodule.add_mem_sup (show (WithLp.toLp 2 ![z 0, z 1, 0, 0] : Euc4) ∈ swarmW07PlaneASubmodule from ⟨rfl, rfl⟩)
    (show (WithLp.toLp 2 ![0, 0, z 2, z 3] : Euc4) ∈ swarmW07PlaneBSubmodule from ⟨rfl, rfl⟩)

omit [SecondCountableTopology M] in
private lemma swarmW07_discCoreMap_inj_fderiv
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x : ClosedD2) :
    Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1) := by
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  have hcomp : chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D =
      (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) ∘ emb := rfl
  have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _ D.contMDiff_extMap.contMDiffAt
  have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1 =
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)).comp emb := by
    rw [hcomp]
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp x.1 emb.hasFDerivAt).fderiv
  rw [hfd]
  have hemb_inj : Function.Injective emb := fun u v huv => by
    have := congrArg (fun z => (euc4ToEuc2Prod z).1) huv
    simpa [emb, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  exact (hbij p).1.comp hemb_inj

/-- **Unconditional `meridian_unique_sheet_hit`** for the lifted A-meridian on ANY
`SwarmW07CleanCornerChart` (both uniqueness AND `IsManifoldTransverseAt 4`)! -/
theorem swarmW07_meridianA_unique_sheet_hit
    {S : Stage3CleanDualOutput P δ_3} {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ) :
    let L := CC.cliffordModel k
    let i := (S.whitneyPair k).secondDisc
    ∃ x y : ClosedD2, L.meridianA.core x = (S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D L.meridianA) (discCoreMap4D (S.F' i)) x.1 y.1 ∧
      ∀ l u v, L.meridianA.core u = (S.F' l).core v → l = i ∧ u = x ∧ v = y := by
  intro L i
  let C := (CC.chart k).chart
  have hR := (CC.chart k).scale_four
  let x₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := euc2ProdToEuc4 (0, swarmMeridianNormalA)
  have hz₀_core : swarmModelMeridianA.core x₀ = z₀ := by
    rw [swarmModelMeridianA_core_apply]; simp [x₀, z₀, swarmDiskShift2D]
  have hz₀_ball2 : z₀ ∈ Metric.ball (0 : Euc4) 2 := by
    rw [← hz₀_core]; exact swarmModelMeridianA_framing_subset_ball2 ⟨(x₀, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz₀_ball2
  have hz₀_cl4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_ball4
  have hz₀_PB : z₀ ∈ PlaneB := ⟨rfl, rfl⟩
  have hz₀_ne0 : z₀ ≠ 0 := by
    intro h0
    have hpos := (swarmModelMeridianA_framing_pos (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)).1
    change (swarmModelMeridianA.core x₀) 2 > 0 at hpos
    rw [hz₀_core, h0] at hpos; simp at hpos
  obtain ⟨y₀, hy₀⟩ := CC.planeB k z₀ hz₀_cl4 hz₀_PB
  have hhit_eq : L.meridianA.core x₀ = (S.F' i).core y₀ := by
    change C.scaledEmbed (swarmModelMeridianA.core x₀) = (S.F' i).core y₀
    rw [hz₀_core, hy₀]
  -- Uniqueness:
  have huniq : ∀ l u v, L.meridianA.core u = (S.F' l).core v → l = i ∧ u = x₀ ∧ v = y₀ := by
    intro l u v hEq
    have hu_ball2 : swarmModelMeridianA.core u ∈ Metric.ball (0 : Euc4) 2 :=
      swarmModelMeridianA_framing_subset_ball2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    have hu_cl4 : swarmModelMeridianA.core u ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hu_ball2)
    have hobs : C.scaledEmbed (swarmModelMeridianA.core u) ∈ stage3WhitneyObstacle P S.F' := by
      change L.meridianA.core u ∈ _; rw [hEq]; exact Or.inr (Set.mem_iUnion.mpr ⟨l, v, rfl⟩)
    have hP := CC.clean k _ hu_cl4 hobs
    have hu0 : (u : Euc 2) = 0 :=
      (swarmModelMeridianA_framing_mem_planes_iff (u, ⟨0, mem_closedBall_self zero_le_one⟩)).mp hP
    have hux : u = x₀ := Subtype.ext hu0
    subst hux
    have hl_eq : (l, v) = (i, y₀) := by
      by_contra hne
      exact CC.no_other_dp k z₀ hz₀_cl4 hz₀_ne0 l i v y₀ hne (hEq.symm.trans (by
        change C.scaledEmbed (swarmModelMeridianA.core x₀) = _; rw [hz₀_core])) hy₀
    exact ⟨congrArg Prod.fst hl_eq, rfl, congrArg Prod.snd hl_eq⟩
  -- Transversality via `swarmW07_isManifoldTransverseAt_of_subspaces`:
  have hy₀_open : (y₀ : Euc 2) ∈ OpenD2 := by
    by_contra hnot
    have hb := swarmW03_core_mem_boundary_of_not_open (S.F' i) y₀ hnot
    have himg : (S.F' i).core y₀ ∈ C.imgBall := by
      rw [hy₀]; exact C.scaledEmbed_subset_imgBall hR.le ⟨z₀, hz₀_cl4, rfl⟩
    exact Set.disjoint_left.mp (CC.avoids_K_bdy k) himg (Or.inr (Set.mem_iUnion.mpr ⟨i, hb⟩))
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D L.meridianA) (discCoreMap4D (S.F' i)) x₀.1 y₀.1 := by
    refine swarmW07_isManifoldTransverseAt_of_subspaces hR hz₀_ball4
      (swarmW03_contMDiff_discCoreMap4D L.meridianA).contMDiffAt
      (swarmW03_contMDiff_discCoreMap4D (S.F' i)).contMDiffAt
      (by rw [discCoreMap4D_eq_core]; change C.scaledEmbed (swarmModelMeridianA.core x₀) = _; rw [hz₀_core])
      (by rw [discCoreMap4D_eq_core, hy₀])
      (swarmW07_discCoreMap_inj_fderiv L.meridianA (swarmLift_meridianA_bij_fderiv C hR _ _ _) x₀)
      (swarmW07_discCoreMap_inj_fderiv (S.F' i) (S.F'_bij i) y₀)
      swarmW07PlaneASubmodule swarmW07PlaneBSubmodule
      swarmW07_finrank_planeA swarmW07_finrank_planeB swarmW07_sup_planeA_planeB ?_ ?_
    · -- `discCoreMap4D L.meridianA` maps `‖u‖ < 1/2` into `z₀ + PlaneA`!
      filter_upwards [Metric.isOpen_ball.mem_nhds (show x₀.1 ∈ Metric.ball (0 : Euc 2) (1 / 2) by
        simp [x₀])] with u hu
      have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
      have hu_eq : discCoreMap4D L.meridianA u = C.scaledEmbed (swarmModelMeridianA.core ⟨u, hu1⟩) :=
        discCoreMap4D_eq_core L.meridianA ⟨u, hu1⟩
      refine ⟨swarmModelMeridianA.core ⟨u, hu1⟩,
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨(⟨u, hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩),
        hu_eq, ?_⟩
      change (swarmModelMeridianA.core ⟨u, hu1⟩ - z₀) 2 = 0 ∧ (swarmModelMeridianA.core ⟨u, hu1⟩ - z₀) 3 = 0
      rw [swarmModelMeridianA_core_apply]
      simp [z₀, euc2ProdToEuc4]
    · -- `discCoreMap4D (S.F' i)` maps a neighborhood of `y₀.1` into `z₀ + PlaneB`!
      have hopen_img : IsOpen (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ 0 < z 2}) := by
        have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
        exact C.scaledEmbed_isOpen_of_subset_ball
          (Metric.isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous))
          (Set.inter_subset_left.trans (Metric.ball_subset_ball h4lt.le))
      have hz₀_2pos : 0 < z₀ 2 := by
        have hpos := (swarmModelMeridianA_framing_pos (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)).1
        change (swarmModelMeridianA.core x₀) 2 > 0 at hpos; rwa [hz₀_core] at hpos
      have hy₀_mem : discCoreMap4D (S.F' i) y₀.1 ∈
          C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ 0 < z 2} := by
        rw [discCoreMap4D_eq_core, hy₀]; exact ⟨z₀, ⟨hz₀_ball4, hz₀_2pos⟩, rfl⟩
      have hnhds := ((swarmW03_contMDiff_discCoreMap4D (S.F' i)).continuous.continuousAt.preimage_mem_nhds
        (hopen_img.mem_nhds hy₀_mem))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy₀_open) hnhds] with v ⟨hv_open, z, ⟨hz4, hz2⟩, hvz⟩
      have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv_open
      have hobs : C.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' := by
        rw [hvz, discCoreMap4D_eq_core (S.F' i) ⟨v, hv_cl⟩]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨v, hv_cl⟩, rfl⟩)
      have hzP := CC.clean k z (Metric.ball_subset_closedBall hz4) hobs
      have hzPB : z ∈ PlaneB := hzP.resolve_left fun hA => by linarith [hA.1, hz2]
      refine ⟨z, hz4, hvz.symm, ?_⟩
      change (z - z₀) 0 = 0 ∧ (z - z₀) 1 = 0
      simp [hzPB.1, hzPB.2, hz₀_PB.1, hz₀_PB.2]
  exact ⟨x₀, y₀, hhit_eq, htr, huniq⟩

/-- **Unconditional `meridian_unique_sheet_hit`** for the lifted B-meridian on ANY
`SwarmW07CleanCornerChart` (both uniqueness AND `IsManifoldTransverseAt 4`)! -/
theorem swarmW07_meridianB_unique_sheet_hit
    {S : Stage3CleanDualOutput P δ_3} {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ) :
    let L := CC.cliffordModel k
    let i := (S.whitneyPair k).firstDisc
    ∃ x y : ClosedD2, L.meridianB.core x = (S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D L.meridianB) (discCoreMap4D (S.F' i)) x.1 y.1 ∧
      ∀ l u v, L.meridianB.core u = (S.F' l).core v → l = i ∧ u = x ∧ v = y := by
  intro L i
  let C := (CC.chart k).chart
  have hR := (CC.chart k).scale_four
  let x₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := euc2ProdToEuc4 (swarmMeridianNormalB, 0)
  have hz₀_core : swarmModelMeridianB.core x₀ = z₀ := by
    rw [swarmModelMeridianB_core_apply]; simp [x₀, z₀, swarmDiskShift2D]
  have hz₀_ball2 : z₀ ∈ Metric.ball (0 : Euc4) 2 := by
    rw [← hz₀_core]; exact swarmModelMeridianB_framing_subset_ball2 ⟨(x₀, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz₀_ball2
  have hz₀_cl4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_ball4
  have hz₀_PA : z₀ ∈ PlaneA := ⟨rfl, rfl⟩
  have hz₀_ne0 : z₀ ≠ 0 := by
    intro h0
    have hpos := (swarmModelMeridianB_framing_pos (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)).1
    change (swarmModelMeridianB.core x₀) 0 > 0 at hpos
    rw [hz₀_core, h0] at hpos; simp at hpos
  obtain ⟨y₀, hy₀⟩ := CC.planeA k z₀ hz₀_cl4 hz₀_PA
  have hhit_eq : L.meridianB.core x₀ = (S.F' i).core y₀ := by
    change C.scaledEmbed (swarmModelMeridianB.core x₀) = (S.F' i).core y₀
    rw [hz₀_core, hy₀]
  have huniq : ∀ l u v, L.meridianB.core u = (S.F' l).core v → l = i ∧ u = x₀ ∧ v = y₀ := by
    intro l u v hEq
    have hu_ball2 : swarmModelMeridianB.core u ∈ Metric.ball (0 : Euc4) 2 :=
      swarmModelMeridianB_framing_subset_ball2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    have hu_cl4 : swarmModelMeridianB.core u ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hu_ball2)
    have hobs : C.scaledEmbed (swarmModelMeridianB.core u) ∈ stage3WhitneyObstacle P S.F' := by
      change L.meridianB.core u ∈ _; rw [hEq]; exact Or.inr (Set.mem_iUnion.mpr ⟨l, v, rfl⟩)
    have hP := CC.clean k _ hu_cl4 hobs
    have hu0 : (u : Euc 2) = 0 :=
      (swarmModelMeridianB_framing_mem_planes_iff (u, ⟨0, mem_closedBall_self zero_le_one⟩)).mp hP
    have hux : u = x₀ := Subtype.ext hu0
    subst hux
    have hl_eq : (l, v) = (i, y₀) := by
      by_contra hne
      exact CC.no_other_dp k z₀ hz₀_cl4 hz₀_ne0 l i v y₀ hne (hEq.symm.trans (by
        change C.scaledEmbed (swarmModelMeridianB.core x₀) = _; rw [hz₀_core])) hy₀
    exact ⟨congrArg Prod.fst hl_eq, rfl, congrArg Prod.snd hl_eq⟩
  have hy₀_open : (y₀ : Euc 2) ∈ OpenD2 := by
    by_contra hnot
    have hb := swarmW03_core_mem_boundary_of_not_open (S.F' i) y₀ hnot
    have himg : (S.F' i).core y₀ ∈ C.imgBall := by
      rw [hy₀]; exact C.scaledEmbed_subset_imgBall hR.le ⟨z₀, hz₀_cl4, rfl⟩
    exact Set.disjoint_left.mp (CC.avoids_K_bdy k) himg (Or.inr (Set.mem_iUnion.mpr ⟨i, hb⟩))
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D L.meridianB) (discCoreMap4D (S.F' i)) x₀.1 y₀.1 := by
    refine swarmW07_isManifoldTransverseAt_of_subspaces hR hz₀_ball4
      (swarmW03_contMDiff_discCoreMap4D L.meridianB).contMDiffAt
      (swarmW03_contMDiff_discCoreMap4D (S.F' i)).contMDiffAt
      (by rw [discCoreMap4D_eq_core]; change C.scaledEmbed (swarmModelMeridianB.core x₀) = _; rw [hz₀_core])
      (by rw [discCoreMap4D_eq_core, hy₀])
      (swarmW07_discCoreMap_inj_fderiv L.meridianB (swarmLift_meridianB_bij_fderiv C hR _ _ _) x₀)
      (swarmW07_discCoreMap_inj_fderiv (S.F' i) (S.F'_bij i) y₀)
      swarmW07PlaneBSubmodule swarmW07PlaneASubmodule
      swarmW07_finrank_planeB swarmW07_finrank_planeA
      (by rw [sup_comm]; exact swarmW07_sup_planeA_planeB) ?_ ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds (show x₀.1 ∈ Metric.ball (0 : Euc 2) (1 / 2) by
        simp [x₀])] with u hu
      have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
      have hu_eq : discCoreMap4D L.meridianB u = C.scaledEmbed (swarmModelMeridianB.core ⟨u, hu1⟩) :=
        discCoreMap4D_eq_core L.meridianB ⟨u, hu1⟩
      refine ⟨swarmModelMeridianB.core ⟨u, hu1⟩,
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨(⟨u, hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩),
        hu_eq, ?_⟩
      change (swarmModelMeridianB.core ⟨u, hu1⟩ - z₀) 0 = 0 ∧ (swarmModelMeridianB.core ⟨u, hu1⟩ - z₀) 1 = 0
      rw [swarmModelMeridianB_core_apply]
      simp [z₀, euc2ProdToEuc4]
    · have hopen_img : IsOpen (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ 0 < z 0}) := by
        have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
        exact C.scaledEmbed_isOpen_of_subset_ball
          (Metric.isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous))
          (Set.inter_subset_left.trans (Metric.ball_subset_ball h4lt.le))
      have hz₀_0pos : 0 < z₀ 0 := by
        have hpos := (swarmModelMeridianB_framing_pos (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)).1
        change (swarmModelMeridianB.core x₀) 0 > 0 at hpos; rwa [hz₀_core] at hpos
      have hy₀_mem : discCoreMap4D (S.F' i) y₀.1 ∈
          C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ 0 < z 0} := by
        rw [discCoreMap4D_eq_core, hy₀]; exact ⟨z₀, ⟨hz₀_ball4, hz₀_0pos⟩, rfl⟩
      have hnhds := ((swarmW03_contMDiff_discCoreMap4D (S.F' i)).continuous.continuousAt.preimage_mem_nhds
        (hopen_img.mem_nhds hy₀_mem))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy₀_open) hnhds] with v ⟨hv_open, z, ⟨hz4, hz0⟩, hvz⟩
      have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv_open
      have hobs : C.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' := by
        rw [hvz, discCoreMap4D_eq_core (S.F' i) ⟨v, hv_cl⟩]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨v, hv_cl⟩, rfl⟩)
      have hzP := CC.clean k z (Metric.ball_subset_closedBall hz4) hobs
      have hzPA : z ∈ PlaneA := hzP.resolve_right fun hB => by linarith [hB.1, hz0]
      refine ⟨z, hz4, hvz.symm, ?_⟩
      change (z - z₀) 2 = 0 ∧ (z - z₀) 3 = 0
      simp [hzPA.1, hzPA.2, hz₀_PA.1, hz₀_PA.2]
  exact ⟨x₀, y₀, hhit_eq, htr, huniq⟩

/-- **`body_transverse` from Quarter Normal Form + `S.whitney_bij_fderiv`**:
no separate derivative hypothesis is needed! -/
theorem swarmW07_body_transverse_of_quarterNormalForm
    (S : Stage3CleanDualOutput P δ_3) {K' : Set M} (C : SmoothChart4D M K')
    (hR : 4 * C.scale < C.radius) (k : S.κ)
    (hQNF : Set.range (S.whitney k).core ∩ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
    (hq_not_bdy : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∉ Set.range (S.b_W k).map) :
    ∃ x : ClosedD2, (S.whitney k).core x = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 := by
  let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hz₀_Q : z₀ ∈ DiffTop.ModelWhitneyQuarter := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z₀, DiffTop.cliffordParam]
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [z₀, DiffTop.cliffordParam]; norm_num
    nlinarith [norm_nonneg z₀]
  have hz₀_cl4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_ball4
  have hmem : C.scaledEmbed z₀ ∈ Set.range (S.whitney k).core ∩
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [hQNF]; exact ⟨z₀, ⟨hz₀_Q, hz₀_cl4⟩, rfl⟩
  obtain ⟨x, hx⟩ := hmem.1
  have hx_open : (x : Euc 2) ∈ OpenD2 := by
    by_contra hnot
    exact hq_not_bdy (hx ▸ swarmW03_core_mem_boundary_of_not_open (S.whitney k) x hnot)
  -- Direct `IsManifoldTransverseAt` via `C.e` using `swarmW07_isManifoldTransverseAt_of_subspaces`?
  -- Wait: `cliffordParam 1 (u 0, u 1)` is curved (not flat in `Subspace13`), so we directly compare
  -- `range D(invC ∘ W)` (`= Subspace02`) with `range D(cliffordParam 1)(0)` (`= Subspace13`)!
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball h4lt.le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hsrc : C.scaledEmbed z₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz₀_ball4))))
  let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hEq : γ = fun u : Euc 2 => WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
      funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
    rw [hEq]
    have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp h0
    · exact Real.contDiff_sin.comp h0
    · exact Real.contDiff_cos.comp h1
    · exact Real.contDiff_sin.comp h1
  have hγ0 : γ 0 = z₀ := rfl
  have hC_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on
  have hCγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ γ) 0 :=
    (hC_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (hγ0 ▸ hz₀_ball4))).comp 0 hγ_cd.contMDiff.contMDiffAt
  have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S.whitney k)) x.1 :=
    (swarmW03_contMDiff_discCoreMap4D (S.whitney k)).contMDiffAt
  have hW_eq : discCoreMap4D (S.whitney k) x.1 = C.scaledEmbed z₀ := (discCoreMap4D_eq_core _ x).trans hx
  -- Compute `range (fderiv (invC ∘ C.scaledEmbed ∘ γ) 0) = Subspace13` and `range (fderiv (invC ∘ W) x.1) = Subspace02`!
  refine ⟨x, hx, ?_⟩
  change IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k)) (C.scaledEmbed ∘ γ) x.1 0
  rw [isManifoldTransverseAt_iff_chart hW_sm hCγ_sm C.e_mem_atlas (hW_eq ▸ hsrc) (by simpa [hγ0] using hsrc)]
  let L_sc : Euc4 ≃L[ℝ] Euc4 := swarmW07ScaleCLE (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center)) (L_sc : Euc4 →L[ℝ] Euc4) w := by
    have h2 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => by simp [L_sc, swarmW07ScaleCLE]
    rw [← h2]
    exact ((hasFDerivAt_id w).sub_const C.center).const_smul C.scale⁻¹
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z₀) :=
    (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
  have heW_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1 :=
    (contMDiffAt_iff_contDiffAt.mp ((hW_eq ▸ he_sm).comp x.1 hW_sm)).differentiableAt (by simp)
  have heγ_diff : DifferentiableAt ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0 := by
    have he_sm' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e ((C.scaledEmbed ∘ γ) 0) := by
      simpa [hγ0] using he_sm
    exact (contMDiffAt_iff_contDiffAt.mp (he_sm'.comp 0 hCγ_sm)).differentiableAt (by simp)
  -- First: `invC ∘ (C.scaledEmbed ∘ γ) =ᶠ[𝓝 0] γ` and `range (fderiv γ 0) = Subspace13`.
  have hev_γ : invC ∘ (C.scaledEmbed ∘ γ) =ᶠ[𝓝 (0 : Euc 2)] γ := by
    filter_upwards [(Metric.isOpen_ball.preimage hγ_cd.continuous).mem_nhds (hγ0 ▸ hz₀_ball4)] with u hu
    exact hinv_left (γ u) hu
  have hγ_e0 : fderiv ℝ γ 0 (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
    apply swarmW07_fderiv_single_of_hasDerivAt (hγ_cd.differentiable (by simp) 0) 0
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 0) = Real.cos := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 0) 0 0
      rw [hEq]; simpa using Real.hasDerivAt_cos 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 1) = Real.sin := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 1) 1 0
      rw [hEq]; simpa using Real.hasDerivAt_sin 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 2) = fun _ => 1 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 2) 0 0
      rw [hEq]; exact hasDerivAt_const 0 1
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 3) = fun _ => 0 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 3) 0 0
      rw [hEq]; exact hasDerivAt_const 0 0
  have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
    apply swarmW07_fderiv_single_of_hasDerivAt (hγ_cd.differentiable (by simp) 0) 1
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 0) = fun _ => 1 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 0) 0 0
      rw [hEq]; exact hasDerivAt_const 0 1
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 1) = fun _ => 0 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 1) 0 0
      rw [hEq]; exact hasDerivAt_const 0 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 2) = Real.cos := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 2) 0 0
      rw [hEq]; simpa using Real.hasDerivAt_cos 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 3) = Real.sin := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 3) 1 0
      rw [hEq]; simpa using Real.hasDerivAt_sin 0
  have hγ_rng : LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap = swarmW07Subspace13 := by
    rw [hev_γ.fderiv_eq]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv, map_add, map_smul, map_smul]
      change (v 0 • fderiv ℝ γ 0 (EuclideanSpace.single 0 1) +
        v 1 • fderiv ℝ γ 0 (EuclideanSpace.single 1 1)) ∈ swarmW07Subspace13
      rw [hγ_e0, hγ_e1]
      exact ⟨by simp, by simp⟩
    · intro w hw
      refine ⟨WithLp.toLp 2 ![w 1, w 3], ?_⟩
      have hv : (WithLp.toLp 2 ![w 1, w 3] : Euc 2) =
          w 1 • EuclideanSpace.single 0 1 + w 3 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1, w 3]) = w
      rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]
      ext i; fin_cases i <;> simp [hw.1, hw.2]
  -- Second: `range (fderiv (invC ∘ W) x.1) = Subspace02`.
  have hW_inv_inj : Function.Injective (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1) := by
    have hinj_c := swarmW07_discCoreMap_inj_fderiv (S.whitney k) (S.whitney_bij_fderiv k) x
    let c := chartAt Euc4 (discCoreMap4D (S.whitney k) x.1)
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (discCoreMap4D (S.whitney k) x.1)
    have hc_src : discCoreMap4D (S.whitney k) x.1 ∈ c.source := mem_chart_source Euc4 _
    have he_src : discCoreMap4D (S.whitney k) x.1 ∈ C.e.source := hW_eq ▸ hsrc
    have ht_cd : ContDiffAt ℝ ∞ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_target.mem_nhds (C.e.map_source he_src))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1))) := by
        rw [C.e.left_inv he_src]
        exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hc_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hev : c ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
        (c ∘ C.e.symm) ∘ (C.e ∘ discCoreMap4D (S.whitney k)) := by
      filter_upwards [hW_sm.continuousAt.preimage_mem_nhds (C.e.open_source.mem_nhds he_src)] with u hu
      change c (discCoreMap4D (S.whitney k) u) = c (C.e.symm (C.e (discCoreMap4D (S.whitney k) u)))
      rw [C.e.left_inv hu]
    have hfd_c : fderiv ℝ (c ∘ discCoreMap4D (S.whitney k)) x.1 =
        (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))).comp
          (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      rw [hev.fderiv_eq]
      exact ((ht_cd.differentiableAt (by simp)).hasFDerivAt.comp x.1 heW_diff.hasFDerivAt).fderiv
    have hce_inj : Function.Injective (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      intro u₁ u₂ hu; apply hinj_c; rw [hfd_c]
      exact congrArg (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))) hu
    have hfd_inv : fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 =
        (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
    rw [hfd_inv]; exact L_sc.injective.comp hce_inj
  have hW_rng : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap =
      swarmW07Subspace02 := by
    have hinv_diff : DifferentiableAt ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).differentiableAt
    have hopen_B4 : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
      C.scaledEmbed_isOpen_of_subset_ball Metric.isOpen_ball hB4_sub
    have hW_sub : ∀ᶠ u in 𝓝 x.1, ∃ z ∈ Metric.ball (0 : Euc4) 4,
        discCoreMap4D (S.whitney k) u = C.scaledEmbed z ∧ z - z₀ ∈ swarmW07Subspace02 := by
      have hnhds := hW_sm.continuousAt.preimage_mem_nhds
        (hopen_B4.mem_nhds (hW_eq ▸ ⟨z₀, hz₀_ball4, rfl⟩))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_open) hnhds] with u ⟨hu_open, z, hz4, huz⟩
      have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu_open
      have hmemQ : C.scaledEmbed z ∈ Set.range (S.whitney k).core ∩
          C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        refine ⟨⟨⟨u, hu_cl⟩, (discCoreMap4D_eq_core _ ⟨u, hu_cl⟩).symm.trans huz.symm⟩,
          ⟨z, Metric.ball_subset_closedBall hz4, rfl⟩⟩
      rw [hQNF] at hmemQ
      obtain ⟨w, ⟨hwQ, hw4⟩, hwz⟩ := hmemQ
      have hzw : z = w := C.scaledEmbed_injOn hR.le (Metric.ball_subset_closedBall hz4) hw4 hwz.symm
      rw [hzw] at hz4 huz
      refine ⟨w, hz4, huz.symm, ?_⟩
      change (w - z₀) 1 = 0 ∧ (w - z₀) 3 = 0
      simp [hwQ.2.1, hwQ.2.2.2, hz₀_Q.2.1, hz₀_Q.2.2.2]
    have hle : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ≤
        swarmW07Subspace02 := by
      rintro _ ⟨v, rfl⟩
      have hV_cl : IsClosed (swarmW07Subspace02 : Set Euc4) :=
        Submodule.closed_of_finiteDimensional swarmW07Subspace02
      have hline : HasDerivAt (fun t : ℝ => invC (discCoreMap4D (S.whitney k) (x.1 + t • v)))
          (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 v) 0 := by
        have hg : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
        have h0 : x.1 + (0 : ℝ) • v = x.1 := by simp
        have hd0 : HasFDerivAt (invC ∘ discCoreMap4D (S.whitney k))
            (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1) (x.1 + (0 : ℝ) • v) := by
          rw [h0]; exact hinv_diff.hasFDerivAt
        exact hd0.comp_hasDerivAt 0 hg
      have hslope := hline.tendsto_slope_zero
      have h0val : invC (discCoreMap4D (S.whitney k) (x.1 + (0 : ℝ) • v)) = z₀ := by
        simp [hW_eq, hinv_left z₀ hz₀_ball4]
      have hev_V : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
          t⁻¹ • (invC (discCoreMap4D (S.whitney k) (x.1 + t • v)) - z₀) ∈ (swarmW07Subspace02 : Set Euc4) := by
        have hcont_l : ContinuousAt (fun t : ℝ => x.1 + t • v) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hmem_l : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
            ∃ z ∈ Metric.ball (0 : Euc4) 4, discCoreMap4D (S.whitney k) (x.1 + t • v) = C.scaledEmbed z ∧
              z - z₀ ∈ swarmW07Subspace02 :=
          hcont_l.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hW_sub)
        filter_upwards [nhdsWithin_le_nhds hmem_l] with t ⟨z, hz4, hWz, hzV⟩
        rw [hWz, hinv_left z hz4]
        exact swarmW07Subspace02.smul_mem t⁻¹ hzV
      rw [h0val] at hslope
      simp only [zero_add] at hslope
      exact hV_cl.mem_of_tendsto hslope hev_V
    have hfin : Module.finrank ℝ (LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap) = 2 := by
      rw [LinearMap.finrank_range_of_inj hW_inv_inj, finrank_euclideanSpace_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, swarmW07_finrank_subspace02])
  -- Combine via `L_sc`:
  have hfd_W : fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) :=
    ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
  have hfd_γ : fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0) :=
    ((hA_hfd (C.e ((C.scaledEmbed ∘ γ) 0))).comp 0 heγ_diff.hasFDerivAt).fderiv
  intro _
  have hmap_top : Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) = ⊤ := by
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
    change LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1)).toLinearMap ⊔
      LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0)).toLinearMap = ⊤
    rw [← hfd_W, ← hfd_γ, hW_rng, hγ_rng, swarmW07_sup_02_13]
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : (L_sc : Euc4 →ₗ[ℝ] Euc4) w ∈ Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) := by
    rw [hmap_top]; trivial
  obtain ⟨u, hu, huw⟩ := hw
  exact (L_sc.injective huw) ▸ hu

/-- Complete Clifford, Punctured-Torus, Transverse-Body, and Hit-Point Package built canonically via
`swarmLiftCliffordModel` on a clean corner chart family `CC` with Whitney quarter normal form!
Directly discharges ALL Clifford/body/puncture/hit/Clause-1/Clause-2/Clause-5 fields of
`P1APreparedStage3Output_piece` and `P1APreparedStage3Output_v4` (and `SwarmCliffordModelLiftEq`). -/
structure SwarmW07CliffordPackage
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (cornerSide : S.κ → Bool) where
  CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) cornerSide
  clifford : ∀ k, ManifoldCliffordTorusData (CC.chart k).chart
  clifford_torus : ∀ k, (clifford k).torus = (CC.chart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1
  clifford_tubNhd : ∀ k, (clifford k).tubNhd = (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1
  clifford_capA : ∀ k, (clifford k).capA = (CC.chart k).chart.scaledEmbed '' DiffTop.meridionalDiscA 1
  clifford_capB : ∀ k, (clifford k).capB = (CC.chart k).chart.scaledEmbed '' DiffTop.meridionalDiscB 1
  lift : ∀ k, SwarmLiftedCliffordModel (CC.chart k).chart (swarmW05_K_subset_obstacle S)
  lift_eq_canonical : ∀ k, lift k = CC.cliffordModel k
  q : S.κ → M
  q_eq : ∀ k, q k = (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  q_core : ∀ k, q k ∈ Set.range (S.whitney k).core
  q_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core
  body_hit : ∀ k, (lift k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k}
  body_off_diag : ∀ k l, k ≠ l →
    Disjoint (lift k).model.toThickened.coreSurface (Set.range (S.whitney l).core)
  body_foreign_whitney_clear : ∀ k l, k ≠ l →
    Disjoint (lift k).model.toThickened.thickening (Set.range (S.whitney l).core)
  body_own_whitney_model : ∀ k,
    Set.range (S.whitney k).core ∩
      ((lift k).model.toThickened.thickening ∪ Set.range (lift k).punctureCap.disc.framing) ⊆
      (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
  body_transverse : ∀ k, ∃ x : ClosedD2, (S.whitney k).core x = q k ∧
    (q k = (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))) ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
      (fun u : Euc 2 => (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0
  body_pw : Pairwise (fun k l =>
    Disjoint (lift k).model.toThickened.thickening (lift l).model.toThickened.thickening)
  puncture_avoids_whitney : ∀ k,
    Disjoint (Set.range (lift k).punctureCap.disc.framing) (⋃ l, Set.range (S.whitney l).core)
  puncture_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (Set.range (lift k).punctureCap.disc.framing)
      ((lift l).model.toThickened.thickening ∪ Set.range (lift l).punctureCap.disc.framing)
  body_collar_clear : ∀ k l,
    Disjoint (lift k).model.toThickened.thickening (Set.range (S.outerCollar l).collarMap)
  puncture_collar_clear : ∀ k l,
    Disjoint (Set.range (lift k).punctureCap.disc.framing) (Set.range (S.outerCollar l).collarMap)
  meridianA_unique_hit : ∀ k,
    let i := (S.whitneyPair k).secondDisc
    ∃ x y : ClosedD2, (lift k).meridianA.core x = (S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (lift k).meridianA) (discCoreMap4D (S.F' i)) x.1 y.1 ∧
      ∀ l u v, (lift k).meridianA.core u = (S.F' l).core v → l = i ∧ u = x ∧ v = y
  meridianB_unique_hit : ∀ k,
    let i := (S.whitneyPair k).firstDisc
    ∃ x y : ClosedD2, (lift k).meridianB.core x = (S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (lift k).meridianB) (discCoreMap4D (S.F' i)) x.1 y.1 ∧
      ∀ l u v, (lift k).meridianB.core u = (S.F' l).core v → l = i ∧ u = x ∧ v = y

/-- **Builder for `SwarmW07CliffordPackage`** from ANY clean corner chart family `CC` satisfying
the quarter-plane normal form (own + foreign Whitney core isolation + outer-collar clearance of
`body ∪ puncture`). -/
def swarmW07BuildCliffordPackage
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (cornerSide : S.κ → Bool)
    (CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) cornerSide)
    (hQNF_own : ∀ k, Set.range (S.whitney k).core ∩
        (CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      (CC.chart k).chart.scaledEmbed ''
        (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
    (hQNF_foreign : ∀ k l, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
        (Set.range (S.whitney l).core))
    (hCollar_clear : ∀ k l,
      Disjoint ((CC.cliffordModel k).model.toThickened.thickening ∪
          Set.range (CC.cliffordModel k).punctureCap.disc.framing)
        (Set.range (S.outerCollar l).collarMap)) :
    SwarmW07CliffordPackage S cornerSide := by
  let L (k : S.κ) := CC.cliffordModel k
  let q (k : S.κ) : M := (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  have hbody_hit (k : S.κ) : (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k} :=
    swarmW05_body_hit_of_quarterNormalForm (CC.chart k).chart (swarmW05_K_subset_obstacle S) (L k)
      (hQNF_own k)
  have hq_mem_hit (k : S.κ) : q k ∈ (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core := by
    rw [hbody_hit k]; exact Set.mem_singleton _
  have hq_not_bdy (k : S.κ) : q k ∉ Set.range (S.b_W k).map := by
    intro hmem
    obtain ⟨p, hp⟩ := hmem
    have hcol : q k ∈ Set.range (S.outerCollar k).collarMap :=
      ⟨_, ((S.outerCollar k).seam_eq p).trans hp⟩
    exact Set.disjoint_left.mp (hCollar_clear k k)
      (Or.inl ((L k).model.toThickened.coreSurface_subset (hq_mem_hit k).1)) hcol
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
        ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
        ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  exact {
    CC := CC
    clifford := fun k => swarmW07CliffordData (CC.chart k).chart (CC.chart k).scale_four
    clifford_torus := fun _ => rfl
    clifford_tubNhd := fun _ => rfl
    clifford_capA := fun _ => rfl
    clifford_capB := fun _ => rfl
    lift := L
    lift_eq_canonical := fun _ => rfl
    q := q
    q_eq := fun _ => rfl
    q_core := fun k => (hq_mem_hit k).2
    q_clean := fun k l hkl => Set.disjoint_left.mp
      ((hQNF_foreign k l hkl).mono_left (L k).body_in_ball2)
      ((L k).model.toThickened.coreSurface_subset (hq_mem_hit k).1)
    body_hit := hbody_hit
    body_off_diag := fun k l hkl =>
      (hQNF_foreign k l hkl).mono_left ((L k).model.toThickened.coreSurface_subset.trans (L k).body_in_ball2)
    body_foreign_whitney_clear := fun k l hkl => (hQNF_foreign k l hkl).mono_left (L k).body_in_ball2
    body_own_whitney_model := fun k => by
      rintro y ⟨hyW, hyBP⟩
      have hy4 : y ∈ (CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
        rcases hyBP with hyB | hyP
        · exact Set.image_mono h24 ((L k).body_in_ball2 hyB)
        · exact Set.image_mono h24 ((L k).puncture_in_ball2 hyP)
      rw [← hQNF_own k]; exact ⟨hyW, hy4⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, htr⟩ := swarmW07_body_transverse_of_quarterNormalForm S
        (CC.chart k).chart (CC.chart k).scale_four k (hQNF_own k) (hq_not_bdy k)
      exact ⟨x, hx, rfl, htr⟩
    body_pw := fun k l hkl => (CC.pairwise_disjoint hkl).mono (hbody_sub_img k) (hbody_sub_img l)
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]
      intro l
      by_cases hlk : l = k
      · subst hlk
        rw [Set.disjoint_left]
        intro y hyP hyW
        have hy4 : y ∈ (CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
          Set.image_mono (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))
            ((L l).puncture_in_ball2 hyP)
        have hmem : y ∈ Set.range (S.whitney l).core ∩
            (CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := ⟨hyW, hy4⟩
        rw [hQNF_own l] at hmem
        exact Set.disjoint_left.mp (L l).puncture_disjoint_whitney hyP hmem
      · exact (hQNF_foreign k l (Ne.symm hlk)).mono_left (L k).puncture_in_ball2
    puncture_foreign_clear := fun k l hkl =>
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k)
        (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hCollar_clear k l).mono_left Set.subset_union_left
    puncture_collar_clear := fun k l => (hCollar_clear k l).mono_left Set.subset_union_right
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k }

/-- Specialization helper: `swarmW05CliffordModel` satisfies the exact canonical constructor identity
required by `swarmLiftCliffordModel_satisfies_liftEq`. -/
theorem swarmW07_w05CliffordModel_eq_canonical
    (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius) (cornerSide : S.κ → Bool) (k : S.κ) :
    swarmW05CliffordModel S δ cornerSide k =
      swarmLiftCliffordModel (swarmW05CleanCornerChart S δ cornerSide k).chart
        (swarmW05CleanCornerChart S δ cornerSide k).scale_four
        (swarmW05_K_subset_obstacle S)
        (swarmW05_body_clear S δ cornerSide k)
        (swarmW05_puncture_clear S δ cornerSide k) := rfl

end TransversalityAndCliffordPackage

#print axioms swarmW07CliffordData
#print axioms swarmDiskShift2D_bijective_fderiv
#print axioms swarmMeridianAExt_bijective_fderiv
#print axioms swarmMeridianBExt_bijective_fderiv
#print axioms swarmModelMeridianA_framing_mem_planes_iff
#print axioms swarmModelMeridianB_framing_mem_planes_iff
#print axioms swarmLift_meridianA_bij_fderiv
#print axioms swarmLift_meridianB_bij_fderiv
#print axioms swarmW07_exists_cleanCornerCharts
#print axioms swarmW07_meridianA_unique_sheet_hit
#print axioms swarmW07_meridianB_unique_sheet_hit
#print axioms swarmW07_body_transverse_of_quarterNormalForm
#print axioms swarmW07BuildCliffordPackage
#print axioms swarmW07_w05CliffordModel_eq_canonical

end Poincare4DModern.Core
