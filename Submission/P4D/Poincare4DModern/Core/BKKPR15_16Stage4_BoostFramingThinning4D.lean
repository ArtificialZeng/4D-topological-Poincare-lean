import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostDiscCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CassonTransverse4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth Normal-Bundle Re-Framing, Thinning, Angle Lifting, and `Stage3FramingPushoutTubes`

This module builds the smooth framing-thinning, local normal-frame alignment, and
`Stage3FramingPushoutTubes` infrastructure needed to pass from `Stage3CassonGeometricData`
to `Stage3CleanDualOutput` with `Stage3FramingPushoutTubes` and clean vertical-exit outer collars.

Main exported theorems:
1. `exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost`:
   Voronoi separation of any locally finite pairwise-disjoint family of nonempty closed sets
   in a metric space.
2. `exists_injOn_thickening_of_bijective_fderiv_Boost` and
   `isOpenEmbedding_of_injOn_bijective_fderiv_Boost`:
   uniform thickening injectivity and open-embedding criteria for smooth `4D` immersions.
3. `reframeCInfFramedDisc` and `Stage3CassonGeometricData.reframeFramings`:
   general smooth core-preserving, boundary-fixing normal-bundle re-framing preserving all
   `Stage3CassonGeometricData` certificates and `stage3WhitneyObstacle` verbatim, plus
   `boostRadialThinProfile` and `thinCInfFramedDisc`.
4. `exists_smooth_angle_lift_convex_Boost` and `exists_smooth_gl2Pos_deform_Boost`:
   branch-cut-free radial Weierstrass-`arctan` smooth angle lift on compact convex sets
   containing `0` and explicit `GL⁺(2, ℝ)` Gram-Schmidt deformation to the identity.
5. `exists_boundary_collar_tube_params_Boost` and
   `exists_stage3FramingPushoutTubes_of_thinned_Boost`:
   constructs `Stage3FramingPushoutTubes` (with radius `2`, open-embedded pairwise-disjoint
   tubes staying inside `(A.F i).framing '' handleInterior`, avoiding `K` and all boundaries
   without assuming `IsClosed K`) and proves all framing collisions lie over `K_base`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Metric Separation, Smooth Transition, and Immersion Open Embeddings -/

section MetricAndImmersionUtils

lemma smoothTransition_lt_one_of_lt_one {t : ℝ} (ht : t < 1) :
    Real.smoothTransition t < 1 := by
  unfold Real.smoothTransition
  have hden : 0 < expNegInvGlue t + expNegInvGlue (1 - t) :=
    Real.smoothTransition.pos_denom t
  have hpos : 0 < expNegInvGlue (1 - t) :=
    expNegInvGlue.pos_of_pos (sub_pos.mpr ht)
  exact (div_lt_one hden).mpr (by linarith)

private lemma infDist_pos_of_isClosed_notMem {M : Type*} [PseudoMetricSpace M]
    {S : Set M} (hS_cl : IsClosed S) (hS_ne : S.Nonempty) {z : M} (hz : z ∉ S) :
    0 < Metric.infDist z S := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hS_cl.isOpen_compl z hz
  have hle : r ≤ Metric.infDist z S := by
    refine (Metric.le_infDist hS_ne).mpr fun y hy => ?_
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_comm] using hlt) hy
  exact hr_pos.trans_le hle

/-- Voronoi pairwise-disjoint open neighborhoods of any locally finite family of pairwise-disjoint
nonempty closed sets in a metric space. -/
theorem exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
    {M : Type*} [MetricSpace M] {ι : Type*}
    (E : ι → Set M) (hlf : LocallyFinite E)
    (hcl : ∀ i, IsClosed (E i)) (hne : ∀ i, (E i).Nonempty)
    (hpw : Pairwise (Disjoint on E)) :
    ∃ U : ι → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, E i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  classical
  let other (i : ι) : Set M := ⋃ (j : ι) (_ : j ≠ i), E j
  let U (i : ι) : Set M :=
    if (other i).Nonempty then
      {z : M | Metric.infDist z (E i) < Metric.infDist z (other i)}
    else
      Set.univ
  have hother_cl (i : ι) : IsClosed (other i) := by
    have hlf' : LocallyFinite (fun j : {j : ι // j ≠ i} => E j.1) :=
      hlf.comp_injective Subtype.val_injective
    have heq : other i = ⋃ j : {j : ι // j ≠ i}, E j.1 := by
      ext z; simp [other]
    rw [heq]
    exact hlf'.isClosed_iUnion fun j => hcl j.1
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    dsimp only [U]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt (E i))
        (Metric.continuous_infDist_pt (other i))
    · exact isOpen_univ
  · intro i z hz
    dsimp only [U]
    split_ifs with hne_o
    · change Metric.infDist z (E i) < Metric.infDist z (other i)
      rw [Metric.infDist_zero_of_mem hz]
      have hz_not : z ∉ other i := by
        simp only [other, mem_iUnion]
        rintro ⟨j, hji, hzj⟩
        exact Set.disjoint_left.mp (hpw hji.symm) hz hzj
      exact infDist_pos_of_isClosed_notMem (hother_cl i) hne_o hz_not
    · trivial
  · intro i j hij
    change Disjoint (U i) (U j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hne_i : (other i).Nonempty := by
      obtain ⟨y, hy⟩ := hne j
      exact ⟨y, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij.symm, hy⟩⟩⟩
    have hne_j : (other j).Nonempty := by
      obtain ⟨y, hy⟩ := hne i
      exact ⟨y, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, hy⟩⟩⟩
    have hi : Metric.infDist z (E i) < Metric.infDist z (other i) := by
      simpa [U, hne_i] using hzi
    have hj : Metric.infDist z (E j) < Metric.infDist z (other j) := by
      simpa [U, hne_j] using hzj
    have hsub_ij : E j ⊆ other i := fun y hy =>
      mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij.symm, hy⟩⟩
    have hsub_ji : E i ⊆ other j := fun y hy =>
      mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, hy⟩⟩
    have hle1 : Metric.infDist z (other i) ≤ Metric.infDist z (E j) :=
      Metric.infDist_le_infDist_of_subset hsub_ij (hne j)
    have hle2 : Metric.infDist z (other j) ≤ Metric.infDist z (E i) :=
      Metric.infDist_le_infDist_of_subset hsub_ji (hne i)
    linarith

/-- Chart-invariance of bijective `fderiv` for any smooth map `E : Euc4 → M`:
if `fderiv (e ∘ E) z` is bijective in some maximal-atlas chart `e` containing `E z`,
then `fderiv (chartAt Euc4 (E z) ∘ E) z` is bijective. -/
lemma bijective_fderiv_chartAt_of_maximalAtlas
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    {z : Euc4} {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : E z ∈ e.source)
    (hbij : Function.Bijective (fderiv ℝ (e ∘ E) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
  let c := chartAt Euc4 (E z)
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hc_src : E z ∈ c.source := mem_chart_source Euc4 (E z)
  let t1 : Euc4 → Euc4 := c ∘ e.symm
  let t2 : Euc4 → Euc4 := e ∘ c.symm
  have ht1_cd : ContDiffAt ℝ ∞ t1 (e (E z)) := by
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (E z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hsrc))
    have hc_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (e.symm (e (E z))) := by
      rw [e.left_inv hsrc]
      exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
        (c.open_source.mem_nhds hc_src)
    exact contMDiffAt_iff_contDiffAt.mp (hc_at.comp (e (E z)) hsymm)
  have ht2_cd : ContDiffAt ℝ ∞ t2 (c (E z)) := by
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (c (E z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hc_max).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hc_src))
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (c.symm (c (E z))) := by
      rw [c.left_inv hc_src]
      exact (contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_source.mem_nhds hsrc)
    exact contMDiffAt_iff_contDiffAt.mp (he_at.comp (c (E z)) hsymm)
  have h12 : t2 ∘ t1 =ᶠ[𝓝 (e (E z))] id := by
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target c.open_source
    have hmem : e (E z) ∈ e.target ∩ e.symm ⁻¹' c.source :=
      ⟨e.map_source hsrc, by simpa [e.left_inv hsrc] using hc_src⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    change e (c.symm (c (e.symm w))) = w
    rw [c.left_inv hw.2, e.right_inv hw.1]
  have h21 : t1 ∘ t2 =ᶠ[𝓝 (c (E z))] id := by
    have hopen : IsOpen (c.target ∩ c.symm ⁻¹' e.source) :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target e.open_source
    have hmem : c (E z) ∈ c.target ∩ c.symm ⁻¹' e.source :=
      ⟨c.map_source hc_src, by simpa [c.left_inv hc_src] using hsrc⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    change c (e.symm (e (c.symm w))) = w
    rw [e.left_inv hw.2, c.right_inv hw.1]
  have ht1_diff : DifferentiableAt ℝ t1 (e (E z)) := ht1_cd.differentiableAt (by simp)
  have ht2_diff : DifferentiableAt ℝ t2 (c (E z)) := ht2_cd.differentiableAt (by simp)
  have ht1_val : t1 (e (E z)) = c (E z) := by
    change c (e.symm (e (E z))) = c (E z); rw [e.left_inv hsrc]
  have ht2_val : t2 (c (E z)) = e (E z) := by
    change e (c.symm (c (E z))) = e (E z); rw [c.left_inv hc_src]
  have hL1 : (fderiv ℝ t2 (c (E z))).comp (fderiv ℝ t1 (e (E z))) = ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := ((ht1_val.symm ▸ ht2_diff).hasFDerivAt.comp (e (E z)) ht1_diff.hasFDerivAt).fderiv
    rw [ht1_val] at h1
    exact h1.symm.trans (h12.fderiv_eq.trans (hasFDerivAt_id _).fderiv)
  have hL2 : (fderiv ℝ t1 (e (E z))).comp (fderiv ℝ t2 (c (E z))) = ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := ((ht2_val.symm ▸ ht1_diff).hasFDerivAt.comp (c (E z)) ht2_diff.hasFDerivAt).fderiv
    rw [ht2_val] at h1
    exact h1.symm.trans (h21.fderiv_eq.trans (hasFDerivAt_id _).fderiv)
  have ht1_bij : Function.Bijective (fderiv ℝ t1 (e (E z))) :=
    ⟨Function.LeftInverse.injective (fun v => by
        change ((fderiv ℝ t2 (c (E z))).comp (fderiv ℝ t1 (e (E z)))) v = v
        rw [hL1]; rfl),
      Function.RightInverse.surjective (fun v => by
        change ((fderiv ℝ t1 (e (E z))).comp (fderiv ℝ t2 (c (E z)))) v = v
        rw [hL2]; rfl)⟩
  have heE_cd : ContDiffAt ℝ ∞ (e ∘ E) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp z hE_sm.contMDiffAt)
  have hcomp_ev : c ∘ E =ᶠ[𝓝 z] t1 ∘ (e ∘ E) := by
    filter_upwards [(e.open_source.preimage hE_sm.continuous).mem_nhds hsrc] with w hw
    change c (E w) = c (e.symm (e (E w)))
    rw [e.left_inv hw]
  rw [hcomp_ev.fderiv_eq]
  have hfd := (ht1_diff.hasFDerivAt.comp z (heE_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hfd]
  exact ht1_bij.comp hbij

/-- Any smooth map `E : Euc4 → M` with bijective `fderiv` at `z` maps every open neighborhood
of `z` to a neighborhood of `E z` and is injective on a neighborhood of `z`. -/
lemma local_open_and_inj_of_bijective_fderiv_Boost
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    {z : Euc4}
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) :
    ∃ r > 0, Set.InjOn E (Metric.ball z r) ∧
      ∀ U : Set Euc4, IsOpen U → z ∈ U → E z ∈ interior (E '' U) := by
  let e := chartAt Euc4 (E z)
  have hsrc : E z ∈ e.source := mem_chart_source Euc4 (E z)
  have hΩ_open : IsOpen (E ⁻¹' e.source) := e.open_source.preimage hE_sm.continuous
  have hcd : ContDiffAt ℝ ∞ (e ∘ E) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (E z))).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp z hE_sm.contMDiffAt)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E) z)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hL : HasFDerivAt (e ∘ E) (L : Euc4 →L[ℝ] Euc4) z :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  let φ := hcd.toOpenPartialHomeomorph (e ∘ E) hL (by simp)
  have hz_φ : z ∈ φ.source := hcd.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hopen_dom : IsOpen (φ.source ∩ E ⁻¹' e.source) := φ.open_source.inter hΩ_open
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_dom z ⟨hz_φ, hsrc⟩
  refine ⟨r, hr_pos, ?_, ?_⟩
  · intro x hx y hy hEq
    exact φ.injOn (hr_sub hx).1 (hr_sub hy).1 (congrArg e hEq)
  · intro U hU_open hzU
    let V : Set Euc4 := U ∩ φ.source ∩ E ⁻¹' e.source
    have hV_open : IsOpen V := (hU_open.inter φ.open_source).inter hΩ_open
    have hzV : z ∈ V := ⟨⟨hzU, hz_φ⟩, hsrc⟩
    have hφV_open : IsOpen (φ '' V) :=
      φ.isOpen_image_of_subset_source hV_open (fun w hw => hw.1.2)
    have hφV_sub : φ '' V ⊆ e.target := by
      rintro _ ⟨w, hw, rfl⟩
      change e (E w) ∈ e.target
      exact e.map_source hw.2
    have hW_open : IsOpen (e.symm '' (φ '' V)) :=
      e.symm.isOpen_image_of_subset_source hφV_open hφV_sub
    have hW_sub : e.symm '' (φ '' V) ⊆ E '' U := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw.1.1, ?_⟩
      change E w = e.symm (e (E w))
      exact (e.left_inv hw.2).symm
    have hEz_W : E z ∈ e.symm '' (φ '' V) :=
      ⟨φ z, ⟨z, hzV, rfl⟩, e.left_inv hsrc⟩
    exact mem_interior.mpr ⟨e.symm '' (φ '' V), hW_sub, hW_open, hEz_W⟩

/-- Any smooth `4D` immersion that is injective on an open set `U ⊆ Euc4` restricts to an
`IsOpenEmbedding` on `U`. -/
theorem isOpenEmbedding_of_injOn_bijective_fderiv_Boost
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    {U : Set Euc4} (hU_open : IsOpen U) (hInj : Set.InjOn E U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) :
    IsOpenEmbedding (fun z : U => E z.1) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hE_sm.continuous.comp continuous_subtype_val)
    (fun x y hxy => Subtype.ext (hInj x.2 y.2 hxy)) ?_
  intro V hV_open
  have hV_euc : IsOpen (Subtype.val '' V) := hU_open.isOpenMap_subtype_val V hV_open
  have himg : (fun z : U => E z.1) '' V = E '' (Subtype.val '' V) := by
    ext y; simp
  rw [himg, isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzV, rfl⟩
  have hzU : z ∈ U := by
    obtain ⟨w, _, rfl⟩ := hzV
    exact w.2
  obtain ⟨_, _, _, hopen⟩ := local_open_and_inj_of_bijective_fderiv_Boost hE_sm (hbij z hzU)
  exact mem_interior_iff_mem_nhds.mp (hopen (Subtype.val '' V) hV_euc hzV)

/-- Uniform thickening injectivity: a smooth `4D` map that is an immersion and injective on a
compact set `C ⊆ Euc4` is injective on `Metric.thickening ε C` for some `ε > 0`. -/
theorem exists_injOn_thickening_of_bijective_fderiv_Boost
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    {C : Set Euc4} (hC_cpt : IsCompact C) (hInj : Set.InjOn E C)
    (hbij : ∀ z ∈ C, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) :
    ∃ ε : ℝ, 0 < ε ∧ Set.InjOn E (Metric.thickening ε C) := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ x y a b : Euc4,
      a ∈ C ∧ b ∈ C ∧ dist x a < 1 / ((n : ℝ) + 1) ∧ dist y b < 1 / ((n : ℝ) + 1) ∧
      E x = E y ∧ x ≠ y := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnotInj := hno (1 / ((n : ℝ) + 1)) hpos
    unfold Set.InjOn at hnotInj
    push Not at hnotInj
    obtain ⟨x, hx, y, hy, hEq, hne⟩ := hnotInj
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨b, hb, hyb⟩ := Metric.mem_thickening_iff.mp hy
    exact ⟨x, y, a, b, ha, hb, hxa, hyb, hEq, hne⟩
  choose x y a b ha hb hxa hyb hEq hne using hseq
  obtain ⟨z₀, hz₀C, φ, hφ_mono, hφa⟩ := hC_cpt.tendsto_subseq ha
  obtain ⟨w₀, hw₀C, ψ, hψ_mono, hψb⟩ := hC_cpt.tendsto_subseq (fun n => hb (φ n))
  let σ : ℕ → ℕ := fun n => φ (ψ n)
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have haσ : Tendsto (fun n => a (σ n)) atTop (𝓝 z₀) := hφa.comp hψ_mono.tendsto_atTop
  have hbσ : Tendsto (fun n => b (σ n)) atTop (𝓝 w₀) := hψb
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hσ_mono.tendsto_atTop
  have hxσ : Tendsto (fun n => x (σ n)) atTop (𝓝 z₀) := by
    rw [Metric.tendsto_nhds] at haσ hinv_zero ⊢
    intro ε hε
    filter_upwards [haσ (ε / 2) (half_pos hε), hinv_zero (ε / 2) (half_pos hε)] with n h1 h2
    have h2' : 1 / ((σ n : ℝ) + 1) < ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      exact h2
    exact (dist_triangle (x (σ n)) (a (σ n)) z₀).trans_lt (by linarith [hxa (σ n)])
  have hyσ : Tendsto (fun n => y (σ n)) atTop (𝓝 w₀) := by
    rw [Metric.tendsto_nhds] at hbσ hinv_zero ⊢
    intro ε hε
    filter_upwards [hbσ (ε / 2) (half_pos hε), hinv_zero (ε / 2) (half_pos hε)] with n h1 h2
    have h2' : 1 / ((σ n : ℝ) + 1) < ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      exact h2
    exact (dist_triangle (y (σ n)) (b (σ n)) w₀).trans_lt (by linarith [hyb (σ n)])
  have hEz_eq : E z₀ = E w₀ := by
    have hEx := (hE_sm.continuous.tendsto z₀).comp hxσ
    have hEy := (hE_sm.continuous.tendsto w₀).comp hyσ
    have hEy' : Tendsto (fun n => E (x (σ n))) atTop (𝓝 (E w₀)) :=
      hEy.congr (fun n => (hEq (σ n)).symm)
    exact tendsto_nhds_unique hEx hEy'
  have hzw : z₀ = w₀ := hInj hz₀C hw₀C hEz_eq
  rw [← hzw] at hyσ
  obtain ⟨r, hr_pos, hlocInj, _⟩ := local_open_and_inj_of_bijective_fderiv_Boost hE_sm (hbij z₀ hz₀C)
  have hev_x := (Metric.tendsto_nhds.mp hxσ) r hr_pos
  have hev_y := (Metric.tendsto_nhds.mp hyσ) r hr_pos
  obtain ⟨n, hnx, hny⟩ := (hev_x.and hev_y).exists
  exact hne (σ n) (hlocInj hnx hny (hEq (σ n)))

end MetricAndImmersionUtils

/-! ## Section 2: General Smooth Normal-Bundle Re-Framing and Radial Thinning -/

section ReframingAndThinning

/-- Coordinate-projection smoothness helpers on `Euc4`. -/
lemma contDiff_euc4ToEuc2Prod_fst_Boost :
    ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := by
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 0, z 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma contDiff_euc4ToEuc2Prod_snd_Boost :
    ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := by
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 2, z 3] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma contDiff_euc2ProdToEuc4_Boost : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => fun i : Fin 4 => ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- **General Smooth Core-Preserving, Boundary-Fixing Normal-Bundle Re-Framing**:
Precomposes `D.extMap` with any `C^∞` map `Ψ : Euc4 → Euc4` that fixes the attaching region
`S¹ × D²` pointwise, maps `StandardHandle` into `StandardHandle` (and `handleInterior` into
`handleInterior`), and has bijective `fderiv` on `StandardHandle`. -/
def reframeCInfFramedDisc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (Ψ : Euc4 → Euc4)
    (hΨ_sm : ContDiff ℝ ∞ Ψ)
    (hΨ_bdy : ∀ p : attachingRegion, Ψ (handleToEuc4 p.1) = handleToEuc4 p.1)
    (hΨ_handle : ∀ p : StandardHandle, ∃ q : StandardHandle,
      Ψ (handleToEuc4 p) = handleToEuc4 q ∧ (p ∈ handleInterior → q ∈ handleInterior))
    (hΨ_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ Ψ (handleToEuc4 p))) :
    CInfFramedDisc b :=
  let E : Euc4 → M := D.extMap ∘ Ψ
  have hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    D.contMDiff_extMap.comp hΨ_sm.contMDiff
  have hE_bdy : ∀ p : attachingRegion, E (handleToEuc4 p.1) = b.map p := fun p => by
    change D.extMap (Ψ (handleToEuc4 p.1)) = b.map p
    rw [hΨ_bdy p, D.extMap_eq p.1, D.agrees_boundary p]
  have hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K := by
    refine D.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    obtain ⟨q, hq, _⟩ := hΨ_handle p
    exact ⟨q, by change D.framing q = D.extMap (Ψ (handleToEuc4 p)); rw [hq, D.extMap_eq]⟩
  have hE_imm : ∀ p : StandardHandle,
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        E (handleToEuc4 p) ∈ e.source ∧
        Function.Bijective (fderiv ℝ (e ∘ E) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, hq, _⟩ := hΨ_handle p
    let e := chartAt Euc4 (D.extMap (handleToEuc4 q))
    have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas _
    have hEq_pt : E (handleToEuc4 p) = D.extMap (handleToEuc4 q) := congrArg D.extMap hq
    refine ⟨e, he_max, hEq_pt.symm ▸ mem_chart_source Euc4 _, ?_⟩
    have hdD : DifferentiableAt ℝ (e ∘ D.extMap) (Ψ (handleToEuc4 p)) := by
      rw [hq]
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hdΨ : DifferentiableAt ℝ Ψ (handleToEuc4 p) :=
      hΨ_sm.differentiable (by simp) _
    have hfd : fderiv ℝ (e ∘ E) (handleToEuc4 p) =
        (fderiv ℝ (e ∘ D.extMap) (Ψ (handleToEuc4 p))).comp
          (fderiv ℝ Ψ (handleToEuc4 p)) :=
      (hdD.hasFDerivAt.comp (handleToEuc4 p) hdΨ.hasFDerivAt).fderiv
    rw [hfd, hq]
    exact (hD_bij q).comp (hΨ_bij p)
  cinfFramedDisc_of_global_immersion_4d b E hE_sm hE_bdy hE_disjK hE_imm

lemma reframeCInfFramedDisc_extMap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij)
    (z : Euc4) :
    (reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij).extMap z =
      D.extMap (Ψ z) := rfl

lemma reframeCInfFramedDisc_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij)
    (p : StandardHandle) :
    (reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij).framing p =
      D.extMap (Ψ (handleToEuc4 p)) := rfl

lemma reframeCInfFramedDisc_discCoreMap4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij)
    (hΨ_core : ∀ u : Euc 2, Ψ (euc2ProdToEuc4 (u, (0 : Euc 2))) = euc2ProdToEuc4 (u, (0 : Euc 2))) :
    discCoreMap4D (reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij) =
      discCoreMap4D D := by
  funext u
  change D.extMap (Ψ (euc2ProdToEuc4 (u, (0 : Euc 2)))) = D.extMap (euc2ProdToEuc4 (u, (0 : Euc 2)))
  rw [hΨ_core u]

lemma reframeCInfFramedDisc_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij)
    (hΨ_core : ∀ u : Euc 2, Ψ (euc2ProdToEuc4 (u, (0 : Euc 2))) = euc2ProdToEuc4 (u, (0 : Euc 2)))
    (u : ClosedD2) :
    (reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij).core u = D.core u := by
  change D.extMap (Ψ (handleToEuc4 (u, ⟨0, _⟩))) = D.framing (u, ⟨0, _⟩)
  rw [← D.extMap_eq]
  change D.extMap (Ψ (euc2ProdToEuc4 (u.1, (0 : Euc 2)))) = D.extMap (euc2ProdToEuc4 (u.1, (0 : Euc 2)))
  rw [hΨ_core u.1]

lemma reframeCInfFramedDisc_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij) :
    Set.range (reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij).framing ⊆
      Set.range D.framing := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq, _⟩ := hΨ_handle p
  exact ⟨q, by rw [reframeCInfFramedDisc_framing, hq, D.extMap_eq]⟩

lemma reframeCInfFramedDisc_int_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij) :
    (reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij).framing '' handleInterior ⊆
      D.framing '' handleInterior := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqi⟩ := hΨ_handle p
  exact ⟨q, hqi hp, by rw [reframeCInfFramedDisc_framing, hq, D.extMap_eq]⟩

lemma reframeCInfFramedDisc_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij) (Ψ : Euc4 → Euc4) (hΨ_sm) (hΨ_bdy) (hΨ_handle) (hΨ_bij)
    (p : StandardHandle) :
    let D' := reframeCInfFramedDisc D hD_bij Ψ hΨ_sm hΨ_bdy hΨ_handle hΨ_bij
    Function.Bijective (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap)
      (handleToEuc4 p)) := by
  intro D'
  obtain ⟨q, hq, _⟩ := hΨ_handle p
  let e := chartAt Euc4 (D.extMap (handleToEuc4 q))
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hEq_pt : D'.extMap (handleToEuc4 p) = D.extMap (handleToEuc4 q) := congrArg D.extMap hq
  have hdD : DifferentiableAt ℝ (e ∘ D.extMap) (Ψ (handleToEuc4 p)) := by
    rw [hq]
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  have hdΨ : DifferentiableAt ℝ Ψ (handleToEuc4 p) :=
    hΨ_sm.differentiable (by simp) _
  have hfd : fderiv ℝ (e ∘ D'.extMap) (handleToEuc4 p) =
      (fderiv ℝ (e ∘ D.extMap) (Ψ (handleToEuc4 p))).comp
        (fderiv ℝ Ψ (handleToEuc4 p)) :=
    (hdD.hasFDerivAt.comp (handleToEuc4 p) hdΨ.hasFDerivAt).fderiv
  have hbij_e : Function.Bijective (fderiv ℝ (e ∘ D'.extMap) (handleToEuc4 p)) := by
    rw [hfd, hq]
    exact (hD_bij q).comp (hΨ_bij p)
  exact bijective_fderiv_chartAt_of_maximalAtlas D'.contMDiff_extMap he_max
    (hEq_pt.symm ▸ mem_chart_source Euc4 _) hbij_e

/-- Re-framing ALL discs of a `Stage3CassonGeometricData` preserves EVERY certificate and keeps
all cores and `stage3WhitneyObstacle` identically unchanged. -/
def Stage3CassonGeometricData.reframeFramings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ)
    (Ψ : ι → Euc4 → Euc4)
    (hΨ_sm : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (hΨ_core : ∀ i (u : Euc 2), Ψ i (euc2ProdToEuc4 (u, (0 : Euc 2))) = euc2ProdToEuc4 (u, (0 : Euc 2)))
    (hΨ_bdy : ∀ i (p : attachingRegion), Ψ i (handleToEuc4 p.1) = handleToEuc4 p.1)
    (hΨ_handle : ∀ i (p : StandardHandle), ∃ q : StandardHandle,
      Ψ i (handleToEuc4 p) = handleToEuc4 q ∧ (p ∈ handleInterior → q ∈ handleInterior))
    (hΨ_bij : ∀ i (p : StandardHandle), Function.Bijective (fderiv ℝ (Ψ i) (handleToEuc4 p))) :
    Stage3CassonGeometricData P δ :=
  let F' (i : ι) := reframeCInfFramedDisc (A.F i) (A.F_bij i) (Ψ i) (hΨ_sm i)
    (hΨ_bdy i) (hΨ_handle i) (hΨ_bij i)
  have hcore (i : ι) (u : ClosedD2) : (F' i).core u = (A.F i).core u :=
    reframeCInfFramedDisc_core (A.F i) (A.F_bij i) (Ψ i) (hΨ_sm i) (hΨ_bdy i) (hΨ_handle i)
      (hΨ_bij i) (hΨ_core i) u
  have hcoreMap (i : ι) : discCoreMap4D (F' i) = discCoreMap4D (A.F i) :=
    reframeCInfFramedDisc_discCoreMap4D (A.F i) (A.F_bij i) (Ψ i) (hΨ_sm i) (hΨ_bdy i) (hΨ_handle i)
      (hΨ_bij i) (hΨ_core i)
  have hsheet : sheetCore F' A.G = sheetCore A.F A.G := by
    funext a
    cases a with
    | inl p => exact hcore p.1 p.2
    | inr p => rfl
  { F := F'
    G := A.G
    F_small := fun i => (A.F_small i).mono (reframeCInfFramedDisc_range_subset _ _ _ _ _ _ _)
    G_small := A.G_small
    FG_lf := A.FG_lf.subset fun i =>
      Set.union_subset_union_left _ (reframeCInfFramedDisc_range_subset _ _ _ _ _ _ _)
    F_int_disj_bdy := fun i =>
      (A.F_int_disj_bdy i).mono_left (reframeCInfFramedDisc_int_subset _ _ _ _ _ _ _)
    F_disj_bdy_ne := fun i j hij =>
      (A.F_disj_bdy_ne i j hij).mono_left (reframeCInfFramedDisc_range_subset _ _ _ _ _ _ _)
    G_disj_bdy := A.G_disj_bdy
    F_bij := fun i p => reframeCInfFramedDisc_bij _ _ _ _ _ _ _ p
    G_bij := A.G_bij
    F_dp_open := fun i x y hne hEq => A.F_dp_open i x y hne (by simpa [hcore] using hEq)
    diag := fun i => by
      obtain ⟨x, u, h⟩ := A.diag i
      exact ⟨x, u, (hcore i x).trans h⟩
    diag_unique := fun i x₁ x₂ u₁ u₂ h1 h2 =>
      A.diag_unique i x₁ x₂ u₁ u₂ (by simpa [hcore] using h1) (by simpa [hcore] using h2)
    off_diag := fun i j hij => by
      have hrg : Set.range (F' i).core = Set.range (A.F i).core := by
        ext y; simp [hcore]
      rw [hrg]; exact A.off_diag i j hij
    FG_transv := fun i j x u hEq => by
      rw [hcoreMap i]
      exact A.FG_transv i j x u (by simpa [hcore] using hEq)
    FF_ne_balanced := fun i j hij => by
      have hset : {p : ClosedD2 × ClosedD2 | (F' i).core p.1 = (F' j).core p.2} =
          {p : ClosedD2 × ClosedD2 | (A.F i).core p.1 = (A.F j).core p.2} := by
        ext p; simp [hcore]
      rw [hset, hcoreMap i, hcoreMap j]
      exact A.FF_ne_balanced i j hij
    FF_self_balanced := fun i => by
      have hset : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F' i).core p.1 = (F' i).core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (A.F i).core p.1 = (A.F i).core p.2} := by
        ext p; simp [hcore]
      rw [hset, hcoreMap i]
      exact A.FF_self_balanced i
    GG_ne_balanced := A.GG_ne_balanced
    GG_self_balanced := A.GG_self_balanced
    no_triple := fun a b c hab hac hbc hEq => by
      rw [hsheet] at hEq ⊢
      exact A.no_triple a b c hab hac hbc hEq }

/-- Smooth radial thinning profile `ρ(u) ∈ [c, 1]` equal to `c` on `‖u‖ ≤ 1 - δ_bdy`,
strictly `< 1` on `‖u‖ < 1`, and equal to `1` on `‖u‖ ≥ 1`. -/
def boostRadialThinProfile (c δ_bdy : ℝ) (u : Euc 2) : ℝ :=
  c + (1 - c) * Real.smoothTransition ((‖u‖ - (1 - δ_bdy)) / δ_bdy)

lemma contDiff_boostRadialThinProfile {c δ_bdy : ℝ} (hδ_pos : 0 < δ_bdy) (hδ_lt1 : δ_bdy < 1) :
    ContDiff ℝ ∞ (boostRadialThinProfile c δ_bdy) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hr : 0 < (1 - δ_bdy) / 2 := half_pos (sub_pos.mpr hδ_lt1)
    have hev : boostRadialThinProfile c δ_bdy =ᶠ[𝓝 (0 : Euc 2)] fun _ => c := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) hr] with v hv
      have hnv : ‖v‖ < (1 - δ_bdy) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
      unfold boostRadialThinProfile
      have hle : (‖v‖ - (1 - δ_bdy)) / δ_bdy ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      simp [Real.smoothTransition.zero_of_nonpos hle]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · unfold boostRadialThinProfile
    exact contDiffAt_const.add (contDiffAt_const.mul
      (Real.smoothTransition.contDiff.contDiffAt.comp _
        (((contDiffAt_norm ℝ hu).sub contDiffAt_const).div_const _)))

lemma boostRadialThinProfile_bounds {c δ_bdy : ℝ} (hc_le1 : c ≤ 1) (u : Euc 2) :
    c ≤ boostRadialThinProfile c δ_bdy u ∧ boostRadialThinProfile c δ_bdy u ≤ 1 := by
  unfold boostRadialThinProfile
  have h0 := Real.smoothTransition.nonneg ((‖u‖ - (1 - δ_bdy)) / δ_bdy)
  have h1 := Real.smoothTransition.le_one ((‖u‖ - (1 - δ_bdy)) / δ_bdy)
  constructor <;> nlinarith

lemma boostRadialThinProfile_eq_c {c δ_bdy : ℝ} (hδ_pos : 0 < δ_bdy) {u : Euc 2}
    (hu : ‖u‖ ≤ 1 - δ_bdy) :
    boostRadialThinProfile c δ_bdy u = c := by
  unfold boostRadialThinProfile
  have hle : (‖u‖ - (1 - δ_bdy)) / δ_bdy ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
  simp [Real.smoothTransition.zero_of_nonpos hle]

lemma boostRadialThinProfile_lt_one {c δ_bdy : ℝ} (hc_lt1 : c < 1) (hδ_pos : 0 < δ_bdy)
    {u : Euc 2} (hu : ‖u‖ < 1) :
    boostRadialThinProfile c δ_bdy u < 1 := by
  unfold boostRadialThinProfile
  have hlt : (‖u‖ - (1 - δ_bdy)) / δ_bdy < 1 :=
    (div_lt_one hδ_pos).mpr (by linarith)
  have hst := smoothTransition_lt_one_of_lt_one hlt
  nlinarith

lemma boostRadialThinProfile_eq_one {c δ_bdy : ℝ} (hδ_pos : 0 < δ_bdy) {u : Euc 2}
    (hu : 1 ≤ ‖u‖) :
    boostRadialThinProfile c δ_bdy u = 1 := by
  unfold boostRadialThinProfile
  have hge : 1 ≤ (‖u‖ - (1 - δ_bdy)) / δ_bdy :=
    (one_le_div hδ_pos).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge]
  ring

/-- Tube outer normal radius `ρ_tube(u) = min ((1 + ρ(u)) / 2) (2 * ρ(u))`:
satisfies `ρ(u) < ρ_tube(u) < 1` on `OpenD2`, and equals `2 * c` when `ρ(u) = c ≤ 1 / 4`. -/
def boostTubeRadius (c δ_bdy : ℝ) (u : Euc 2) : ℝ :=
  min ((1 + boostRadialThinProfile c δ_bdy u) / 2) (2 * boostRadialThinProfile c δ_bdy u)

lemma continuous_boostTubeRadius {c δ_bdy : ℝ} (hδ_pos : 0 < δ_bdy) (hδ_lt1 : δ_bdy < 1) :
    Continuous (boostTubeRadius c δ_bdy) := by
  have hρ := (contDiff_boostRadialThinProfile (c := c) hδ_pos hδ_lt1).continuous
  exact ((continuous_const.add hρ).div_const 2).min (continuous_const.mul hρ)

lemma boostTubeRadius_gt_profile {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) {u : Euc 2} (hu : ‖u‖ < 1) :
    boostRadialThinProfile c δ_bdy u < boostTubeRadius c δ_bdy u := by
  have hlt1 := boostRadialThinProfile_lt_one hc_lt1 hδ_pos hu
  have hgec := (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le u).1
  exact lt_min (by linarith) (by linarith)

lemma boostTubeRadius_lt_one {c δ_bdy : ℝ} (hc_lt1 : c < 1) (hδ_pos : 0 < δ_bdy)
    {u : Euc 2} (hu : ‖u‖ < 1) :
    boostTubeRadius c δ_bdy u < 1 :=
  (min_le_left _ _).trans_lt (by linarith [boostRadialThinProfile_lt_one hc_lt1 hδ_pos hu])

lemma boostTubeRadius_eq_two_c {c δ_bdy : ℝ} (hc_le : c ≤ 1 / 4) (hδ_pos : 0 < δ_bdy)
    {u : Euc 2} (hu : ‖u‖ ≤ 1 - δ_bdy) :
    boostTubeRadius c δ_bdy u = 2 * c := by
  unfold boostTubeRadius
  rw [boostRadialThinProfile_eq_c hδ_pos hu]
  exact min_eq_right (by linarith)

/-- Global `C^∞` normal-bundle scaling diffeomorphism `(u, v) ↦ (u, ρ u • v)`. -/
def normalThinMap4D (ρ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  euc2ProdToEuc4 (uv.1, ρ uv.1 • uv.2)

/-- Explicit `C^∞` inverse `(u, v) ↦ (u, (ρ u)⁻¹ • v)` of `normalThinMap4D`. -/
def normalThinMap4DInv (ρ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  euc2ProdToEuc4 (uv.1, (ρ uv.1)⁻¹ • uv.2)

lemma normalThinMap4D_left_inv {ρ : Euc 2 → ℝ} (hρ_pos : ∀ u, 0 < ρ u) (z : Euc4) :
    normalThinMap4DInv ρ (normalThinMap4D ρ z) = z := by
  unfold normalThinMap4DInv normalThinMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  rw [inv_smul_smul₀ (hρ_pos _).ne']
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma normalThinMap4D_right_inv {ρ : Euc 2 → ℝ} (hρ_pos : ∀ u, 0 < ρ u) (z : Euc4) :
    normalThinMap4D ρ (normalThinMap4DInv ρ z) = z := by
  unfold normalThinMap4D normalThinMap4DInv
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  rw [smul_inv_smul₀ (hρ_pos _).ne']
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma contDiff_normalThinMap4D {ρ : Euc 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (normalThinMap4D ρ) :=
  contDiff_euc2ProdToEuc4_Boost.comp
    (contDiff_euc4ToEuc2Prod_fst_Boost.prodMk
      ((hρ.comp contDiff_euc4ToEuc2Prod_fst_Boost).smul contDiff_euc4ToEuc2Prod_snd_Boost))

lemma contDiff_normalThinMap4DInv {ρ : Euc 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ u, 0 < ρ u) :
    ContDiff ℝ ∞ (normalThinMap4DInv ρ) :=
  contDiff_euc2ProdToEuc4_Boost.comp
    (contDiff_euc4ToEuc2Prod_fst_Boost.prodMk
      (((hρ.comp contDiff_euc4ToEuc2Prod_fst_Boost).inv fun _ => (hρ_pos _).ne').smul
        contDiff_euc4ToEuc2Prod_snd_Boost))

lemma bijective_fderiv_normalThinMap4D {ρ : Euc 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ u, 0 < ρ u) (z : Euc4) :
    Function.Bijective (fderiv ℝ (normalThinMap4D ρ) z) := by
  have hd1 := (contDiff_normalThinMap4D hρ).differentiable (by simp) z
  have hd2 := (contDiff_normalThinMap4DInv hρ hρ_pos).differentiable (by simp) (normalThinMap4D ρ z)
  have hleft : (fderiv ℝ (normalThinMap4DInv ρ) (normalThinMap4D ρ z)).comp
      (fderiv ℝ (normalThinMap4D ρ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
    have hid : normalThinMap4DInv ρ ∘ normalThinMap4D ρ = id :=
      funext (normalThinMap4D_left_inv hρ_pos)
    rw [hid] at hcomp
    exact hcomp.symm.trans (hasFDerivAt_id z).fderiv
  have h1 : HasFDerivAt (normalThinMap4D ρ) (fderiv ℝ (normalThinMap4D ρ) z)
      (normalThinMap4DInv ρ (normalThinMap4D ρ z)) := by
    rw [normalThinMap4D_left_inv hρ_pos]; exact hd1.hasFDerivAt
  have hright : (fderiv ℝ (normalThinMap4D ρ) z).comp
      (fderiv ℝ (normalThinMap4DInv ρ) (normalThinMap4D ρ z)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hcomp := (h1.comp (normalThinMap4D ρ z) hd2.hasFDerivAt).fderiv
    have hid : normalThinMap4D ρ ∘ normalThinMap4DInv ρ = id :=
      funext (normalThinMap4D_right_inv hρ_pos)
    rw [hid] at hcomp
    exact hcomp.symm.trans (hasFDerivAt_id _).fderiv
  exact ⟨Function.LeftInverse.injective (fun v => by
      change ((fderiv ℝ (normalThinMap4DInv ρ) (normalThinMap4D ρ z)).comp
        (fderiv ℝ (normalThinMap4D ρ) z)) v = v
      rw [hleft]; rfl),
    Function.RightInverse.surjective (fun v => by
      change ((fderiv ℝ (normalThinMap4D ρ) z).comp
        (fderiv ℝ (normalThinMap4DInv ρ) (normalThinMap4D ρ z))) v = v
      rw [hright]; rfl)⟩

lemma normalThinMap4D_maps_handle {ρ : Euc 2 → ℝ} (hρ_pos : ∀ u, 0 < ρ u)
    (hρ_le1 : ∀ u, ρ u ≤ 1) (p : StandardHandle) :
    ∃ q : StandardHandle,
      normalThinMap4D ρ (handleToEuc4 p) = handleToEuc4 q ∧
      (p ∈ handleInterior → q ∈ handleInterior) := by
  have hv_le : ‖ρ p.1.1 • p.2.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos p.1.1)]
    have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    nlinarith [hρ_le1 p.1.1, norm_nonneg (p.2 : Euc 2)]
  refine ⟨(p.1, ⟨ρ p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr hv_le⟩), ?_, ?_⟩
  · simp [normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro ⟨hp1, hp2⟩
    refine ⟨hp1, mem_ball_zero_iff.mpr ?_⟩
    change ‖ρ p.1.1 • p.2.1‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos p.1.1)]
    have h2 : ‖(p.2 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp2
    nlinarith [hρ_le1 p.1.1, norm_nonneg (p.2 : Euc 2)]

/-- Smooth normal-bundle thinning of a `CInfFramedDisc` by `ρ : Euc 2 → (0, 1]` with `ρ = 1` on `S¹`. -/
def thinCInfFramedDisc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (ρ : Euc 2 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ u, 0 < ρ u) (hρ_le1 : ∀ u, ρ u ≤ 1)
    (hρ_bdy : ∀ u, ‖u‖ = 1 → ρ u = 1) :
    CInfFramedDisc b :=
  reframeCInfFramedDisc D hD_bij (normalThinMap4D ρ) (contDiff_normalThinMap4D hρ)
    (fun p => by
      unfold normalThinMap4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only
      rw [hρ_bdy _ (mem_sphere_zero_iff_norm.mp p.2), one_smul])
    (normalThinMap4D_maps_handle hρ_pos hρ_le1)
    (fun p => bijective_fderiv_normalThinMap4D hρ hρ_pos (handleToEuc4 p))

end ReframingAndThinning

/-! ## Section 3: Radial Weierstrass-`arctan` Smooth Angle Lift and `GL⁺(2, ℝ)` Deformation -/

section SmoothAngleLiftAndGL2Deform

/-- Explicit `C^∞` angle on the slit circle `S¹ \ {(-1, 0)}` via Weierstrass substitution:
`θ(w) = 2 * arctan(w₁ / (1 + w₀))`. -/
def boostSlitAngle (w : Euc 2) : ℝ :=
  2 * Real.arctan (w 1 / (1 + w 0))

lemma contDiffAt_boostSlitAngle {w : Euc 2} (hw : -1 < w 0) :
    ContDiffAt ℝ ∞ boostSlitAngle w := by
  unfold boostSlitAngle
  have hden : (1 : ℝ) + w 0 ≠ 0 := by linarith
  have h0 : ContDiffAt ℝ ∞ (fun z : Euc 2 => z 0) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun z : Euc 2 => z 1) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  exact contDiffAt_const.mul
    (Real.contDiff_arctan.contDiffAt.comp _ (h1.div (contDiffAt_const.add h0) hden))

lemma cos_sin_boostSlitAngle {w : Euc 2} (hnorm : ‖w‖ = 1) (hw0 : -1 < w 0) :
    Real.cos (boostSlitAngle w) = w 0 ∧ Real.sin (boostSlitAngle w) = w 1 := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hden : 0 < 1 + w 0 := by linarith
  set t : ℝ := w 1 / (1 + w 0)
  have h1t2 : 1 + t ^ 2 = 2 / (1 + w 0) := by
    dsimp only [t]
    field_simp [hden.ne']
    nlinarith
  have hpos1t2 : 0 < 1 + t ^ 2 := by positivity
  have hcos_a : Real.cos (Real.arctan t) = (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [Real.cos_arctan, inv_eq_one_div]
  have hsin_a : Real.sin (Real.arctan t) = t / Real.sqrt (1 + t ^ 2) := Real.sin_arctan t
  have hsqrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos1t2.le
  constructor
  · unfold boostSlitAngle
    rw [Real.cos_two_mul, hcos_a, inv_pow, hsqrt_sq, h1t2]
    field_simp [hden.ne']
    ring
  · unfold boostSlitAngle
    rw [Real.sin_two_mul, hsin_a, hcos_a]
    have hmul : 2 * (t / Real.sqrt (1 + t ^ 2)) * (Real.sqrt (1 + t ^ 2))⁻¹ =
        2 * t / (1 + t ^ 2) := by
      have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1t2).ne'
      field_simp [hne]
      rw [hsqrt_sq]
    rw [hmul, h1t2]
    dsimp only [t]
    field_simp [hden.ne']

/-- Complex-multiplication quotient `q₂ * conj(q₁)` in `Euc 2`. -/
def boostUnitDiv (q₂ q₁ : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![q₂ 0 * q₁ 0 + q₂ 1 * q₁ 1, q₂ 1 * q₁ 0 - q₂ 0 * q₁ 1]

lemma contDiff_boostUnitDiv :
    ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => boostUnitDiv p.1 p.2) := by
  have hf (i : Fin 2) : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hs (i : Fin 2) : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => p.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((hf 0).mul (hs 0)).add ((hf 1).mul (hs 1))
  · exact ((hf 1).mul (hs 0)).sub ((hf 0).mul (hs 1))

lemma boostUnitDiv_norm {q₂ q₁ : Euc 2} (h₂ : ‖q₂‖ = 1) (h₁ : ‖q₁‖ = 1) :
    ‖boostUnitDiv q₂ q₁‖ = 1 := by
  have hs1 : q₁ 0 ^ 2 + q₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h₁
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hs2 : q₂ 0 ^ 2 + q₂ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h₂
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsq : ‖boostUnitDiv q₂ q₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [boostUnitDiv, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  nlinarith [norm_nonneg (boostUnitDiv q₂ q₁)]

lemma boostUnitDiv_fst_pos {q₂ q₁ : Euc 2} (h₂ : ‖q₂‖ = 1) (h₁ : ‖q₁‖ = 1)
    (hdist : ‖q₂ - q₁‖ < 1) :
    0 < (boostUnitDiv q₂ q₁) 0 := by
  have hs1 : q₁ 0 ^ 2 + q₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h₁
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hs2 : q₂ 0 ^ 2 + q₂ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h₂
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hdsq : (q₂ 0 - q₁ 0) ^ 2 + (q₂ 1 - q₁ 1) ^ 2 < 1 := by
    have h1 : ‖q₂ - q₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg (q₂ - q₁)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  change 0 < q₂ 0 * q₁ 0 + q₂ 1 * q₁ 1
  nlinarith

/-- **Radial Weierstrass-`arctan` Smooth Angle Lift**:
Every `C^∞` unit-vector field `q : Euc 2 → S¹` on an open neighborhood `U` of a compact convex
set `C` containing `0` lifts to a `C^∞` angle `θ : Euc 2 → ℝ` on an open neighborhood `V ⊆ U`
of `C` with `q x = (cos (θ x), sin (θ x))` everywhere on `V`. -/
theorem exists_smooth_angle_lift_convex_Boost
    {C U : Set (Euc 2)} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) (h0C : (0 : Euc 2) ∈ C)
    (hU_open : IsOpen U) (hCU : C ⊆ U)
    {q : Euc 2 → Euc 2} (hq_cd : ContDiffOn ℝ ∞ q U) (hq_unit : ∀ x ∈ U, ‖q x‖ = 1) :
    ∃ (V : Set (Euc 2)) (θ : Euc 2 → ℝ),
      IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ θ V ∧
      ∀ x ∈ V, q x = WithLp.toLp 2 ![Real.cos (θ x), Real.sin (θ x)] := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hC_cpt.exists_thickening_subset_open hU_open hCU
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  let V : Set (Euc 2) := Metric.thickening r C
  let K : Set (Euc 2) := Metric.cthickening r C
  have hV_open : IsOpen V := Metric.isOpen_thickening
  have hCV : C ⊆ V := Metric.self_subset_thickening hr_pos C
  have hVK : V ⊆ K := Metric.thickening_subset_cthickening r C
  have hr_lt : r < r₀ := half_lt_self hr₀_pos
  have hKU : K ⊆ U :=
    (Metric.cthickening_subset_thickening' hr₀_pos hr_lt C).trans hr₀_sub
  have hVU : V ⊆ U := hVK.trans hKU
  have hK_cpt : IsCompact K := hC_cpt.cthickening
  -- `V` is star-shaped around `0` because `C` is convex and contains `0`.
  have hV_star : ∀ x ∈ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ V := by
    intro x hx t ⟨ht0, ht1⟩
    obtain ⟨c, hcC, hxc⟩ := Metric.mem_thickening_iff.mp hx
    have htcC : t • c ∈ C := by
      have h := hC_conv h0C hcC (sub_nonneg.mpr ht1) ht0 (by ring)
      simpa using h
    refine Metric.mem_thickening_iff.mpr ⟨t • c, htcC, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [dist_eq_norm] at hxc
    nlinarith [norm_nonneg (x - c)]
  -- Uniform continuity of `q` on compact `K`.
  have hq_uc : UniformContinuousOn q K :=
    hK_cpt.uniformContinuousOn_of_continuous (hq_cd.continuousOn.mono hKU)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hq_uc 1 zero_lt_one
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : Euc 2)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx =>
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R / δ)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_max_right N₀ 1
    exact Nat.cast_pos.mpr (by omega)
  have hRN_lt : R / (N : ℝ) < δ := by
    have h1 : R / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1))
    rw [div_lt_iff₀ hN_pos]
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Choose initial angle `θ₀` for `q 0`.
  have hq0_norm : ‖q 0‖ = 1 := hq_unit 0 (hCU h0C)
  have hθ₀_ex : ∃ θ₀ : ℝ, q 0 = WithLp.toLp 2 ![Real.cos θ₀, Real.sin θ₀] := by
    by_cases hneg : (q 0) 0 = -1
    · refine ⟨Real.pi, ?_⟩
      have hsq : (q 0) 0 ^ 2 + (q 0) 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hq0_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have h10 : (q 0) 1 = 0 := by nlinarith
      ext i; fin_cases i
      · simp [hneg]
      · simp [h10]
    · have hle : |(q 0) 0| ≤ 1 := by
        have := PiLp.norm_apply_le (q 0) 0
        rw [Real.norm_eq_abs, hq0_norm] at this; exact this
      have hgt : -1 < (q 0) 0 := lt_of_le_of_ne (abs_le.mp hle).1 (Ne.symm hneg)
      obtain ⟨hc, hs⟩ := cos_sin_boostSlitAngle hq0_norm hgt
      refine ⟨boostSlitAngle (q 0), ?_⟩
      ext i; fin_cases i
      · exact hc.symm
      · exact hs.symm
  obtain ⟨θ₀, hθ₀⟩ := hθ₀_ex
  -- Radial Weierstrass-`arctan` telescope.
  let stepPt (k : ℕ) (x : Euc 2) : Euc 2 := ((k : ℝ) / (N : ℝ)) • x
  let stepW (k : ℕ) (x : Euc 2) : Euc 2 :=
    boostUnitDiv (q (stepPt (k + 1) x)) (q (stepPt k x))
  let θ (x : Euc 2) : ℝ :=
    θ₀ + ∑ k ∈ Finset.range N, boostSlitAngle (stepW k x)
  have hstep_mem (k : ℕ) (hk : k ≤ N) {x : Euc 2} (hx : x ∈ V) : stepPt k x ∈ V := by
    refine hV_star x hx ((k : ℝ) / (N : ℝ)) ⟨by positivity, ?_⟩
    exact (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have hstepW_pos (k : ℕ) (hk : k < N) {x : Euc 2} (hx : x ∈ V) :
      0 < (stepW k x) 0 := by
    have hp1 : stepPt (k + 1) x ∈ V := hstep_mem (k + 1) hk hx
    have hp0 : stepPt k x ∈ V := hstep_mem k hk.le hx
    have hdist_pt : dist (stepPt (k + 1) x) (stepPt k x) < δ := by
      rw [dist_eq_norm]
      have hsub : stepPt (k + 1) x - stepPt k x = (1 / (N : ℝ)) • x := by
        dsimp only [stepPt]
        rw [← sub_smul]
        congr 1
        push_cast
        ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (1 / (N : ℝ)) * ‖x‖ ≤ (1 / (N : ℝ)) * R :=
            mul_le_mul_of_nonneg_left (hK_norm x (hVK hx)) (by positivity)
        _ = R / (N : ℝ) := by ring
        _ < δ := hRN_lt
    have hdist_q : ‖q (stepPt (k + 1) x) - q (stepPt k x)‖ < 1 := by
      simpa [dist_eq_norm] using hδ_uc (stepPt (k + 1) x) (hVK hp1) (stepPt k x) (hVK hp0) hdist_pt
    exact boostUnitDiv_fst_pos (hq_unit _ (hVU hp1)) (hq_unit _ (hVU hp0)) hdist_q
  refine ⟨V, θ, hV_open, hCV, hVU, ?_, ?_⟩
  · -- `ContDiffOn ℝ ∞ θ V`
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    refine contDiffAt_const.add (ContDiffAt.sum fun k hk => ?_)
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hp1_cd : ContDiffAt ℝ ∞ (fun y => q (stepPt (k + 1) y)) x :=
      (hq_cd.contDiffAt (hU_open.mem_nhds (hVU (hstep_mem (k + 1) hk_lt hx)))).comp x
        (contDiff_id.const_smul (((k + 1 : ℕ) : ℝ) / (N : ℝ))).contDiffAt
    have hp0_cd : ContDiffAt ℝ ∞ (fun y => q (stepPt k y)) x :=
      (hq_cd.contDiffAt (hU_open.mem_nhds (hVU (hstep_mem k hk_lt.le hx)))).comp x
        (contDiff_id.const_smul ((k : ℝ) / (N : ℝ))).contDiffAt
    have hW_cd : ContDiffAt ℝ ∞ (stepW k) x :=
      contDiff_boostUnitDiv.contDiffAt.comp x (hp1_cd.prodMk hp0_cd)
    have hpos : -1 < (stepW k x) 0 := by linarith [hstepW_pos k hk_lt hx]
    exact (contDiffAt_boostSlitAngle hpos).comp x hW_cd
  · -- Telescoping product on `m = 0, ..., N`
    intro x hx
    have hind : ∀ m : ℕ, m ≤ N →
        q (stepPt m x) = WithLp.toLp 2
          ![Real.cos (θ₀ + ∑ k ∈ Finset.range m, boostSlitAngle (stepW k x)),
            Real.sin (θ₀ + ∑ k ∈ Finset.range m, boostSlitAngle (stepW k x))] := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa [stepPt] using hθ₀
      | succ m ih =>
        intro hm
        have hm_lt : m < N := hm
        have hprev := ih hm_lt.le
        set φm : ℝ := θ₀ + ∑ k ∈ Finset.range m, boostSlitAngle (stepW k x)
        set α : ℝ := boostSlitAngle (stepW m x)
        have hsum_eq : θ₀ + ∑ k ∈ Finset.range (m + 1), boostSlitAngle (stepW k x) = φm + α := by
          rw [Finset.sum_range_succ]; dsimp only [φm, α]; ring
        rw [hsum_eq]
        set a : Euc 2 := q (stepPt m x)
        set b : Euc 2 := q (stepPt (m + 1) x)
        have ha_norm : ‖a‖ = 1 := hq_unit _ (hVU (hstep_mem m hm_lt.le hx))
        have hb_norm : ‖b‖ = 1 := hq_unit _ (hVU (hstep_mem (m + 1) hm_lt hx))
        have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) ha_norm
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have ha0 : Real.cos φm = a 0 := (congrArg (fun z : Euc 2 => z 0) hprev).symm
        have ha1 : Real.sin φm = a 1 := (congrArg (fun z : Euc 2 => z 1) hprev).symm
        have hw_norm : ‖stepW m x‖ = 1 := boostUnitDiv_norm hb_norm ha_norm
        have hw_pos : -1 < (stepW m x) 0 := by linarith [hstepW_pos m hm_lt hx]
        obtain ⟨hca, hsa⟩ := cos_sin_boostSlitAngle hw_norm hw_pos
        have hca' : Real.cos α = b 0 * a 0 + b 1 * a 1 := hca
        have hsa' : Real.sin α = b 1 * a 0 - b 0 * a 1 := hsa
        ext i; fin_cases i
        · change b 0 = Real.cos (φm + α)
          rw [Real.cos_add, ha0, ha1, hca', hsa']
          calc b 0 = b 0 * (a 0 ^ 2 + a 1 ^ 2) := by rw [ha_sq, mul_one]
            _ = a 0 * (b 0 * a 0 + b 1 * a 1) - a 1 * (b 1 * a 0 - b 0 * a 1) := by ring
        · change b 1 = Real.sin (φm + α)
          rw [Real.sin_add, ha0, ha1, hca', hsa']
          calc b 1 = b 1 * (a 0 ^ 2 + a 1 ^ 2) := by rw [ha_sq, mul_one]
            _ = a 1 * (b 0 * a 0 + b 1 * a 1) + a 0 * (b 1 * a 0 - b 0 * a 1) := by ring
    have hN_pt : stepPt N x = x := by
      dsimp only [stepPt]
      rw [div_self hN_pos.ne', one_smul]
    simpa [hN_pt, θ] using hind N le_rfl

/-- Explicit `2D` rotation `(cos α * w 0 - sin α * w 1, sin α * w 0 + cos α * w 1)`. -/
def boostRot2D (α : ℝ) (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos α * w 0 - Real.sin α * w 1, Real.sin α * w 0 + Real.cos α * w 1]

lemma boostRot2D_zero (w : Euc 2) : boostRot2D 0 w = w := by
  ext i; fin_cases i <;> simp [boostRot2D]

lemma boostRot2D_add (α β : ℝ) (w : Euc 2) :
    boostRot2D α (boostRot2D β w) = boostRot2D (α + β) w := by
  ext i; fin_cases i
  · change Real.cos α * (Real.cos β * w 0 - Real.sin β * w 1) -
        Real.sin α * (Real.sin β * w 0 + Real.cos β * w 1) =
        Real.cos (α + β) * w 0 - Real.sin (α + β) * w 1
    rw [Real.cos_add, Real.sin_add]
    ring
  · change Real.sin α * (Real.cos β * w 0 - Real.sin β * w 1) +
        Real.cos α * (Real.sin β * w 0 + Real.cos β * w 1) =
        Real.sin (α + β) * w 0 + Real.cos (α + β) * w 1
    rw [Real.cos_add, Real.sin_add]
    ring

lemma contDiff_boostRot2D :
    ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => boostRot2D p.1 p.2) := by
  have hα : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.1) := contDiff_fst
  have hw0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hw1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((Real.contDiff_cos.comp hα).mul hw0).sub ((Real.contDiff_sin.comp hα).mul hw1)
  · exact ((Real.contDiff_sin.comp hα).mul hw0).add ((Real.contDiff_cos.comp hα).mul hw1)

private def boostUpperTri2D (a b d : ℝ) (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![a * w 0 + b * w 1, d * w 1]

private lemma contDiff_boostUpperTri2D :
    ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × Euc 2 => boostUpperTri2D p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have ha : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × Euc 2 => p.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have hb : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × Euc 2 => p.1.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hd : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × Euc 2 => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hw0 : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hw1 : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (ha.mul hw0).add (hb.mul hw1)
  · exact hd.mul hw1

private lemma contDiffAt_comp_pair {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : F₁ → F₂ → G} {a : E → F₁} {b : E → F₂} {x : E}
    (hΦ : ContDiffAt ℝ ∞ (fun q : F₁ × F₂ => Φ q.1 q.2) (a x, b x))
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun p => Φ (a p) (b p)) x :=
  ContDiffAt.comp (g := fun q : F₁ × F₂ => Φ q.1 q.2) x hΦ (ha.prodMk hb)

/-- **Smooth `GL⁺(2, ℝ)` Gram-Schmidt Deformation to the Identity**:
Given any `C^∞` column-vector frame `(v₁, v₂)` with strictly positive determinant on an open
neighborhood `U` of a compact convex set `C` containing `0`, builds an open `V` (`C ⊆ V ⊆ U`)
and a `C^∞` linear homotopy `H : ℝ → Euc 2 → Euc 2 → Euc 2` with `H 0 u w = w`,
`H 1 u w = w 0 • v₁ u + w 1 • v₂ u`, and `w ↦ H t u w` bijective for every `t ∈ [0, 1], u ∈ V`. -/
theorem exists_smooth_gl2Pos_deform_Boost
    {C U : Set (Euc 2)} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) (h0C : (0 : Euc 2) ∈ C)
    (hU_open : IsOpen U) (hCU : C ⊆ U)
    {v₁ v₂ : Euc 2 → Euc 2}
    (hv₁_cd : ContDiffOn ℝ ∞ v₁ U) (hv₂_cd : ContDiffOn ℝ ∞ v₂ U)
    (hdet_pos : ∀ u ∈ U, 0 < v₁ u 0 * v₂ u 1 - v₁ u 1 * v₂ u 0) :
    ∃ (V : Set (Euc 2)) (H : ℝ → Euc 2 → Euc 2 → Euc 2),
      IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => H p.1.1 p.1.2 p.2) ((Set.univ ×ˢ V) ×ˢ Set.univ) ∧
      (∀ u ∈ V, ∀ w : Euc 2, H 0 u w = w) ∧
      (∀ u ∈ V, ∀ w : Euc 2, H 1 u w = w 0 • v₁ u + w 1 • v₂ u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ V, Function.Bijective (H t u)) ∧
      (∀ t u, ∀ a b : Euc 2, H t u (a + b) = H t u a + H t u b) ∧
      (∀ t u (c : ℝ) (a : Euc 2), H t u (c • a) = c • H t u a) := by
  have hv₁_ne : ∀ u ∈ U, v₁ u ≠ 0 := by
    intro u hu h0
    have hd := hdet_pos u hu
    simp [h0] at hd
  let q (u : Euc 2) : Euc 2 := ‖v₁ u‖⁻¹ • v₁ u
  have hq_cd : ContDiffOn ℝ ∞ q U := by
    intro u hu
    have hv1_at : ContDiffAt ℝ ∞ v₁ u := hv₁_cd.contDiffAt (hU_open.mem_nhds hu)
    have hnorm_at : ContDiffAt ℝ ∞ (fun y => ‖v₁ y‖) u :=
      (contDiffAt_norm ℝ (hv₁_ne u hu)).comp u hv1_at
    exact ((hnorm_at.inv (norm_ne_zero_iff.mpr (hv₁_ne u hu))).smul hv1_at).contDiffWithinAt
  have hq_unit : ∀ u ∈ U, ‖q u‖ = 1 := fun u hu => by
    dsimp only [q]
    have hpos : 0 < ‖v₁ u‖ := norm_pos_iff.mpr (hv₁_ne u hu)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, θ, hV_open, hCV, hVU, hθ_cd, hθ_eq⟩ :=
    exists_smooth_angle_lift_convex_Boost hC_cpt hC_conv h0C hU_open hCU hq_cd hq_unit
  let r₁₁ (u : Euc 2) : ℝ := ‖v₁ u‖
  let r₁₂ (u : Euc 2) : ℝ := q u 0 * v₂ u 0 + q u 1 * v₂ u 1
  let r₂₂ (u : Euc 2) : ℝ := -(q u 1) * v₂ u 0 + q u 0 * v₂ u 1
  have hr₂₂_pos : ∀ u ∈ U, 0 < r₂₂ u := fun u hu => by
    have hpos : 0 < ‖v₁ u‖ := norm_pos_iff.mpr (hv₁_ne u hu)
    have heq : r₂₂ u = (v₁ u 0 * v₂ u 1 - v₁ u 1 * v₂ u 0) / ‖v₁ u‖ := by
      change -((‖v₁ u‖⁻¹ • v₁ u) 1) * v₂ u 0 + (‖v₁ u‖⁻¹ • v₁ u) 0 * v₂ u 1 = _
      change -(‖v₁ u‖⁻¹ * v₁ u 1) * v₂ u 0 + (‖v₁ u‖⁻¹ * v₁ u 0) * v₂ u 1 = _
      field_simp [hpos.ne']
      ring
    rw [heq]
    exact div_pos (hdet_pos u hu) hpos
  let Rmap (t : ℝ) (u : Euc 2) (w : Euc 2) : Euc 2 :=
    boostUpperTri2D ((1 - t) + t * r₁₁ u) (t * r₁₂ u) ((1 - t) + t * r₂₂ u) w
  let H (t : ℝ) (u : Euc 2) (w : Euc 2) : Euc 2 :=
    boostRot2D (t * θ u) (Rmap t u w)
  refine ⟨V, H, hV_open, hCV, hVU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of `H`
    intro ⟨⟨t, u⟩, w⟩ ⟨⟨_, huV⟩, _⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have huU : u ∈ U := hVU huV
    have hU_nhds : U ∈ 𝓝 u := hU_open.mem_nhds huU
    have hV_nhds : V ∈ 𝓝 u := hV_open.mem_nhds huV
    have hv1_at : ContDiffAt ℝ ∞ v₁ u := hv₁_cd.contDiffAt hU_nhds
    have hv2_at : ContDiffAt ℝ ∞ v₂ u := hv₂_cd.contDiffAt hU_nhds
    have hq_at : ContDiffAt ℝ ∞ q u := hq_cd.contDiffAt hU_nhds
    have hθ_at : ContDiffAt ℝ ∞ θ u := hθ_cd.contDiffAt hV_nhds
    have hr11_at : ContDiffAt ℝ ∞ r₁₁ u := (contDiffAt_norm ℝ (hv₁_ne u huU)).comp u hv1_at
    have hq0_at : ContDiffAt ℝ ∞ (fun y => q y 0) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp u hq_at
    have hq1_at : ContDiffAt ℝ ∞ (fun y => q y 1) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp u hq_at
    have hv20_at : ContDiffAt ℝ ∞ (fun y => v₂ y 0) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp u hv2_at
    have hv21_at : ContDiffAt ℝ ∞ (fun y => v₂ y 1) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp u hv2_at
    have hr12_at : ContDiffAt ℝ ∞ r₁₂ u := (hq0_at.mul hv20_at).add (hq1_at.mul hv21_at)
    have hr22_at : ContDiffAt ℝ ∞ r₂₂ u := ((hq1_at.neg).mul hv20_at).add (hq0_at.mul hv21_at)
    have hpt_t : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => p.1.1) ((t, u), w) :=
      contDiffAt_fst.comp ((t, u), w) contDiffAt_fst
    have hpt_u : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => p.1.2) ((t, u), w) :=
      contDiffAt_snd.comp ((t, u), w) contDiffAt_fst
    have h_u_comp {f : Euc 2 → ℝ} (hf : ContDiffAt ℝ ∞ f u) :
        ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => f p.1.2) ((t, u), w) :=
      hf.comp ((t, u), w) hpt_u
    have hα_at : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => p.1.1 * θ p.1.2) ((t, u), w) :=
      hpt_t.mul (h_u_comp hθ_at)
    have ha_at : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => (1 - p.1.1) + p.1.1 * r₁₁ p.1.2) ((t, u), w) :=
      ((contDiffAt_const (c := (1 : ℝ))).sub hpt_t).add (hpt_t.mul (h_u_comp hr11_at))
    have hb_at : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => p.1.1 * r₁₂ p.1.2) ((t, u), w) :=
      hpt_t.mul (h_u_comp hr12_at)
    have hd_at : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => (1 - p.1.1) + p.1.1 * r₂₂ p.1.2) ((t, u), w) :=
      ((contDiffAt_const (c := (1 : ℝ))).sub hpt_t).add (hpt_t.mul (h_u_comp hr22_at))
    have hR_at : ContDiffAt ℝ ∞ (fun p : (ℝ × Euc 2) × Euc 2 => Rmap p.1.1 p.1.2 p.2) ((t, u), w) :=
      contDiffAt_comp_pair
        (Φ := fun q : (ℝ × ℝ) × ℝ => fun z : Euc 2 => boostUpperTri2D q.1.1 q.1.2 q.2 z)
        contDiff_boostUpperTri2D.contDiffAt ((ha_at.prodMk hb_at).prodMk hd_at) contDiffAt_snd
    exact contDiffAt_comp_pair (Φ := boostRot2D) contDiff_boostRot2D.contDiffAt hα_at hR_at
  · -- `H 0 u w = w`
    intro u _ w
    dsimp only [H, Rmap, boostUpperTri2D]
    rw [zero_mul, boostRot2D_zero]
    ext i; fin_cases i <;> simp
  · -- `H 1 u w = w 0 • v₁ u + w 1 • v₂ u`
    intro u huV w
    have huU : u ∈ U := hVU huV
    have hqθ := hθ_eq u huV
    have hc : Real.cos (θ u) = q u 0 := (congrArg (fun z : Euc 2 => z 0) hqθ).symm
    have hs : Real.sin (θ u) = q u 1 := (congrArg (fun z : Euc 2 => z 1) hqθ).symm
    have hq_sq : q u 0 ^ 2 + q u 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (hq_unit u huU)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hv1_0 : r₁₁ u * q u 0 = v₁ u 0 := by
      change ‖v₁ u‖ * (‖v₁ u‖⁻¹ * v₁ u 0) = v₁ u 0
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv₁_ne u huU)), one_mul]
    have hv1_1 : r₁₁ u * q u 1 = v₁ u 1 := by
      change ‖v₁ u‖ * (‖v₁ u‖⁻¹ * v₁ u 1) = v₁ u 1
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv₁_ne u huU)), one_mul]
    dsimp only [H, Rmap, boostUpperTri2D, boostRot2D]
    rw [one_mul, hc, hs]
    ext i; fin_cases i
    · change q u 0 * (((1 - 1) + 1 * r₁₁ u) * w 0 + (1 * r₁₂ u) * w 1) -
          q u 1 * (((1 - 1) + 1 * r₂₂ u) * w 1) = w 0 * v₁ u 0 + w 1 * v₂ u 0
      dsimp only [r₁₂, r₂₂]
      calc q u 0 * (((1 - 1) + 1 * r₁₁ u) * w 0 + (1 * (q u 0 * v₂ u 0 + q u 1 * v₂ u 1)) * w 1) -
            q u 1 * (((1 - 1) + 1 * (-(q u 1) * v₂ u 0 + q u 0 * v₂ u 1)) * w 1)
          = w 0 * (r₁₁ u * q u 0) + w 1 * v₂ u 0 * (q u 0 ^ 2 + q u 1 ^ 2) := by ring
        _ = w 0 * v₁ u 0 + w 1 * v₂ u 0 := by rw [hv1_0, hq_sq, mul_one]
    · change q u 1 * (((1 - 1) + 1 * r₁₁ u) * w 0 + (1 * r₁₂ u) * w 1) +
          q u 0 * (((1 - 1) + 1 * r₂₂ u) * w 1) = w 0 * v₁ u 1 + w 1 * v₂ u 1
      dsimp only [r₁₂, r₂₂]
      calc q u 1 * (((1 - 1) + 1 * r₁₁ u) * w 0 + (1 * (q u 0 * v₂ u 0 + q u 1 * v₂ u 1)) * w 1) +
            q u 0 * (((1 - 1) + 1 * (-(q u 1) * v₂ u 0 + q u 0 * v₂ u 1)) * w 1)
          = w 0 * (r₁₁ u * q u 1) + w 1 * v₂ u 1 * (q u 0 ^ 2 + q u 1 ^ 2) := by ring
        _ = w 0 * v₁ u 1 + w 1 * v₂ u 1 := by rw [hv1_1, hq_sq, mul_one]
  · -- Bijectivity for `t ∈ [0, 1], u ∈ V`
    intro t ⟨ht0, ht1⟩ u huV
    have huU : u ∈ U := hVU huV
    have ha_pos : 0 < (1 - t) + t * r₁₁ u := by
      have hr1 : 0 < r₁₁ u := norm_pos_iff.mpr (hv₁_ne u huU)
      by_cases ht : t = 0
      · subst ht; norm_num
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    have hd_pos : 0 < (1 - t) + t * r₂₂ u := by
      have hr2 : 0 < r₂₂ u := hr₂₂_pos u huU
      by_cases ht : t = 0
      · subst ht; norm_num
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    set a := (1 - t) + t * r₁₁ u
    set b := t * r₁₂ u
    set d := (1 - t) + t * r₂₂ u
    let Rinv (z : Euc 2) : Euc 2 :=
      WithLp.toLp 2 ![(z 0 - b * (z 1 / d)) / a, z 1 / d]
    let Hinv (y : Euc 2) : Euc 2 := Rinv (boostRot2D (-(t * θ u)) y)
    refine ⟨Function.LeftInverse.injective (g := Hinv) fun w => ?_,
      Function.RightInverse.surjective (g := Hinv) fun y => ?_⟩
    · dsimp only [Hinv, H]
      rw [boostRot2D_add, neg_add_cancel, boostRot2D_zero]
      ext i; fin_cases i
      · change ((a * w 0 + b * w 1) - b * ((d * w 1) / d)) / a = w 0
        field_simp [ha_pos.ne', hd_pos.ne']
        ring
      · change (d * w 1) / d = w 1
        field_simp [hd_pos.ne']
    · dsimp only [Hinv, H]
      have hRR : Rmap t u (Rinv (boostRot2D (-(t * θ u)) y)) = boostRot2D (-(t * θ u)) y := by
        set z := boostRot2D (-(t * θ u)) y
        ext i; fin_cases i
        · change a * ((z 0 - b * (z 1 / d)) / a) + b * (z 1 / d) = z 0
          field_simp [ha_pos.ne', hd_pos.ne']
          ring
        · change d * (z 1 / d) = z 1
          field_simp [hd_pos.ne']
      rw [hRR, boostRot2D_add, add_neg_cancel, boostRot2D_zero]
  · -- Additivity in `w`
    intro t u a b
    ext i; fin_cases i
    · change Real.cos (t * θ u) * (((1 - t) + t * r₁₁ u) * (a 0 + b 0) + (t * r₁₂ u) * (a 1 + b 1)) -
        Real.sin (t * θ u) * (((1 - t) + t * r₂₂ u) * (a 1 + b 1)) =
        (Real.cos (t * θ u) * (((1 - t) + t * r₁₁ u) * a 0 + (t * r₁₂ u) * a 1) -
          Real.sin (t * θ u) * (((1 - t) + t * r₂₂ u) * a 1)) +
        (Real.cos (t * θ u) * (((1 - t) + t * r₁₁ u) * b 0 + (t * r₁₂ u) * b 1) -
          Real.sin (t * θ u) * (((1 - t) + t * r₂₂ u) * b 1))
      ring
    · change Real.sin (t * θ u) * (((1 - t) + t * r₁₁ u) * (a 0 + b 0) + (t * r₁₂ u) * (a 1 + b 1)) +
        Real.cos (t * θ u) * (((1 - t) + t * r₂₂ u) * (a 1 + b 1)) =
        (Real.sin (t * θ u) * (((1 - t) + t * r₁₁ u) * a 0 + (t * r₁₂ u) * a 1) +
          Real.cos (t * θ u) * (((1 - t) + t * r₂₂ u) * a 1)) +
        (Real.sin (t * θ u) * (((1 - t) + t * r₁₁ u) * b 0 + (t * r₁₂ u) * b 1) +
          Real.cos (t * θ u) * (((1 - t) + t * r₂₂ u) * b 1))
      ring
  · -- Homogeneity in `w`
    intro t u c a
    ext i; fin_cases i
    · change Real.cos (t * θ u) * (((1 - t) + t * r₁₁ u) * (c * a 0) + (t * r₁₂ u) * (c * a 1)) -
        Real.sin (t * θ u) * (((1 - t) + t * r₂₂ u) * (c * a 1)) =
        c * (Real.cos (t * θ u) * (((1 - t) + t * r₁₁ u) * a 0 + (t * r₁₂ u) * a 1) -
          Real.sin (t * θ u) * (((1 - t) + t * r₂₂ u) * a 1))
      ring
    · change Real.sin (t * θ u) * (((1 - t) + t * r₁₁ u) * (c * a 0) + (t * r₁₂ u) * (c * a 1)) +
        Real.cos (t * θ u) * (((1 - t) + t * r₂₂ u) * (c * a 1)) =
        c * (Real.sin (t * θ u) * (((1 - t) + t * r₁₁ u) * a 0 + (t * r₁₂ u) * a 1) +
          Real.cos (t * θ u) * (((1 - t) + t * r₂₂ u) * a 1))
      ring

end SmoothAngleLiftAndGL2Deform

/-! ## Section 4: Boundary-Collar Embedding & `Stage3FramingPushoutTubes` Constructor -/

section BoundaryCollarAndPushoutTubes

/-- Norm-split identity for `euc4ToEuc2Prod`. -/
private lemma euc4_norm_sub_eq_prod (z₁ z₂ : Euc4) :
    ‖z₁ - z₂‖ ^ 2 = ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [euc4ToEuc2Prod, mkEuc2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Uniform Boundary-Collar & Interior Tube Embedding Parameters**:
For any `A : Stage3CassonGeometricData P δ`, index `i`, compact `C_keep ⊆ ClosedD2` containing
`S¹` and avoiding all double points of `A.F` on disc `i`, and any open neighborhood `U_vor` of
`((A.F i).core '' C_keep) ∪ Set.range (P.boundary i).map`, there exist `δ_bdy ∈ (0, 1/4)` and
`c₀ ∈ (0, 1/4]` such that for EVERY `0 < c ≤ c₀`, on the extended tube domain
`Ω := {(u, w) | u ∈ C_keep ∩ OpenD2 ∧ ‖w‖ < boostTubeRadius c δ_bdy u}`:
1. `(A.F i).extMap` is injective on `Ω`,
2. `(A.F i).extMap '' Ω ⊆ U_vor`,
3. `(A.F i).extMap '' Ω ⊆ (A.F i).framing '' handleInterior`,
4. `(A.F i).extMap z ∈ ⋃ j, Set.range (A.F j).core → (euc4ToEuc2Prod z).2 = 0` for all `z ∈ Ω`. -/
theorem exists_boundary_collar_tube_params_Boost
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) (i : ι)
    {C_keep : Set ClosedD2} (hC_cpt : IsCompact C_keep)
    (hC_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → u ∈ C_keep)
    (hC_clean : ∀ u ∈ C_keep, ∀ j (w : ClosedD2), (i, u) ≠ (j, w) → (A.F i).core u ≠ (A.F j).core w)
    {U_vor : Set M} (hU_open : IsOpen U_vor)
    (hU_sub : ((A.F i).core '' C_keep) ∪ Set.range (P.boundary i).map ⊆ U_vor) :
    ∃ (δ_bdy c₀ : ℝ), 0 < δ_bdy ∧ δ_bdy < 1 / 4 ∧ 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
      ∀ {c : ℝ}, 0 < c → c ≤ c₀ →
        let Ω : Set Euc4 := {z : Euc4 |
          (∃ u ∈ C_keep, u.1 = (euc4ToEuc2Prod z).1) ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c δ_bdy (euc4ToEuc2Prod z).1}
        Set.InjOn (A.F i).extMap Ω ∧
        (A.F i).extMap '' Ω ⊆ U_vor ∧
        (A.F i).extMap '' Ω ⊆ (A.F i).framing '' handleInterior ∧
        (∀ z ∈ Ω, (A.F i).extMap z ∈ (⋃ j, Set.range (A.F j).core) →
          (euc4ToEuc2Prod z).2 = 0) := by
  classical
  have hAtt_cpt : IsCompact (Set.univ : Set attachingRegion) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | p.1.1 ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_univ
  let K_core : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, (0 : Euc 2))) '' C_keep
  let K_bdy : Set Euc4 := (fun p : attachingRegion => handleToEuc4 p.1) '' Set.univ
  let K_all : Set Euc4 := K_core ∪ K_bdy
  have hK_core_cpt : IsCompact K_core :=
    hC_cpt.image (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMk continuous_const))
  have hK_bdy_cpt : IsCompact K_bdy :=
    hAtt_cpt.image (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
  have hK_all_cpt : IsCompact K_all := hK_core_cpt.union hK_bdy_cpt
  have hK_all_handle : ∀ z ∈ K_all, ∃ p : StandardHandle, handleToEuc4 p = z := by
    rintro z (⟨u, _, rfl⟩ | ⟨p, _, rfl⟩)
    · exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · exact ⟨p.1, rfl⟩
  have hK_all_bij : ∀ z ∈ K_all,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((A.F i).extMap z) ∘ (A.F i).extMap) z) := by
    intro z hz
    obtain ⟨p, rfl⟩ := hK_all_handle z hz
    exact A.F_bij i p
  have hK_all_img : (A.F i).extMap '' K_all = ((A.F i).core '' C_keep) ∪ Set.range (P.boundary i).map := by
    ext y
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩ | ⟨p, _, rfl⟩, rfl⟩
      · left; exact ⟨u, hu, ((A.F i).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
      · right; exact ⟨p, by rw [← (A.F i).agrees_boundary p, ← (A.F i).extMap_eq p.1]⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨euc2ProdToEuc4 (u.1, (0 : Euc 2)), Or.inl ⟨u, hu, rfl⟩,
          (A.F i).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)⟩
      · exact ⟨handleToEuc4 p.1, Or.inr ⟨p, mem_univ _, rfl⟩,
          ((A.F i).extMap_eq p.1).trans ((A.F i).agrees_boundary p)⟩
  -- Injectivity on `K_all`
  have hK_all_inj : Set.InjOn (A.F i).extMap K_all := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rcases hz₁ with ⟨u₁, hu₁, rfl⟩ | ⟨p₁, _, rfl⟩ <;>
    rcases hz₂ with ⟨u₂, hu₂, rfl⟩ | ⟨p₂, _, rfl⟩
    · have h1 : (A.F i).core u₁ = (A.F i).core u₂ := by
        change (A.F i).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (A.F i).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← (A.F i).extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩),
          ← (A.F i).extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact hEq
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        exact hC_clean u₁ hu₁ i u₂ (fun h => hne (Prod.mk.inj h).2) h1
      rw [hu_eq]
    · have h1 : (A.F i).core u₁ = (P.boundary i).map p₂ := by
        rw [← (A.F i).agrees_boundary p₂, ← (A.F i).extMap_eq p₂.1]
        change (A.F i).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← (A.F i).extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact hEq
      have hnorm1 : ‖(u₁ : Euc 2)‖ = 1 := by
        by_contra hne1
        have hlt1 : ‖(u₁ : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u₁.2) hne1
        have hint : (u₁, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ handleInterior :=
          ⟨mem_ball_zero_iff.mpr hlt1, mem_ball_self zero_lt_one⟩
        exact Set.disjoint_left.mp (A.F_int_disj_bdy i) ⟨_, hint, rfl⟩ ⟨p₂, h1.symm⟩
      let q₁ : attachingRegion := ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hnorm1⟩
      have hb_eq : (P.boundary i).map q₁ = (P.boundary i).map p₂ := by
        rw [← (A.F i).agrees_boundary q₁]; exact h1
      have hqp : q₁ = p₂ := (P.boundary i).isEmbedding.injective hb_eq
      exact congrArg (fun q : attachingRegion => handleToEuc4 q.1) hqp
    · have h1 : (A.F i).core u₂ = (P.boundary i).map p₁ := by
        rw [← (A.F i).agrees_boundary p₁, ← (A.F i).extMap_eq p₁.1]
        change (A.F i).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← (A.F i).extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact hEq.symm
      have hnorm2 : ‖(u₂ : Euc 2)‖ = 1 := by
        by_contra hne1
        have hlt1 : ‖(u₂ : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u₂.2) hne1
        have hint : (u₂, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ handleInterior :=
          ⟨mem_ball_zero_iff.mpr hlt1, mem_ball_self zero_lt_one⟩
        exact Set.disjoint_left.mp (A.F_int_disj_bdy i) ⟨_, hint, rfl⟩ ⟨p₁, h1.symm⟩
      let q₂ : attachingRegion := ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hnorm2⟩
      have hb_eq : (P.boundary i).map p₁ = (P.boundary i).map q₂ := by
        rw [← (A.F i).agrees_boundary q₂]; exact h1.symm
      have hpq : p₁ = q₂ := (P.boundary i).isEmbedding.injective hb_eq
      exact congrArg (fun q : attachingRegion => handleToEuc4 q.1) hpq
    · have hb_eq : (P.boundary i).map p₁ = (P.boundary i).map p₂ := by
        simpa only [(A.F i).extMap_eq p₁.1, (A.F i).agrees_boundary p₁,
          (A.F i).extMap_eq p₂.1, (A.F i).agrees_boundary p₂] using hEq
      have hpp : p₁ = p₂ := (P.boundary i).isEmbedding.injective hb_eq
      rw [hpp]
  -- Step 1: thickening injectivity around `K_all`
  obtain ⟨ε₁, hε₁_pos, hε₁_inj⟩ :=
    exists_injOn_thickening_of_bijective_fderiv_Boost (A.F i).contMDiff_extMap hK_all_cpt hK_all_inj hK_all_bij
  -- Step 2: thickening lands inside `U_vor`
  have hK_pre_U : K_all ⊆ (A.F i).extMap ⁻¹' U_vor := fun z hz =>
    hU_sub (hK_all_img ▸ ⟨z, hz, rfl⟩)
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ :=
    hK_all_cpt.exists_thickening_subset_open (hU_open.preimage (A.F i).contMDiff_extMap.continuous) hK_pre_U
  -- Step 3: thickening avoids `⋃ j ≠ i, Set.range (A.F j).core`
  let otherCores : Set M := ⋃ j : {j : ι // j ≠ i}, Set.range (A.F j.1).core
  have hother_cl : IsClosed otherCores := by
    have hlf : LocallyFinite (fun j : {j : ι // j ≠ i} => Set.range (A.F j.1).core) :=
      (A.FG_lf.subset fun j =>
        ((A.F j).range_core_subset).trans Set.subset_union_left).comp_injective Subtype.val_injective
    refine hlf.isClosed_iUnion fun j => ?_
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isCompact_range (A.F j.1).core.continuous).isClosed
  have hK_avoid_other : K_all ⊆ (A.F i).extMap ⁻¹' otherCoresᶜ := by
    intro z hz hmem
    obtain ⟨j, w, hw⟩ := Set.mem_iUnion.mp hmem
    have hy : (A.F i).extMap z ∈ ((A.F i).core '' C_keep) ∪ Set.range (P.boundary i).map :=
      hK_all_img ▸ ⟨z, hz, rfl⟩
    rcases hy with ⟨u, hu, hEq⟩ | ⟨p, hEq⟩
    · exact hC_clean u hu j.1 w (fun h => j.2 (Prod.mk.inj h).1.symm) (hEq.trans hw.symm)
    · exact Set.disjoint_left.mp (A.F_disj_bdy_ne j.1 i j.2)
        ((A.F j.1).range_core_subset ⟨w, rfl⟩) ⟨p, hEq.trans hw.symm⟩
  obtain ⟨ε₃, hε₃_pos, hε₃_sub⟩ :=
    hK_all_cpt.exists_thickening_subset_open
      (hother_cl.isOpen_compl.preimage (A.F i).contMDiff_extMap.continuous) hK_avoid_other
  -- Step 4: thickening avoids `(A.F i).core '' B_out`, where `B_out = ClosedD2 \ thickening (ε₁/2) C_keep`
  let B_out : Set ClosedD2 := {w : ClosedD2 | w.1 ∉ Metric.thickening (ε₁ / 2) (Subtype.val '' C_keep)}
  have hBout_cpt : IsCompact B_out := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed B_out :=
      (Metric.isOpen_thickening.preimage continuous_subtype_val).isClosed_compl
    exact hcl.isCompact
  have hBout_img_cl : IsClosed ((A.F i).core '' B_out) :=
    (hBout_cpt.image (A.F i).core.continuous).isClosed
  have hK_avoid_Bout : K_all ⊆ (A.F i).extMap ⁻¹' ((A.F i).core '' B_out)ᶜ := by
    intro z hz ⟨w, hwB, hwEq⟩
    have hw_notC : w ∉ C_keep := fun hwC =>
      hwB (Metric.self_subset_thickening (half_pos hε₁_pos) _ ⟨w, hwC, rfl⟩)
    have hy : (A.F i).extMap z ∈ ((A.F i).core '' C_keep) ∪ Set.range (P.boundary i).map :=
      hK_all_img ▸ ⟨z, hz, rfl⟩
    rcases hy with ⟨u, hu, hEq⟩ | ⟨p, hEq⟩
    · have hne : u ≠ w := fun h => hw_notC (h ▸ hu)
      exact hC_clean u hu i w (fun h => hne (Prod.mk.inj h).2) (hEq.trans hwEq.symm)
    · have hwn1 : ‖(w : Euc 2)‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp w.2) (fun h1 => hw_notC (hC_bdy w h1))
      have hint : (w, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ handleInterior :=
        ⟨mem_ball_zero_iff.mpr hwn1, mem_ball_self zero_lt_one⟩
      exact Set.disjoint_left.mp (A.F_int_disj_bdy i) ⟨_, hint, rfl⟩ ⟨p, hEq.trans hwEq.symm⟩
  obtain ⟨ε₄, hε₄_pos, hε₄_sub⟩ :=
    hK_all_cpt.exists_thickening_subset_open
      (hBout_img_cl.isOpen_compl.preimage (A.F i).contMDiff_extMap.continuous) hK_avoid_Bout
  -- Combine radii
  let ε : ℝ := min ε₁ (min ε₂ (min ε₃ ε₄))
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hε₂_pos (lt_min hε₃_pos hε₄_pos))
  let δ_bdy : ℝ := min (1 / 8) (ε / 2)
  let c₀ : ℝ := min (1 / 4) (ε / 4)
  have hδ_pos : 0 < δ_bdy := lt_min (by norm_num) (half_pos hε_pos)
  have hδ_lt : δ_bdy < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le : c₀ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ_bdy, c₀, hδ_pos, hδ_lt, hc₀_pos, hc₀_le, ?_⟩
  intro c hc_pos hc_le Ω
  have hc_lt1 : c < 1 := hc_le.trans_lt (hc₀_le.trans_lt (by norm_num))
  have hΩ_thick : Ω ⊆ Metric.thickening ε K_all := by
    rintro z ⟨⟨u, huC, huEq⟩, hu_lt1, hv_lt⟩
    set u0 := (euc4ToEuc2Prod z).1
    set v0 := (euc4ToEuc2Prod z).2
    by_cases hle : ‖u0‖ ≤ 1 - δ_bdy
    · refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, (0 : Euc 2)), Or.inl ⟨u, huC, rfl⟩, ?_⟩
      have hrt : boostTubeRadius c δ_bdy u0 = 2 * c :=
        boostTubeRadius_eq_two_c (hc_le.trans hc₀_le) hδ_pos hle
      rw [dist_eq_norm]
      have hsq : ‖z - euc2ProdToEuc4 (u.1, (0 : Euc 2))‖ ^ 2 = ‖v0‖ ^ 2 := by
        rw [euc4_norm_sub_eq_prod, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp [u0, v0, huEq]
      have hnorm : ‖z - euc2ProdToEuc4 (u.1, (0 : Euc 2))‖ = ‖v0‖ := by
        nlinarith [norm_nonneg (z - euc2ProdToEuc4 (u.1, (0 : Euc 2))), norm_nonneg v0]
      rw [hnorm]
      have hcε : 2 * c ≤ ε / 2 := by
        have h1 : c ≤ ε / 4 := hc_le.trans (min_le_right _ _)
        linarith
      linarith [hv_lt, hrt, hcε]
    · push Not at hle
      have hu_pos : 0 < ‖u0‖ := by linarith [min_le_left (1 / 8 : ℝ) (ε / 2)]
      have hv_lt1 : ‖v0‖ < 1 := hv_lt.trans (boostTubeRadius_lt_one hc_lt1 hδ_pos hu_lt1)
      let ub : ClosedD2 := ⟨‖u0‖⁻¹ • u0, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne'])⟩
      let vb : ClosedD2 := ⟨v0, mem_closedBall_zero_iff.mpr hv_lt1.le⟩
      let pb : attachingRegion := ⟨(ub, vb), mem_sphere_zero_iff_norm.mpr (by
        change ‖‖u0‖⁻¹ • u0‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne'])⟩
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 pb.1, Or.inr ⟨pb, mem_univ _, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖z - handleToEuc4 pb.1‖ ^ 2 = ‖u0 - ‖u0‖⁻¹ • u0‖ ^ 2 := by
        rw [euc4_norm_sub_eq_prod]
        have hp1 : (euc4ToEuc2Prod (handleToEuc4 pb.1)).1 = ‖u0‖⁻¹ • u0 := by
          simp [handleToEuc4, pb, ub, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hp2 : (euc4ToEuc2Prod (handleToEuc4 pb.1)).2 = v0 := by
          simp [handleToEuc4, pb, vb, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hp1, hp2]
        simp [u0, v0]
      have hsub_eq : u0 - ‖u0‖⁻¹ • u0 = (1 - ‖u0‖⁻¹) • u0 := by rw [sub_smul, one_smul]
      have hdiff_norm : ‖u0 - ‖u0‖⁻¹ • u0‖ = 1 - ‖u0‖ := by
        rw [hsub_eq, norm_smul, Real.norm_eq_abs]
        have hlt_inv : 1 < ‖u0‖⁻¹ := (one_lt_inv₀ hu_pos).mpr hu_lt1
        rw [abs_of_neg (by linarith)]
        have : -(1 - ‖u0‖⁻¹) * ‖u0‖ = ‖u0‖⁻¹ * ‖u0‖ - ‖u0‖ := by ring
        rw [this, inv_mul_cancel₀ hu_pos.ne']
      have hnorm : ‖z - handleToEuc4 pb.1‖ = 1 - ‖u0‖ := by
        rw [hdiff_norm] at hsq
        nlinarith [norm_nonneg (z - handleToEuc4 pb.1), hu_lt1]
      rw [hnorm]
      have hδε : δ_bdy ≤ ε / 2 := min_le_right _ _
      linarith
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le3 : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le4 : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hε₁_inj.mono (hΩ_thick.trans (Metric.thickening_mono hε_le1 _))
  · rintro _ ⟨z, hz, rfl⟩
    exact hε₂_sub (Metric.thickening_mono hε_le2 _ (hΩ_thick hz))
  · rintro _ ⟨z, hz, rfl⟩
    have hv_lt1 : ‖(euc4ToEuc2Prod z).2‖ < 1 :=
      hz.2.2.trans (boostTubeRadius_lt_one hc_lt1 hδ_pos hz.2.1)
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv_lt1.le⟩)
    refine ⟨p, ⟨mem_ball_zero_iff.mpr hz.2.1, mem_ball_zero_iff.mpr hv_lt1⟩, ?_⟩
    rw [← (A.F i).extMap_eq p]
    exact congrArg (A.F i).extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  · intro z hz hmem
    obtain ⟨j, w, hw⟩ := Set.mem_iUnion.mp hmem
    by_cases hji : j = i
    · subst hji
      by_cases hwB : w ∈ B_out
      · exfalso
        exact hε₄_sub (Metric.thickening_mono hε_le4 _ (hΩ_thick hz)) ⟨w, hwB, hw⟩
      · have hw_th : w.1 ∈ Metric.thickening (ε₁ / 2) (Subtype.val '' C_keep) :=
          not_not.mp hwB
        obtain ⟨_, ⟨u, huC, rfl⟩, hwu⟩ := Metric.mem_thickening_iff.mp hw_th
        have hwz_th : euc2ProdToEuc4 (w.1, (0 : Euc 2)) ∈ Metric.thickening ε₁ K_all := by
          refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, (0 : Euc 2)), Or.inl ⟨u, huC, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hsq : ‖euc2ProdToEuc4 (w.1, (0 : Euc 2)) - euc2ProdToEuc4 (u.1, (0 : Euc 2))‖ ^ 2 =
              ‖w.1 - u.1‖ ^ 2 := by
            rw [euc4_norm_sub_eq_prod, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
            simp
          have hnorm : ‖euc2ProdToEuc4 (w.1, (0 : Euc 2)) - euc2ProdToEuc4 (u.1, (0 : Euc 2))‖ =
              ‖w.1 - u.1‖ := by
            nlinarith [norm_nonneg (euc2ProdToEuc4 (w.1, (0 : Euc 2)) - euc2ProdToEuc4 (u.1, (0 : Euc 2))),
              norm_nonneg (w.1 - u.1)]
          rw [hnorm]
          rw [dist_eq_norm] at hwu
          linarith
        have hEq_ext : (A.F j).extMap z = (A.F j).extMap (euc2ProdToEuc4 (w.1, (0 : Euc 2))) := by
          rw [← hw]
          exact ((A.F j).extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        have hz_eq := hε₁_inj (Metric.thickening_mono hε_le1 _ (hΩ_thick hz)) hwz_th hEq_ext
        rw [hz_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    · exfalso
      exact hε₃_sub (Metric.thickening_mono hε_le3 _ (hΩ_thick hz))
        (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, ⟨w, hw⟩⟩)

/-- Radial piecewise-linear rescaling factor `μ(c, δ_bdy, u, t) ∈ [0, ρ_tube(u))` mapping
`t ∈ [0, 1]` to `ρ(u) * t` and `t ∈ [1, 2)` onto `[ρ(u), ρ_tube(u))`. -/
private def boostTubeScale (c δ_bdy : ℝ) (u : Euc 2) (t : ℝ) : ℝ :=
  if t ≤ 1 then
    boostRadialThinProfile c δ_bdy u * t
  else
    boostRadialThinProfile c δ_bdy u +
      (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u) * (t - 1)

/-- Radial vector map `(u, v) ↦ scale(u, ‖v‖) / ‖v‖ • v`, equal to `ρ(u) • v` for `‖v‖ ≤ 1`. -/
private def boostTubeVec (c δ_bdy : ℝ) (u v : Euc 2) : Euc 2 :=
  if ‖v‖ ≤ 1 then
    boostRadialThinProfile c δ_bdy u • v
  else
    (boostTubeScale c δ_bdy u ‖v‖ / ‖v‖) • v

/-- Explicit inverse of `v ↦ boostTubeVec c δ_bdy u v` from `Metric.ball 0 (ρ_tube u)` to `Metric.ball 0 2`. -/
private def boostTubeVecInv (c δ_bdy : ℝ) (u w : Euc 2) : Euc 2 :=
  if ‖w‖ ≤ boostRadialThinProfile c δ_bdy u then
    (boostRadialThinProfile c δ_bdy u)⁻¹ • w
  else
    ((1 + (‖w‖ - boostRadialThinProfile c δ_bdy u) /
      (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u)) / ‖w‖) • w

private lemma boostTubeVec_norm {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) {u : Euc 2} (hu : ‖u‖ < 1) (v : Euc 2) :
    ‖boostTubeVec c δ_bdy u v‖ = boostTubeScale c δ_bdy u ‖v‖ := by
  have hρ_pos : 0 < boostRadialThinProfile c δ_bdy u :=
    hc_pos.trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le u).1
  have hρ_lt : boostRadialThinProfile c δ_bdy u < boostTubeRadius c δ_bdy u :=
    boostTubeRadius_gt_profile hc_pos hc_lt1 hδ_pos hu
  unfold boostTubeVec boostTubeScale
  split_ifs with hle
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
  · push Not at hle
    have hv_pos : 0 < ‖v‖ := zero_lt_one.trans hle
    have hnum_pos : 0 < boostRadialThinProfile c δ_bdy u +
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u) * (‖v‖ - 1) := by
      nlinarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hnum_pos hv_pos), div_mul_cancel₀ _ hv_pos.ne']

private lemma boostTubeVec_mem_ball {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) {u : Euc 2} (hu : ‖u‖ < 1) {v : Euc 2} (hv : ‖v‖ < 2) :
    ‖boostTubeVec c δ_bdy u v‖ < boostTubeRadius c δ_bdy u := by
  rw [boostTubeVec_norm hc_pos hc_lt1 hδ_pos hu]
  have hρ_lt := boostTubeRadius_gt_profile hc_pos hc_lt1 hδ_pos hu
  have hρ_pos : 0 < boostRadialThinProfile c δ_bdy u :=
    hc_pos.trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le u).1
  unfold boostTubeScale
  split_ifs with hle
  · nlinarith [norm_nonneg v]
  · nlinarith

private lemma boostTubeVecInv_norm {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) {u : Euc 2} (hu : ‖u‖ < 1) {w : Euc 2}
    (hw : ‖w‖ < boostTubeRadius c δ_bdy u) :
    ‖boostTubeVecInv c δ_bdy u w‖ < 2 := by
  have hρ_pos : 0 < boostRadialThinProfile c δ_bdy u :=
    hc_pos.trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le u).1
  have hρ_lt := boostTubeRadius_gt_profile hc_pos hc_lt1 hδ_pos hu
  unfold boostTubeVecInv
  split_ifs with hle
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
    have h1 : (boostRadialThinProfile c δ_bdy u)⁻¹ * ‖w‖ ≤ 1 := by
      rw [← div_eq_inv_mul]
      exact (div_le_one hρ_pos).mpr hle
    linarith
  · push Not at hle
    have hw_pos : 0 < ‖w‖ := hρ_pos.trans hle
    have hdiff_pos : 0 < boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u :=
      sub_pos.mpr hρ_lt
    have hfrac_lt : (‖w‖ - boostRadialThinProfile c δ_bdy u) /
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u) < 1 :=
      (div_lt_one hdiff_pos).mpr (by linarith)
    have hfrac_pos : 0 < (‖w‖ - boostRadialThinProfile c δ_bdy u) /
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u) :=
      div_pos (by linarith) hdiff_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hw_pos),
      div_mul_cancel₀ _ hw_pos.ne']
    linarith

private lemma boostTubeVec_left_inv {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) {u : Euc 2} (hu : ‖u‖ < 1) (v : Euc 2) :
    boostTubeVecInv c δ_bdy u (boostTubeVec c δ_bdy u v) = v := by
  have hρ_pos : 0 < boostRadialThinProfile c δ_bdy u :=
    hc_pos.trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le u).1
  have hρ_lt := boostTubeRadius_gt_profile hc_pos hc_lt1 hδ_pos hu
  have hdiff_pos : 0 < boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u :=
    sub_pos.mpr hρ_lt
  set w := boostTubeVec c δ_bdy u v
  have hw_norm : ‖w‖ = boostTubeScale c δ_bdy u ‖v‖ :=
    boostTubeVec_norm hc_pos hc_lt1 hδ_pos hu v
  by_cases hle : ‖v‖ ≤ 1
  · have hw_eq : w = boostRadialThinProfile c δ_bdy u • v := by
      dsimp only [w, boostTubeVec]; exact ite_eq_left hle
    have hw_le : ‖w‖ ≤ boostRadialThinProfile c δ_bdy u := by
      rw [hw_norm]; unfold boostTubeScale; rw [ite_eq_left hle]; nlinarith
    unfold boostTubeVecInv
    rw [ite_eq_left hw_le, hw_eq, inv_smul_smul₀ hρ_pos.ne']
  · push Not at hle
    have hv_pos : 0 < ‖v‖ := zero_lt_one.trans hle
    have hw_val : ‖w‖ = boostRadialThinProfile c δ_bdy u +
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u) * (‖v‖ - 1) := by
      rw [hw_norm]; unfold boostTubeScale; exact ite_eq_right (not_le.mpr hle)
    have hw_gt : boostRadialThinProfile c δ_bdy u < ‖w‖ := by nlinarith
    have hw_pos : 0 < ‖w‖ := hρ_pos.trans hw_gt
    have hw_eq : w = (‖w‖ / ‖v‖) • v := by
      calc w = (boostTubeScale c δ_bdy u ‖v‖ / ‖v‖) • v := by
            dsimp only [w, boostTubeVec]; exact ite_eq_right (not_le.mpr hle)
        _ = (‖w‖ / ‖v‖) • v := by rw [hw_norm]
    have hcoeff : (1 + (‖w‖ - boostRadialThinProfile c δ_bdy u) /
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u)) / ‖w‖ * (‖w‖ / ‖v‖) = 1 := by
      have hnum : 1 + (‖w‖ - boostRadialThinProfile c δ_bdy u) /
          (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u) = ‖v‖ := by
        rw [hw_val]
        field_simp [hdiff_pos.ne']
        ring
      rw [hnum]
      field_simp [hw_pos.ne', hv_pos.ne']
    change (if ‖w‖ ≤ boostRadialThinProfile c δ_bdy u then _ else
      ((1 + (‖w‖ - boostRadialThinProfile c δ_bdy u) /
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u)) / ‖w‖) • w) = v
    rw [ite_eq_right (not_le.mpr hw_gt)]
    conv_lhs => rhs; rw [hw_eq]
    rw [smul_smul, hcoeff, one_smul]

private lemma boostTubeVec_right_inv {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) {u : Euc 2} (hu : ‖u‖ < 1) (w : Euc 2) :
    boostTubeVec c δ_bdy u (boostTubeVecInv c δ_bdy u w) = w := by
  have hρ_pos : 0 < boostRadialThinProfile c δ_bdy u :=
    hc_pos.trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le u).1
  have hρ_lt := boostTubeRadius_gt_profile hc_pos hc_lt1 hδ_pos hu
  have hdiff_pos : 0 < boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u :=
    sub_pos.mpr hρ_lt
  set v := boostTubeVecInv c δ_bdy u w
  by_cases hle : ‖w‖ ≤ boostRadialThinProfile c δ_bdy u
  · have hv_eq : v = (boostRadialThinProfile c δ_bdy u)⁻¹ • w := by
      dsimp only [v, boostTubeVecInv]; exact ite_eq_left hle
    have hv_le : ‖v‖ ≤ 1 := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos), ← div_eq_inv_mul]
      exact (div_le_one hρ_pos).mpr hle
    unfold boostTubeVec
    rw [ite_eq_left hv_le, hv_eq, smul_inv_smul₀ hρ_pos.ne']
  · push Not at hle
    have hw_pos : 0 < ‖w‖ := hρ_pos.trans hle
    set s : ℝ := 1 + (‖w‖ - boostRadialThinProfile c δ_bdy u) /
        (boostTubeRadius c δ_bdy u - boostRadialThinProfile c δ_bdy u)
    have hs_gt : 1 < s := by
      dsimp only [s]
      linarith [div_pos (sub_pos.mpr hle) hdiff_pos]
    have hv_eq : v = (s / ‖w‖) • w := by
      dsimp only [v, boostTubeVecInv]; exact ite_eq_right (not_le.mpr hle)
    have hv_norm : ‖v‖ = s := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (zero_lt_one.trans hs_gt) hw_pos),
        div_mul_cancel₀ _ hw_pos.ne']
    change (if ‖v‖ ≤ 1 then _ else (boostTubeScale c δ_bdy u ‖v‖ / ‖v‖) • v) = w
    rw [ite_eq_right (by linarith : ¬ ‖v‖ ≤ 1), hv_norm, hv_eq, smul_smul]
    have hsc : boostTubeScale c δ_bdy u s = ‖w‖ := by
      unfold boostTubeScale
      rw [ite_eq_right (not_le.mpr hs_gt)]
      dsimp only [s]
      field_simp [hdiff_pos.ne']
      ring
    rw [hsc]
    have hcoeff : ‖w‖ / s * (s / ‖w‖) = 1 := by
      field_simp [hw_pos.ne', (zero_lt_one.trans hs_gt).ne']
    rw [hcoeff, one_smul]

private lemma continuous_boostTubeVec {c δ_bdy : ℝ} (hδ_pos : 0 < δ_bdy) (hδ_lt1 : δ_bdy < 1) :
    Continuous (fun p : Euc 2 × Euc 2 => boostTubeVec c δ_bdy p.1 p.2) := by
  have hρ_c : Continuous (fun p : Euc 2 × Euc 2 => boostRadialThinProfile c δ_bdy p.1) :=
    (contDiff_boostRadialThinProfile hδ_pos hδ_lt1).continuous.comp continuous_fst
  have hrt_c : Continuous (fun p : Euc 2 × Euc 2 => boostTubeRadius c δ_bdy p.1) :=
    (continuous_boostTubeRadius hδ_pos hδ_lt1).comp continuous_fst
  have hnv : Continuous (fun p : Euc 2 × Euc 2 => ‖p.2‖) := continuous_snd.norm
  let g1 : Euc 2 × Euc 2 → Euc 2 := fun p => boostRadialThinProfile c δ_bdy p.1 • p.2
  let g2 : Euc 2 × Euc 2 → Euc 2 := fun p =>
    ((boostRadialThinProfile c δ_bdy p.1 +
      (boostTubeRadius c δ_bdy p.1 - boostRadialThinProfile c δ_bdy p.1) * (‖p.2‖ - 1)) /
      max 1 ‖p.2‖) • p.2
  have hg1_c : Continuous g1 := hρ_c.smul continuous_snd
  have hg2_c : Continuous g2 := by
    have hnum : Continuous (fun p : Euc 2 × Euc 2 =>
        boostRadialThinProfile c δ_bdy p.1 +
          (boostTubeRadius c δ_bdy p.1 - boostRadialThinProfile c δ_bdy p.1) * (‖p.2‖ - 1)) :=
      hρ_c.add ((hrt_c.sub hρ_c).mul (hnv.sub continuous_const))
    have hden : Continuous (fun p : Euc 2 × Euc 2 => max (1 : ℝ) ‖p.2‖) :=
      continuous_const.max hnv
    exact (hnum.div hden fun p => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul
      continuous_snd
  have hEq : (fun p : Euc 2 × Euc 2 => boostTubeVec c δ_bdy p.1 p.2) =
      fun p => if ‖p.2‖ ≤ 1 then g1 p else g2 p := by
    funext p
    unfold boostTubeVec boostTubeScale
    split_ifs with h
    · rfl
    · push Not at h
      dsimp only [g2]
      rw [max_eq_right h.le]
  rw [hEq]
  refine Continuous.if_le hg1_c hg2_c hnv continuous_const ?_
  intro p hp
  dsimp only [g1, g2]
  rw [hp, sub_self, mul_zero, add_zero, max_self, div_one]

private lemma continuousOn_boostTubeVecInv {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hδ_pos : 0 < δ_bdy) (hδ_lt1 : δ_bdy < 1) :
    ContinuousOn (fun p : Euc 2 × Euc 2 => boostTubeVecInv c δ_bdy p.1 p.2)
      (OpenD2 ×ˢ Set.univ) := by
  have hρ_c : ContinuousOn (fun p : Euc 2 × Euc 2 => boostRadialThinProfile c δ_bdy p.1)
      (OpenD2 ×ˢ Set.univ) :=
    ((contDiff_boostRadialThinProfile hδ_pos hδ_lt1).continuous.comp continuous_fst).continuousOn
  have hrt_c : ContinuousOn (fun p : Euc 2 × Euc 2 => boostTubeRadius c δ_bdy p.1)
      (OpenD2 ×ˢ Set.univ) :=
    ((continuous_boostTubeRadius hδ_pos hδ_lt1).comp continuous_fst).continuousOn
  have hnv : ContinuousOn (fun p : Euc 2 × Euc 2 => ‖p.2‖) (OpenD2 ×ˢ Set.univ) :=
    continuous_snd.norm.continuousOn
  have hρ_pos : ∀ p ∈ OpenD2 ×ˢ (Set.univ : Set (Euc 2)), 0 < boostRadialThinProfile c δ_bdy p.1 :=
    fun p _ => hc_pos.trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc_lt1.le p.1).1
  have hdiff_pos : ∀ p ∈ OpenD2 ×ˢ (Set.univ : Set (Euc 2)),
      0 < boostTubeRadius c δ_bdy p.1 - boostRadialThinProfile c δ_bdy p.1 := fun p hp =>
    sub_pos.mpr (boostTubeRadius_gt_profile hc_pos hc_lt1 hδ_pos (mem_ball_zero_iff.mp hp.1))
  let g1 : Euc 2 × Euc 2 → Euc 2 := fun p => (boostRadialThinProfile c δ_bdy p.1)⁻¹ • p.2
  let g2 : Euc 2 × Euc 2 → Euc 2 := fun p =>
    ((1 + (‖p.2‖ - boostRadialThinProfile c δ_bdy p.1) /
      (boostTubeRadius c δ_bdy p.1 - boostRadialThinProfile c δ_bdy p.1)) /
      max (boostRadialThinProfile c δ_bdy p.1) ‖p.2‖) • p.2
  have hg1_c : ContinuousOn g1 (OpenD2 ×ˢ Set.univ) :=
    (hρ_c.inv₀ fun p hp => (hρ_pos p hp).ne').smul continuous_snd.continuousOn
  have hg2_c : ContinuousOn g2 (OpenD2 ×ˢ Set.univ) := by
    have hfrac : ContinuousOn (fun p : Euc 2 × Euc 2 =>
        1 + (‖p.2‖ - boostRadialThinProfile c δ_bdy p.1) /
          (boostTubeRadius c δ_bdy p.1 - boostRadialThinProfile c δ_bdy p.1))
        (OpenD2 ×ˢ Set.univ) :=
      continuousOn_const.add ((hnv.sub hρ_c).div (hrt_c.sub hρ_c) fun p hp => (hdiff_pos p hp).ne')
    have hden : ContinuousOn (fun p : Euc 2 × Euc 2 =>
        max (boostRadialThinProfile c δ_bdy p.1) ‖p.2‖) (OpenD2 ×ˢ Set.univ) :=
      continuous_max.comp_continuousOn (hρ_c.prodMk hnv)
    exact (hfrac.div hden fun p hp =>
      (lt_of_lt_of_le (hρ_pos p hp) (le_max_left _ _)).ne').smul continuous_snd.continuousOn
  have hEq : Set.EqOn (fun p : Euc 2 × Euc 2 => boostTubeVecInv c δ_bdy p.1 p.2)
      (fun p => if ‖p.2‖ ≤ boostRadialThinProfile c δ_bdy p.1 then g1 p else g2 p)
      (OpenD2 ×ˢ Set.univ) := by
    intro p _
    dsimp only [boostTubeVecInv]
    split_ifs with h
    · rfl
    · push Not at h
      dsimp only [g2]
      rw [max_eq_right h.le]
  refine ContinuousOn.congr ?_ hEq
  rw [continuousOn_iff_continuous_domRestrict]
  let f1 : (OpenD2 ×ˢ (Set.univ : Set (Euc 2))) → Euc 2 := fun x => g1 x.1
  let f2 : (OpenD2 ×ˢ (Set.univ : Set (Euc 2))) → Euc 2 := fun x => g2 x.1
  have hf1 : Continuous f1 := continuousOn_iff_continuous_domRestrict.mp hg1_c
  have hf2 : Continuous f2 := continuousOn_iff_continuous_domRestrict.mp hg2_c
  have hfa : Continuous (fun x : (OpenD2 ×ˢ (Set.univ : Set (Euc 2))) => ‖x.1.2‖) :=
    continuousOn_iff_continuous_domRestrict.mp hnv
  have hfb : Continuous (fun x : (OpenD2 ×ˢ (Set.univ : Set (Euc 2))) =>
      boostRadialThinProfile c δ_bdy x.1.1) :=
    continuousOn_iff_continuous_domRestrict.mp hρ_c
  refine Continuous.if_le hf1 hf2 hfa hfb ?_
  intro x hx
  dsimp only [f1, f2, g1, g2]
  rw [hx, sub_self, zero_div, add_zero, max_self, one_div]

private lemma continuous_comp_pair {X A B C : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {Φ : A → B → C} {a : X → A} {b : X → B}
    (hΦ : Continuous (fun q : A × B => Φ q.1 q.2))
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => Φ (a p) (b p)) :=
  hΦ.comp (ha.prodMk hb)

private lemma continuous_boostTubeDomain_toFun_val {base : Set (Euc 2)}
    {c δ_bdy : ℝ} (hδ_pos : 0 < δ_bdy) (hδ_lt1 : δ_bdy < 1) :
    Continuous (fun p : base × Metric.ball (0 : Euc 2) 2 =>
      euc2ProdToEuc4 (p.1.1, boostTubeVec c δ_bdy p.1.1 p.2.1)) := by
  have h1 : Continuous (fun p : base × Metric.ball (0 : Euc 2) 2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : base × Metric.ball (0 : Euc 2) 2 => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hvec : Continuous (fun p : base × Metric.ball (0 : Euc 2) 2 =>
      boostTubeVec c δ_bdy p.1.1 p.2.1) :=
    continuous_comp_pair (Φ := boostTubeVec c δ_bdy) (continuous_boostTubeVec (c := c) hδ_pos hδ_lt1) h1 h2
  exact continuous_euc2ProdToEuc4.comp (h1.prodMk hvec)

/-- Homeomorphism `base × ball 0 2 ≃ₜ {(u, w) : Euc4 | u ∈ base ∧ ‖w‖ < boostTubeRadius c δ_bdy u}`
agreeing with `(u, ρ u • v)` for `‖v‖ ≤ 1`. -/
def boostTubeDomainHomeo {base : Set (Euc 2)} (hbase_sub : base ⊆ OpenD2)
    {c δ_bdy : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1) (hδ_pos : 0 < δ_bdy) (hδ_lt1 : δ_bdy < 1) :
    (base × Metric.ball (0 : Euc 2) 2) ≃ₜ
      {z : Euc4 // (euc4ToEuc2Prod z).1 ∈ base ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c δ_bdy (euc4ToEuc2Prod z).1} where
  toFun p :=
    ⟨euc2ProdToEuc4 (p.1.1, boostTubeVec c δ_bdy p.1.1 p.2.1), by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨p.1.2, boostTubeVec_mem_ball hc_pos hc_lt1 hδ_pos
        (mem_ball_zero_iff.mp (hbase_sub p.1.2)) (mem_ball_zero_iff.mp p.2.2)⟩⟩
  invFun z :=
    (⟨(euc4ToEuc2Prod z.1).1, z.2.1⟩,
      ⟨boostTubeVecInv c δ_bdy (euc4ToEuc2Prod z.1).1 (euc4ToEuc2Prod z.1).2,
        mem_ball_zero_iff.mpr (boostTubeVecInv_norm hc_pos hc_lt1 hδ_pos
          (mem_ball_zero_iff.mp (hbase_sub z.2.1)) z.2.2)⟩)
  left_inv p := by
    ext1
    · apply Subtype.ext
      simp [euc4ToEuc2Prod_euc2ProdToEuc4]
    · apply Subtype.ext
      change boostTubeVecInv c δ_bdy (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, boostTubeVec c δ_bdy p.1.1 p.2.1))).1
          (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, boostTubeVec c δ_bdy p.1.1 p.2.1))).2 = p.2.1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact boostTubeVec_left_inv hc_pos hc_lt1 hδ_pos (mem_ball_zero_iff.mp (hbase_sub p.1.2)) p.2.1
  right_inv z := by
    apply Subtype.ext
    change euc2ProdToEuc4 ((euc4ToEuc2Prod z.1).1,
      boostTubeVec c δ_bdy (euc4ToEuc2Prod z.1).1
        (boostTubeVecInv c δ_bdy (euc4ToEuc2Prod z.1).1 (euc4ToEuc2Prod z.1).2)) = z.1
    rw [boostTubeVec_right_inv hc_pos hc_lt1 hδ_pos (mem_ball_zero_iff.mp (hbase_sub z.2.1))]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z.1
  continuous_toFun :=
    continuous_induced_rng.mpr (continuous_boostTubeDomain_toFun_val hδ_pos hδ_lt1)
  continuous_invFun := by
    let Dom := {z : Euc4 // (euc4ToEuc2Prod z).1 ∈ base ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c δ_bdy (euc4ToEuc2Prod z).1}
    have h1 : Continuous (fun z : Dom => (euc4ToEuc2Prod z.1).1) :=
      continuous_fst.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val)
    have h2 : Continuous (fun z : Dom => (euc4ToEuc2Prod z.1).2) :=
      continuous_snd.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val)
    have hinv : Continuous (fun z : Dom =>
        boostTubeVecInv c δ_bdy (euc4ToEuc2Prod z.1).1 (euc4ToEuc2Prod z.1).2) :=
      (continuousOn_boostTubeVecInv hc_pos hc_lt1 hδ_pos hδ_lt1).comp_continuous
        (h1.prodMk h2) (fun z => ⟨hbase_sub z.2.1, mem_univ _⟩)
    exact Continuous.prodMk (continuous_induced_rng.mpr h1) (continuous_induced_rng.mpr hinv)

/-- **Unconditional `Stage3FramingPushoutTubes` & Collision-Isolation Constructor**:
Given `A : Stage3CassonGeometricData P δ_3` and ANY `S : Stage3CleanDualOutput P δ_3` whose discs
`S.F' i` agree on `OpenD2 \ K_base i` with the thinned framing `(A.F i).extMap (u, ρ_i u • v)`
(where `ρ_i = boostRadialThinProfile (c i) (δ_bdy i)` with `c i, δ_bdy i` from
`exists_boundary_collar_tube_params_Boost` using Voronoi open sets `U_vor i` around
`((A.F i).core '' C_keep i) ∪ Set.range (P.boundary i).map`), if:
1. `K_base i ⊆ OpenD2` is compact and `C_keep i := ClosedD2 \ interior (K_base i)` avoids all
   double points of `A.F` on disc `i`;
2. Every framing point over `K_base i` lies inside `⋃ k, Set.range (S.outerCollar k).collarMap`;
3. Every extended tube point over `OpenD2 \ K_base i` with `0 < ‖w‖ < boostTubeRadius (c i) (δ_bdy i) u`
   avoids `⋃ k, Set.range (S.outerCollar k).collarMap`;
4. `S.F' i` avoids the inner half `{‖u‖ ≤ 1/2}` of every `S.outerCollar k`;
then `S` admits `Nonempty S.Stage3FramingPushoutTubes` (with `radius = 2`, pairwise-disjoint
open-embedded tubes) AND every framing collision of `S.F'` lies over `K_base` (hence inside
`⋃ k, Set.range (S.outerCollar k).collarMap`)! -/
theorem exists_stage3FramingPushoutTubes_of_thinned_Boost
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ_3)
    (S : Stage3CleanDualOutput P δ_3)
    (hcore_eq : ∀ i, Set.range (S.F' i).core = Set.range (A.F i).core)
    (K_base : ι → Set (Euc 2))
    (hK_closed : ∀ i, IsClosed (K_base i))
    (U_vor : ι → Set M)
    (hU_pw : Pairwise (Disjoint on U_vor))
    (c δ_bdy : ι → ℝ)
    (hc_pos : ∀ i, 0 < c i) (hc_lt1 : ∀ i, c i < 1)
    (hδ_pos : ∀ i, 0 < δ_bdy i) (hδ_lt1 : ∀ i, δ_bdy i < 1)
    (hF'_eq_thin : ∀ i (u : ClosedD2) (v : ClosedD2),
      u.1 ∈ OpenD2 \ K_base i →
      (S.F' i).framing (u, v) =
        (A.F i).extMap (euc2ProdToEuc4 (u.1, boostRadialThinProfile (c i) (δ_bdy i) u.1 • v.1)))
    (hΩ_inj : ∀ i, Set.InjOn (A.F i).extMap
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1})
    (hΩ_vor : ∀ i, (A.F i).extMap ''
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆ U_vor i)
    (hΩ_int : ∀ i, (A.F i).extMap ''
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
        (A.F i).framing '' handleInterior)
    (hΩ_core : ∀ i z,
      (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i →
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      (A.F i).extMap z ∈ (⋃ j, Set.range (A.F j).core) → (euc4ToEuc2Prod z).2 = 0)
    (hK_in_collar : ∀ i (p : StandardHandle), p.1.1 ∈ K_base i →
      (S.F' i).framing p ∈ ⋃ k, Set.range (S.outerCollar k).collarMap)
    (hΩ_avoid_collar : ∀ i z,
      (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i →
      0 < ‖(euc4ToEuc2Prod z).2‖ →
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      (A.F i).extMap z ∉ ⋃ k, Set.range (S.outerCollar k).collarMap)
    (havoids_inner : ∀ i k, Disjoint (Set.range (S.F' i).framing)
      ((S.outerCollar k).collarMap '' {p : outerCollarAnnulus | ‖p.1.1.1‖ ≤ 1 / 2})) :
    Nonempty S.Stage3FramingPushoutTubes ∧
    (∀ i j (p q : StandardHandle), (i, p) ≠ (j, q) →
      (S.F' i).framing p = (S.F' j).framing q →
      (S.F' i).framing p ∈ ⋃ k, Set.range (S.outerCollar k).collarMap) := by
  let base (i : ι) : Set (Euc 2) := OpenD2 \ K_base i
  have hbase_open (i : ι) : IsOpen (base i) := Metric.isOpen_ball.sdiff (hK_closed i)
  have hbase_sub (i : ι) : base i ⊆ OpenD2 := Set.sdiff_subset
  let Ω (i : ι) : Set Euc4 :=
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ base i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1}
  have hΩ_open (i : ι) : IsOpen (Ω i) := by
    have h1 : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ base i} :=
      (hbase_open i).preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
    have h2 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ <
        boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} :=
      isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm
        ((continuous_boostTubeRadius (hδ_pos i) (hδ_lt1 i)).comp
          (continuous_fst.comp continuous_euc4ToEuc2Prod))
    exact h1.inter h2
  have hΩ_bij (i : ι) : ∀ z ∈ Ω i,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((A.F i).extMap z) ∘ (A.F i).extMap) z) := by
    intro z hz
    have hu1 : ‖(euc4ToEuc2Prod z).1‖ < 1 := mem_ball_zero_iff.mp (hbase_sub i hz.1)
    have hv1 : ‖(euc4ToEuc2Prod z).2‖ < 1 :=
      hz.2.trans (boostTubeRadius_lt_one (hc_lt1 i) (hδ_pos i) hu1)
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv1.le⟩)
    have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz]
    exact A.F_bij i p
  let homeo (i : ι) := boostTubeDomainHomeo (hbase_sub i) (hc_pos i) (hc_lt1 i) (hδ_pos i) (hδ_lt1 i)
  let tube (i : ι) : S.FramingPushoutTube i := {
    base := base i
    base_open := hbase_open i
    base_subset := hbase_sub i
    radius := 2
    radius_gt_one := by norm_num
    map := fun p => (A.F i).extMap (homeo i p).1
    isOpenEmbedding :=
      (isOpenEmbedding_of_injOn_bijective_fderiv_Boost (A.F i).contMDiff_extMap (hΩ_open i)
        (hΩ_inj i) (hΩ_bij i)).comp (homeo i).isOpenEmbedding
    extends_framing := fun u v => by
      have hv_le : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hvec : boostTubeVec (c i) (δ_bdy i) u.1 v.1 =
          boostRadialThinProfile (c i) (δ_bdy i) u.1 • v.1 := by
        unfold boostTubeVec; exact ite_eq_left hv_le
      change (A.F i).extMap (euc2ProdToEuc4 (u.1, boostTubeVec (c i) (δ_bdy i) u.1 v.1)) = _
      rw [hvec, hF'_eq_thin i ⟨u.1, ball_subset_closedBall (hbase_sub i u.2)⟩ v u.2]
    fixed_on_axis := fun p hfix => by
      by_contra hv_ne
      set z : Euc4 := (homeo i p).1
      have hzΩ : z ∈ Ω i := (homeo i p).2
      have hz2 : (euc4ToEuc2Prod z).2 = boostTubeVec (c i) (δ_bdy i) p.1.1 p.2.1 := by
        simp [z, homeo, boostTubeDomainHomeo, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hz2_pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by
        rw [hz2, boostTubeVec_norm (hc_pos i) (hc_lt1 i) (hδ_pos i)
          (mem_ball_zero_iff.mp (hbase_sub i p.1.2))]
        have hρ_pos : 0 < boostRadialThinProfile (c i) (δ_bdy i) p.1.1 :=
          (hc_pos i).trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc_lt1 i).le p.1.1).1
        have hρ_lt := boostTubeRadius_gt_profile (hc_pos i) (hc_lt1 i) (hδ_pos i)
          (mem_ball_zero_iff.mp (hbase_sub i p.1.2))
        unfold boostTubeScale
        split_ifs with hle
        · exact mul_pos hρ_pos (norm_pos_iff.mpr hv_ne)
        · push Not at hle; nlinarith
      have hz_int : (A.F i).extMap z ∈ (A.F i).framing '' handleInterior := hΩ_int i ⟨z, hzΩ, rfl⟩
      rcases hfix with ((hK | hBdy) | hCore) | hCol
      · exact Set.disjoint_left.mp (A.F i).disjoint_K
          (Set.image_subset_range _ _ hz_int) hK
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hBdy
        by_cases hji : j = i
        · subst hji
          exact Set.disjoint_left.mp (A.F_int_disj_bdy j) hz_int hj
        · exact Set.disjoint_left.mp (A.F_disj_bdy_ne i j (Ne.symm hji))
            (Set.image_subset_range _ _ hz_int) hj
      · have hCoreA : (A.F i).extMap z ∈ ⋃ j, Set.range (A.F j).core := by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hCore
          rw [hcore_eq j] at hj
          exact Set.mem_iUnion.mpr ⟨j, hj⟩
        have hz2_zero := hΩ_core i z hzΩ.1 hzΩ.2 hCoreA
        rw [hz2_zero, norm_zero] at hz2_pos
        exact lt_irrefl 0 hz2_pos
      · exact hΩ_avoid_collar i z hzΩ.1 hz2_pos hzΩ.2 hCol
    small := (A.F_small i).mono (by
      rintro _ ⟨p, rfl⟩
      exact Set.image_subset_range _ _ (hΩ_int i ⟨(homeo i p).1, (homeo i p).2, rfl⟩)) }
  have hrange_vor (i : ι) : Set.range (tube i).map ⊆ U_vor i := by
    rintro _ ⟨p, rfl⟩
    exact hΩ_vor i ⟨(homeo i p).1, (homeo i p).2, rfl⟩
  have hpw_tubes : Pairwise (Disjoint on fun i => Set.range (tube i).map) := fun i j hij =>
    (hU_pw hij).mono (hrange_vor i) (hrange_vor j)
  have hcovers : ∀ i (p : StandardHandle), (S.F' i).framing p ∉ S.pushoutFixedSet →
      p.1.1 ∈ (tube i).base := by
    intro i p hnot
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      by_contra hge
      push Not at hge
      have h1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hge
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      have hmem : (S.F' i).framing p ∈ S.pushoutFixedSet :=
        Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨q, ((S.F' i).agrees_boundary q).symm⟩⟩)))
      exact hnot hmem
    · intro hpK
      exact hnot (Or.inr (hK_in_collar i p hpK))
  refine ⟨⟨{
    tube := tube
    pairwise_disjoint := hpw_tubes
    covers := hcovers
    avoids_inner_half := havoids_inner }⟩, ?_⟩
  -- Collision isolation: every framing collision lies in `⋃ k, Set.range (S.outerCollar k).collarMap`.
  intro i j p q hne hEq
  by_cases hpK : p.1.1 ∈ K_base i
  · exact hK_in_collar i p hpK
  by_cases hqK : q.1.1 ∈ K_base j
  · rw [hEq]; exact hK_in_collar j q hqK
  -- Neither `p` nor `q` lies over `K_base`. Check boundary cases first!
  by_cases hp1 : ‖(p.1 : Euc 2)‖ = 1
  · exfalso
    let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    have hpb : (S.F' i).framing p = (P.boundary i).map pa := (S.F' i).agrees_boundary pa
    by_cases hij : i = j
    · subst hij
      by_cases hq1 : ‖(q.1 : Euc 2)‖ = 1
      · let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        have hqb : (S.F' i).framing q = (P.boundary i).map qa := (S.F' i).agrees_boundary qa
        have hpaqa : pa = qa := (P.boundary i).isEmbedding.injective (hpb.symm.trans (hEq.trans hqb))
        exact hne (Prod.ext rfl (congrArg Subtype.val hpaqa))
      · have hq_open : q.1.1 ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) hq1)
        have hq_base : q.1.1 ∈ base i := ⟨hq_open, hqK⟩
        have hq_int : (S.F' i).framing q ∈ (A.F i).framing '' handleInterior := by
          have hve := (tube i).extends_framing ⟨q.1.1, hq_base⟩ q.2
          have hmem : (tube i).map (⟨q.1.1, hq_base⟩,
              ⟨q.2.1, mem_ball_zero_iff.mpr ((norm_le_one_of_closedD2 q.2).trans_lt (tube i).radius_gt_one)⟩) ∈
              (A.F i).framing '' handleInterior :=
            hΩ_int i ⟨_, (homeo i _).2, rfl⟩
          simpa only [hve] using hmem
        exact Set.disjoint_left.mp (A.F_int_disj_bdy i) hq_int ⟨pa, hpb.symm.trans hEq⟩
    · exact Set.disjoint_left.mp (S.F'_disj_bdy_ne j i (Ne.symm hij))
        ⟨q, rfl⟩ ⟨pa, hpb.symm.trans hEq⟩
  by_cases hq1 : ‖(q.1 : Euc 2)‖ = 1
  · exfalso
    let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
    have hqb : (S.F' j).framing q = (P.boundary j).map qa := (S.F' j).agrees_boundary qa
    by_cases hij : i = j
    · subst hij
      have hp_open : p.1.1 ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1)
      have hp_base : p.1.1 ∈ base i := ⟨hp_open, hpK⟩
      have hp_int : (S.F' i).framing p ∈ (A.F i).framing '' handleInterior := by
        have hve := (tube i).extends_framing ⟨p.1.1, hp_base⟩ p.2
        have hmem : (tube i).map (⟨p.1.1, hp_base⟩,
            ⟨p.2.1, mem_ball_zero_iff.mpr ((norm_le_one_of_closedD2 p.2).trans_lt (tube i).radius_gt_one)⟩) ∈
            (A.F i).framing '' handleInterior :=
          hΩ_int i ⟨_, (homeo i _).2, rfl⟩
        simpa only [hve] using hmem
      exact Set.disjoint_left.mp (A.F_int_disj_bdy i) hp_int ⟨qa, hqb.symm.trans hEq.symm⟩
    · exact Set.disjoint_left.mp (S.F'_disj_bdy_ne i j hij)
        ⟨p, rfl⟩ ⟨qa, hqb.symm.trans hEq.symm⟩
  -- Both `p.1.1 ∈ base i` and `q.1.1 ∈ base j`: tubes are pairwise disjoint and each is injective!
  exfalso
  have hp_base : p.1.1 ∈ base i :=
    ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1), hpK⟩
  have hq_base : q.1.1 ∈ base j :=
    ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) hq1), hqK⟩
  let tp : (tube i).base × Metric.ball (0 : Euc 2) (tube i).radius :=
    (⟨p.1.1, hp_base⟩, ⟨p.2.1, mem_ball_zero_iff.mpr ((norm_le_one_of_closedD2 p.2).trans_lt (tube i).radius_gt_one)⟩)
  let tq : (tube j).base × Metric.ball (0 : Euc 2) (tube j).radius :=
    (⟨q.1.1, hq_base⟩, ⟨q.2.1, mem_ball_zero_iff.mpr ((norm_le_one_of_closedD2 q.2).trans_lt (tube j).radius_gt_one)⟩)
  have htp : (tube i).map tp = (S.F' i).framing p := (tube i).extends_framing ⟨p.1.1, hp_base⟩ p.2
  have htq : (tube j).map tq = (S.F' j).framing q := (tube j).extends_framing ⟨q.1.1, hq_base⟩ q.2
  by_cases hij : i = j
  · subst hij
    have hteq : tp = tq := (tube i).isOpenEmbedding.injective (htp.trans (hEq.trans htq.symm))
    have hpq : p = q := Prod.ext (Subtype.ext (congrArg (fun x => x.1.1) hteq))
      (Subtype.ext (congrArg (fun x => x.2.1) hteq))
    exact hne (Prod.ext rfl hpq)
  · exact Set.disjoint_left.mp (hpw_tubes hij) ⟨tp, htp⟩ ⟨tq, htq.trans hEq.symm⟩

end BoundaryCollarAndPushoutTubes

#print axioms exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
#print axioms isOpenEmbedding_of_injOn_bijective_fderiv_Boost
#print axioms exists_injOn_thickening_of_bijective_fderiv_Boost
#print axioms reframeCInfFramedDisc
#print axioms Stage3CassonGeometricData.reframeFramings
#print axioms thinCInfFramedDisc
#print axioms exists_smooth_angle_lift_convex_Boost
#print axioms exists_smooth_gl2Pos_deform_Boost
#print axioms exists_boundary_collar_tube_params_Boost
#print axioms exists_stage3FramingPushoutTubes_of_thinned_Boost

end Poincare4DModern.Core

