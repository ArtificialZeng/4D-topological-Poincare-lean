import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAISpherePatchExterior4D
import Submission.P4D.Poincare4DModern.Core.OAIControlledCapPreparation4D
import Mathlib.Topology.MetricSpace.Thickening

set_option maxSynthPendingDepth 3

noncomputable section


/-! Product neighborhoods of the actual root normal meridian: the full
thickening has an exact half-collar description, not just its core. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold

private lemma compact_puncturedTorus_v3 : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  exact (hcl.isCompact.prod isCompact_univ).image hcont

/-- The coordinate region around a normal meridian at a clear interior
point of the punctured base, with thickness in *both* radial directions. -/
def normalMeridianBand (p : Euc2) (a : ℝ) : Set (Euc2 × Euc2) :=
  {z | ‖z.1 - p‖ < a ∧ |‖z.2‖ - 1| < a}

lemma normalMeridianBand_open (p : Euc2) (a : ℝ) : IsOpen (normalMeridianBand p a) :=
  (isOpen_lt ((continuous_fst.sub continuous_const).norm) continuous_const).inter
    (isOpen_lt ((continuous_snd.norm.sub continuous_const).abs) continuous_const)

/-- Smooth regular and compactly injective base charts actually extend
across a whole normal meridian. In an arbitrarily small product band,
the root's FULL thickening is precisely its closed radial inward
half. In particular no other part of the root surface intrudes into
the outward half. -/
theorem SmoothModelSurfaceStage4D.exists_normalMeridianBand
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (p : Euc2)
    (hp : ‖p‖ < 1)
    (hpj : ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus < ‖p - punctureCenter S.toThickened.genus j‖)
    {V : Set M} (hV : IsOpen V)
    (hVmer : ∀ z : BoundaryS1, S.baseMap (euc2ProdToEuc4 (p,z.1)) ∈ V) :
    ∃ (a : ℝ) (W : Set Euc4) (inv : M → Euc4),
      0 < a ∧ a < 1 ∧ IsOpen W ∧ W ⊆ S.baseOpenDom ∧
      InjOn S.baseMap W ∧ IsOpen (S.baseMap '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (S.baseMap '' W) ∧
      (∀ z ∈ W, inv (S.baseMap z) = z) ∧
      (∀ y ∈ S.baseMap '' W, S.baseMap (inv y) = y) ∧
      (∀ z ∈ normalMeridianBand p a, euc2ProdToEuc4 z ∈ W) ∧
      (∀ z ∈ normalMeridianBand p a, S.baseMap (euc2ProdToEuc4 z) ∈ V) ∧
      (∀ z ∈ normalMeridianBand p a,
        S.baseMap (euc2ProdToEuc4 z) ∈ S.toThickened.thickening ↔ ‖z.2‖ ≤ 1) := by
  let B := handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos
  let T := ⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D
  have hB : IsCompact B :=
    (isCompact_puncturedDiscBase _ _).image isEmbedding_handleToEuc4.continuous
  have hT : IsCompact T := isCompact_iUnion fun j =>
    compact_puncturedTorus_v3.image_of_continuousOn
      ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  obtain ⟨W,inv,hWo,hBW,hWU,hWinj,hWim,hInvcd,hInvL,hInvR⟩ :=
    exists_open_diffeo_of_compact_injOn S.isOpen_baseOpenDom hB S.base_subset_dom
      S.contMDiffOn_baseMap S.bij_fderiv_baseMap S.injOn_base
  let U : Set (Euc2 × Euc2) :=
    (euc2ProdToEuc4 ⁻¹' W) ∩
      ((S.baseMap ∘ euc2ProdToEuc4) ⁻¹' (V \ T)) ∩
      {z | ‖z.1‖ < 1 ∧ ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖z.1 - punctureCenter S.toThickened.genus j‖}
  have hU : IsOpen U := by
    have hWpre : IsOpen (euc2ProdToEuc4 ⁻¹' W) :=
      hWo.preimage contDiff_euc2ProdToEuc4.continuous
    have hcd : ContinuousOn (S.baseMap ∘ euc2ProdToEuc4) (euc2ProdToEuc4 ⁻¹' W) :=
      S.contMDiffOn_baseMap.continuousOn.comp contDiff_euc2ProdToEuc4.continuous.continuousOn
        (fun _ hz => hWU hz)
    have h := hcd.isOpen_inter_preimage hWpre (hV.sdiff hT.isClosed)
    refine h.inter (IsOpen.inter (s := {z : Euc2 × Euc2 | ‖z.1‖ < 1})
      (t := {z : Euc2 × Euc2 | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖z.1 - punctureCenter S.toThickened.genus j‖})
      (isOpen_lt continuous_fst.norm continuous_const) ?_)
    have heq : {z : Euc2 × Euc2 | ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus < ‖z.1 - punctureCenter S.toThickened.genus j‖} =
      ⋂ j : Fin S.toThickened.genus, {z | punctureRadius S.toThickened.genus <
        ‖z.1 - punctureCenter S.toThickened.genus j‖} := by ext z; simp
    change IsOpen {z : Euc2 × Euc2 | ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus < ‖z.1 - punctureCenter S.toThickened.genus j‖}
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm
  let Z : Set (Euc2 × Euc2) := {p} ×ˢ BoundaryS1
  have hZ : IsCompact Z := isCompact_singleton.prod (isCompact_sphere _ _)
  have hZU : Z ⊆ U := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hu' : u = p := hu
    subst u
    let z : StandardHandle := (⟨p,mem_closedBall_zero_iff.mpr hp.le⟩,⟨v,sphere_subset_closedBall hv⟩)
    have hzB : handleToEuc4 z ∈ B := ⟨z,fun j => (hpj j).le,rfl⟩
    have hzW := hBW hzB
    refine ⟨⟨hzW,hVmer ⟨v,hv⟩,?_⟩,hp,hpj⟩
    intro ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    have hs : S.baseMap (handleToEuc4 z) ∈
        (S.baseMap '' B) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨⟨_,hzB,rfl⟩,hj⟩
    change S.baseMap (handleToEuc4 z) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) at hs
    rw [S.base_inter_torus j] at hs
    obtain ⟨_,⟨q,hq,rfl⟩,heq⟩ := hs
    have hqB : handleToEuc4 q ∈ B := ⟨q,fun l => by
      -- Each puncture seam is part of the punctured base.
      exact punctureSeam_subset_puncturedDiscBase S.genus_pos j hq l,rfl⟩
    have he := hWinj (hBW hqB) hzW heq
    have hqz : q = z := isEmbedding_handleToEuc4.injective he
    rw [hqz] at hq
    exact (ne_of_gt (hpj j)) hq
  obtain ⟨d,hd,hthick⟩ := hZ.exists_thickening_subset_open hU hZU
  let a := min (d/2) (1/2)
  have ha : 0 < a := lt_min (half_pos hd) (by norm_num)
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have had : a ≤ d := (min_le_left _ _).trans (by linarith)
  have hband : normalMeridianBand p a ⊆ U := by
    intro z hz
    have hv : ‖z.2‖ ≠ 0 := by
      intro h
      have hh := hz.2
      rw [h,zero_sub,abs_neg,abs_one] at hh
      linarith
    let v := ‖z.2‖⁻¹ • z.2
    have hv1 : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (norm_ne_zero_iff.mp hv))),
        inv_mul_cancel₀ hv]
    have hdist : dist z.2 v = |‖z.2‖ - 1| := by
      rw [dist_eq_norm]
      have heq : z.2 - v = (1 - ‖z.2‖⁻¹) • z.2 := by simp [v,sub_smul]
      rw [heq,norm_smul,Real.norm_eq_abs,← abs_of_nonneg (norm_nonneg z.2),← abs_mul]
      congr 1
      field_simp
      rw [abs_of_nonneg (norm_nonneg z.2)]
      ring
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(p,v),⟨rfl,mem_sphere_zero_iff_norm.mpr hv1⟩,?_⟩
    rw [Prod.dist_eq,dist_eq_norm z.1 p,hdist]
    exact lt_of_lt_of_le (max_lt hz.1 hz.2) had
  refine ⟨a,W,inv,ha,ha1,hWo,hWU,hWinj,hWim,hInvcd,hInvL,hInvR,
    fun z hz => (hband hz).1.1,fun z hz => (hband hz).1.2.1,?_⟩
  intro z hz
  have hzu := hband hz
  have hzW : euc2ProdToEuc4 z ∈ W := hzu.1.1
  rw [S.thickening_eq]
  constructor
  · intro hm
    rcases hm with h | h
    · obtain ⟨_,⟨q,hq,rfl⟩,heq⟩ := h
      have hqB : handleToEuc4 q ∈ B := ⟨q,hq,rfl⟩
      have he := hWinj (hBW hqB) hzW heq
      have hz2 : q.2.1 = z.2 := by
        have he' := congrArg (fun x => (euc4ToEuc2Prod x).2) he
        simpa [euc4ToEuc2Prod_handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using he'
      rw [← hz2]
      exact norm_le_one_of_closedD2 q.2
    · exact False.elim (hzu.1.2.2 h)
  · intro hn
    let q : StandardHandle :=
      (⟨z.1,mem_closedBall_zero_iff.mpr hzu.2.1.le⟩,⟨z.2,mem_closedBall_zero_iff.mpr hn⟩)
    exact Or.inl ⟨handleToEuc4 q,⟨q,fun j => (hzu.2.2 j).le,rfl⟩,rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.exists_normalMeridianBand
