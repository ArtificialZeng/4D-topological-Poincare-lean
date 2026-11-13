import HA3Collar
import InteriorRegularSlabField

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem hlf_rate_smooth {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    {O : Set (W U)} {V : (w : W U) → TangentSpace nativeModel w}
    (hV : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun w => (⟨w,V w⟩ : TangentBundle nativeModel (W U))) O) :
    ContMDiffOn nativeModel 𝓘(ℝ) ∞ (fun w => haD f w (V w)) O := by
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn
    ((hf.contMDiff_tangentMap (by simp)).comp_contMDiffOn hV)

theorem hlf_Qb_smooth {X : Set (W U)} (N : NeatFrontier U X) :
    ContMDiff nativeModel 𝓘(ℝ) ∞ (haQb N) :=
  N.smooth.comp (ha_bottom_smooth.comp haPi_smooth)

theorem hlf_Qt_smooth {X : Set (W U)} (N : NeatFrontier U X) :
    ContMDiffOn nativeModel 𝓘(ℝ) ∞ (haQt N) {y | haPi U y ∈ U} := by
  intro w hw
  let e := openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨⟨haPi U w, hw⟩⟩
  have hm : MapsTo (haPi U) {y : W U | haPi U y ∈ U} e.target := by
    intro y hy
    rw [openSubtypePartialDiffeomorph_target]; exact hy
  have hg := (N.smooth.comp ha_top_smooth).comp_contMDiffOn
    (e.contMDiffOn_invFun.comp haPi_smooth.contMDiffOn hm)
  apply hg.congr _ w hw
  intro y hy
  change haPi U y ∈ U at hy
  unfold haQt
  rw [dite_eq_left hy]
  congr 2
  apply Subtype.ext
  exact (e.right_inv' (hm hy)).symm

theorem hlf_bottom_rate {X : Set (W U)} (N : NeatFrontier U X) (p : P)
    (v : TangentSpace nativeModel (bottom (U : Set P) p))
    (hv : haD (haHeight U) _ v = 0) :
    haD N.ρ _ v = haD (haQb N) _ v := by
  obtain ⟨u,hu⟩ := ha_bottom_range p _ rfl v hv
  unfold haD
  rw [← hu]
  have h1 := mfderiv_comp p (N.smooth.mdifferentiableAt (by simp))
    (ha_bottom_smooth.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p ((hlf_Qb_smooth N).mdifferentiableAt (by simp))
    (ha_bottom_smooth.mdifferentiableAt (by simp))
  have he : N.ρ ∘ bottom (U : Set P) = haQb N ∘ bottom (U : Set P) := rfl
  rw [he] at h1
  exact DFunLike.congr_fun (h1.symm.trans h2) u

theorem hlf_local_interior {X : Set (W U)} (N : NeatFrontier U X) (w : W U)
    (hw : N.ρ w = N.c) (hi : w ∈ interiorStratum U) :
    ∃ O : Set (W U), IsOpen O ∧ w ∈ O ∧ ∃ V : (y : W U) → TangentSpace nativeModel y,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) O ∧
      (∀ y ∈ O, haD N.ρ y (V y) = 1) ∧ O ⊆ interiorStratum U := by
  have hb := CappedBoundary.boundary_eq_ends (E := Euclidean4) U
  have hin : nativeModel.IsInteriorPoint w := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint w).mpr
    intro h
    exact hi (hb ▸ h)
  obtain ⟨O,hwO,hO,hOi,V,hV,hr⟩ := RegularSlabFields.exists_interior_local_field
    nativeModel N.ρ N.smooth w hin (N.regular w hw)
  refine ⟨O,hO,hwO,fun y => -V y,hV.neg_section,?_,?_⟩
  · intro y hy
    have h := hr y hy
    change haD N.ρ y (V y) = -1 at h
    change mfderiv nativeModel 𝓘(ℝ) N.ρ y (-V y) = 1
    rw [map_neg]
    change mfderiv nativeModel 𝓘(ℝ) N.ρ y (V y) = -1 at h
    rw [h]
    norm_num
  · intro y hy
    change y ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
    rw [← hb]
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint y).mp (hOi hy)
end Poincare4D.H1.Handle
