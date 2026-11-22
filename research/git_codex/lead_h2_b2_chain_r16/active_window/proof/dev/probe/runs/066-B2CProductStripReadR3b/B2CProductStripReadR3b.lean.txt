import B2CProductDynamicsBoundR3b
import B2CFlowSegmentR3b
import NativeGradientFlowLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductBornStateR3b
variable (B : B2CProductBornStateR3b)

theorem image_openBox_open : IsOpen (B.e '' B.openBox) :=
  B.e.toOpenPartialHomeomorph.isOpen_image_of_subset_source B.openBox_open
    (B.openBox_sub.trans B.box_source)

theorem image_box_mem_target {x : ProductNativeR3b} (hx : x ∈ B.e '' B.box) :
    x ∈ B.e5.target := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact B.e5.map_source (B.box_source5 hy)

theorem read_image_box {x : ProductNativeR3b} (hx : x ∈ B.e '' B.box) :
    B.e5.symm x ∈ B.box := by
  obtain ⟨y,hy,rfl⟩ := hx
  have he := B.e5.toOpenPartialHomeomorph.left_inv (B.box_source5 hy)
  change B.e5.symm (B.e5 y) ∈ _
  rw [show B.e5.symm (B.e5 y) = y from he]
  exact hy

theorem write_read_box {x : ProductNativeR3b} (hx : x ∈ B.e '' B.box) :
    B.e5 (B.e5.symm x) = x :=
  B.e5.toOpenPartialHomeomorph.right_inv (B.image_box_mem_target hx)

theorem read_image_openBox {x : ProductNativeR3b} (hx : x ∈ B.e '' B.openBox) :
    B.e5.symm x ∈ B.openBox := by
  obtain ⟨y,hy,rfl⟩ := hx
  have he := B.e5.toOpenPartialHomeomorph.left_inv (B.box_source5 (B.openBox_sub hy))
  change B.e5.symm (B.e5 y) ∈ _
  rw [show B.e5.symm (B.e5 y) = y from he]
  exact hy

end B2CProductBornStateR3b
namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B)

def read (x : ProductNativeR3b) (t : ℝ) : E5 := B.e5.symm (C.flow.flow t x)

theorem read_continuousOn {x : ProductNativeR3b} {J : Set ℝ}
    (hmem : MapsTo (fun t => C.flow.flow t x) J (B.e '' B.box)) :
    ContinuousOn (C.read x) J :=
  B.e5.symm.contMDiffOn.continuousOn.comp ((C.flow.smooth.comp (contMDiff_id.prodMk contMDiff_const) :
      ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ (fun t => C.flow.flow t x)).continuous.continuousOn)
    (fun _ ht => B.image_box_mem_target (hmem ht))

theorem read_deriv {x : ProductNativeR3b} {t : ℝ}
    (ht : C.flow.flow t x ∈ B.e '' B.box) :
    HasFDerivAt (C.read x) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (C.fieldInChart (C.read x t))) t := by
  have hD := B.e5.symm.mdifferentiableAt (by simp) (B.image_box_mem_target ht)
  have he := (C.flow.integral x) t
  have hComp := hD.hasMFDerivAt.comp t he
  have hv : C.fieldInChart (C.read x t) =
      mfderiv fiveModel 𝓘(ℝ,E5) B.e5.symm (C.flow.flow t x) (C.strip.V (C.flow.flow t x)) := by
    unfold fieldInChart B2CProductBornStateR3b.readV read
    rw [B.write_read_box ht]
    rfl
  have hComp' := hasMFDerivAt_iff_hasFDerivAt.mp hComp
  change HasFDerivAt (C.read x) _ t at hComp'
  apply hComp'.congr_fderiv
  apply ContinuousLinearMap.ext_ring
  change mfderiv fiveModel 𝓘(ℝ,E5) B.e5.symm (C.flow.flow t x)
      ((1 : ℝ) • C.strip.V (C.flow.flow t x)) = (1 : ℝ) • C.fieldInChart (C.read x t)
  simpa only [one_smul] using hv.symm

theorem coord_deriv {x : ProductNativeR3b} {t : ℝ}
    (ht : C.flow.flow t x ∈ B.e '' B.box) (i : Fin 5) :
    HasDerivAt (fun u => C.read x u i) (C.fieldInChart (C.read x t) i) t := by
  have h := (ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ).hasFDerivAt.comp t (C.read_deriv ht)
  rw [hasDerivAt_iff_hasFDerivAt]
  change HasFDerivAt ((ContinuousLinearMap.proj i : E5 →L[ℝ] ℝ) ∘ C.read x) _ t
  exact h

/-- Coordinates transverse to the birth axis cannot start growing from
zero along any closed segment read in the birth chart. -/
theorem coord_zero {x : ProductNativeR3b} {s t : ℝ}
    (hmem : MapsTo (fun u => C.flow.flow u x) (uIcc s t) (B.e '' B.box))
    {i : Fin 5} (hi : i ≠ 0) (hzero : C.read x s i = 0) :
    C.read x t i = 0 := by
  obtain ⟨L,hL,hBound⟩ := C.uniform_coord_bound
  have hder (u : ℝ) (hu : u ∈ uIcc s t) :=
    C.coord_deriv (hmem hu) i
  have hC : ContinuousOn (fun u => C.read x u i) (uIcc s t) :=
    (continuous_apply i).comp_continuousOn (C.read_continuousOn hmem)
  by_cases h : s ≤ t
  · rw [uIcc_of_le h] at hder hC hmem
    exact b2c_zero_on_segmentR3b h hC
      (fun u hu => (hder u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => hBound _ (B.read_image_box (hmem (Ico_subset_Icc_self hu))) i hi) hzero
  · let g := fun u : ℝ => C.read x (-u) i
    have h' : -s ≤ -t := neg_le_neg (le_of_not_ge h)
    have hs (u : ℝ) (hu : u ∈ Icc (-s) (-t)) : -u ∈ uIcc s t := by
      rw [uIcc_comm,uIcc_of_le (le_of_not_ge h)]
      exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have hg : ContinuousOn g (Icc (-s) (-t)) :=
      hC.comp continuous_neg.continuousOn hs
    have hD (u : ℝ) (hu : u ∈ Ico (-s) (-t)) :
        HasDerivWithinAt g (-C.fieldInChart (C.read x (-u)) i) (Ici u) u := by
      have he := (hder (-u) (hs u (Ico_subset_Icc_self hu))).comp u ((hasDerivAt_id u).neg)
      change HasDerivAt g _ u at he
      simpa only [id,mul_neg,mul_one] using he.hasDerivWithinAt (s := Ici u)
    have he := b2c_zero_on_segmentR3b h' hg hD
      (fun u hu => by
        rw [norm_neg]
        exact hBound _ (B.read_image_box (hmem (hs u (Ico_subset_Icc_self hu)))) _ hi)
      (by simpa [g] using hzero)
    simpa [g] using he

end B2CProductCubicStripR3b
end Poincare4D.B2S
