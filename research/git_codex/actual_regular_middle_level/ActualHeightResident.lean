import PointwiseLevelCharts
import BoundaryTangentRightInverse
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevel
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The actual physical height has a genuinely nonzero ambient derivative,
including at native boundary points. Its native Icc unit vector is the
orientation-correct one, not a falsely identified Euclidean constant. -/
theorem physical_height_noncritical (U : Opens P) (w : CappedCylinder (U : Set P)) :
    ¬IsCriticalPointAt nativeModel (BoundaryCompatibleSeed.height U) w := by
  let p : CappedCylinder (U : Set P) → unitInterval := fun x => x.val.2
  have hpsmooth : ContMDiff nativeModel (𝓡∂ 1) ∞ p :=
    contMDiff_snd.comp (contMDiff_subtype_val (I := nativeModel)
      (U := CappedBoundary.cappedOpen U))
  have hp := hpsmooth.mdifferentiableAt (x := w) (by simp)
  have hc := mfderiv_comp (I := nativeModel) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ,ℝ)) w
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)) hp
  have hps : mfderiv nativeModel (𝓡∂ 1) p w =
      (mfderiv nativeModel (𝓡∂ 1) (Prod.snd : P × unitInterval → unitInterval) w.val).comp
        (mfderiv nativeModel nativeModel
          (Subtype.val : CappedCylinder (U : Set P) → P × unitInterval) w) := by
    exact mfderiv_comp (I := nativeModel) (I' := nativeModel) (I'' := 𝓡∂ 1) w
      (mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
      (DifferentialGeometry.hasMFDerivAt_subtype_val (I := nativeModel)
        (CappedBoundary.cappedOpen U) w).mdifferentiableAt
  have hval : mfderiv nativeModel nativeModel
      (Subtype.val : CappedCylinder (U : Set P) → P × unitInterval) w =
      ContinuousLinearMap.id ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) :=
    DifferentialGeometry.mfderiv_subtype_val (I := nativeModel) (CappedBoundary.cappedOpen U) w
  let v : TangentSpace nativeModel w := (0,(1 : TangentSpace (𝓡∂ 1) w.val.2))
  have hpv : mfderiv nativeModel (𝓡∂ 1) p w v = 1 := by
    rw [hps]
    change (mfderiv nativeModel (𝓡∂ 1)
      (Prod.snd : P × unitInterval → unitInterval) w.val)
        ((mfderiv nativeModel nativeModel
          (Subtype.val : CappedCylinder (U : Set P) → P × unitInterval) w) v) = 1
    rw [hval]
    rw [mfderiv_snd]
    rfl
  have hv : (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) w v : ℝ) = 1 := by
    change (mfderiv nativeModel 𝓘(ℝ,ℝ)
      ((Subtype.val : unitInterval → ℝ) ∘ p) w v : ℝ) = 1
    rw [hc,ContinuousLinearMap.comp_apply,hpv]
    exact mfderiv_subtypeVal_Icc_one w.val.2
  intro hz
  change mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) w = 0 at hz
  rw [hz] at hv
  change (0 : ℝ) = 1 at hv
  norm_num at hv

/-- Actual resident of the unchanged cap over all Euclidean4. -/
def heightResident : CappedCylinder ((⊤ : Opens Euclidean4) : Set Euclidean4) :=
  ⟨(0,⟨(1 : ℝ)/2,by norm_num⟩),Or.inl (by change (1 : ℝ)/2 < 1; norm_num)⟩

theorem heightResident_interior : nativeModel.IsInteriorPoint heightResident := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint heightResident).mpr
  change heightResident ∉ nativeModel.boundary
    (CappedCylinder ((⊤ : Opens Euclidean4) : Set Euclidean4))
  rw [show nativeModel.boundary
      (CappedCylinder ((⊤ : Opens Euclidean4) : Set Euclidean4)) =
      range (bottom ((⊤ : Opens Euclidean4) : Set Euclidean4)) ∪
        range (top ((⊤ : Opens Euclidean4) : Set Euclidean4)) from
      CappedBoundary.boundary_eq_ends (⊤ : Opens Euclidean4)]
  rintro (⟨x,hx⟩ | ⟨x,hx⟩)
  · have h := congrArg (fun z => (z.val.2 : ℝ)) hx
    norm_num [heightResident,bottom] at h
  · have h := congrArg (fun z => (z.val.2 : ℝ)) hx
    norm_num [heightResident,top] at h

/-- Nonvacuous original 1/2-level point, with its actual native derivative. -/
def actualHeightLevelResident : InteriorLevel (⊤ : Opens Euclidean4)
    (BoundaryCompatibleSeed.height (⊤ : Opens Euclidean4)) ((1 : ℝ)/2) :=
  ⟨heightResident,rfl,heightResident_interior⟩

theorem actualHeightLevel_has_chart :
    ∃ e : OpenPartialHomeomorph
      (InteriorLevel (⊤ : Opens Euclidean4)
        (BoundaryCompatibleSeed.height (⊤ : Opens Euclidean4)) ((1 : ℝ)/2)) Euclidean4,
      actualHeightLevelResident ∈ e.source :=
  exists_actual_interior_level_chart (⊤ : Opens Euclidean4)
    (BoundaryCompatibleSeed.height (⊤ : Opens Euclidean4))
    (ActualBoundaryPreservingLevelFlow.physical_height_smooth (⊤ : Opens Euclidean4))
    ((1 : ℝ)/2) actualHeightLevelResident
    (physical_height_noncritical _ heightResident)

end Poincare4D.ActualRegularMiddleLevel
