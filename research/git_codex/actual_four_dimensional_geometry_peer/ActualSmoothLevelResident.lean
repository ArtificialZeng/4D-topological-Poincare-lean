import ActualFullLevelSmoothStructure
import ActualBoundaryResidents

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Topology.Morse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual native derivative of the original spatial-coordinate function
is nonzero at EVERY point, including both real native boundary ends. -/
theorem residentFunction_native_noncritical (w : ResidentW) :
    ¬IsCriticalPointAt nativeModel residentFunction w := by
  let U : Opens Euclidean4 := ⊤
  let b : Euclidean4 := EuclideanSpace.single 0 1
  let v : TangentSpace nativeModel w := (b,0)
  let P₀ : ResidentW → Euclidean4 := fun z => z.val.1
  have hPsmooth : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ P₀ :=
    contMDiff_fst.comp (contMDiff_subtype_val (I := nativeModel)
      (U := CappedBoundary.cappedOpen U))
  have hP : MDifferentiableAt nativeModel 𝓘(ℝ,Euclidean4) P₀ w :=
    hPsmooth.mdifferentiableAt (by simp)
  have hps : mfderiv nativeModel 𝓘(ℝ,Euclidean4) P₀ w =
      (mfderiv nativeModel 𝓘(ℝ,Euclidean4)
        (Prod.fst : Euclidean4 × unitInterval → Euclidean4) w.val).comp
        (mfderiv nativeModel nativeModel
          (Subtype.val : ResidentW → Euclidean4 × unitInterval) w) := by
    exact mfderiv_comp (I := nativeModel) (I' := nativeModel)
      (I'' := 𝓘(ℝ,Euclidean4)) w
      (mdifferentiableAt_fst (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
      (DifferentialGeometry.hasMFDerivAt_subtype_val (I := nativeModel)
        (CappedBoundary.cappedOpen U) w).mdifferentiableAt
  have hval : mfderiv nativeModel nativeModel
      (Subtype.val : ResidentW → Euclidean4 × unitInterval) w=
      ContinuousLinearMap.id ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) :=
    DifferentialGeometry.mfderiv_subtype_val (I := nativeModel) (CappedBoundary.cappedOpen U) w
  have hv : mfderiv nativeModel 𝓘(ℝ,Euclidean4) P₀ w v=b := by
    rw [hps]
    change (mfderiv nativeModel 𝓘(ℝ,Euclidean4)
      (Prod.fst : Euclidean4 × unitInterval → Euclidean4) w.val)
        ((mfderiv nativeModel nativeModel
          (Subtype.val : ResidentW → Euclidean4 × unitInterval) w) v)=b
    rw [hval,mfderiv_fst]
    rfl
  let L : Euclidean4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  have hderiv := mfderiv_comp (I := nativeModel) (I' := 𝓘(ℝ,Euclidean4))
    (I'' := 𝓘(ℝ,ℝ)) w L.mdifferentiableAt hP
  have hr : (mfderiv nativeModel 𝓘(ℝ,ℝ) residentFunction w v : ℝ)=1 := by
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (L ∘ P₀) w v : ℝ)=1
    rw [hderiv,ContinuousLinearMap.comp_apply,hv,ContinuousLinearMap.mfderiv_eq]
    change b 0=1
    simp [b]
  intro hc
  change mfderiv nativeModel 𝓘(ℝ,ℝ) residentFunction w=0 at hc
  rw [hc] at hr
  change (0 : ℝ)=1 at hr
  norm_num at hr

/-- A concrete original full level with real bottom AND top residents
instantiates the COMPLETE smooth-with-boundary theorem, so its regularity
requirements are not empty or formally impossible. -/
theorem actual_resident_full_level_smooth :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 4)
      (FullLevel (⊤ : Opens Euclidean4) residentFunction 0),
      let _ := cs
      IsManifold (𝓡∂ 4) ∞ (FullLevel (⊤ : Opens Euclidean4) residentFunction 0) ∧
      ContMDiff (𝓡∂ 4) nativeModel ∞
        (Subtype.val : FullLevel (⊤ : Opens Euclidean4) residentFunction 0 → ResidentW) ∧
      (𝓡∂ 4).IsBoundaryPoint actualBottomResident ∧
      (𝓡∂ 4).IsBoundaryPoint actualTopResident := by
  have hrI (w : FullLevel (⊤ : Opens Euclidean4) residentFunction 0)
      (_ : nativeModel.IsInteriorPoint w.val) : ¬IsCriticalPointAt nativeModel residentFunction w.val :=
    residentFunction_native_noncritical w.val
  have hrB (p : Euclidean4) (_ : residentFunction (bottom _ p)=0) :
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x => residentFunction (bottom _ x)) p :=
    coordinate_noncritical p
  have hrT (p : (⊤ : Opens Euclidean4)) (_ : residentFunction (top _ p)=0) :
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : (⊤ : Opens Euclidean4) =>
        residentFunction (top ((⊤ : Opens Euclidean4) : Set Euclidean4) x)) p := by
    intro hc
    apply coordinate_noncritical p.val
    change IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : (⊤ : Opens Euclidean4) => x.val 0) p at hc
    exact (isCriticalPointAt_subtype_iff (I := 𝓘(ℝ,Euclidean4))
      (f := fun x : Euclidean4 => x 0) (x := p) (⊤ : Opens Euclidean4)).mp hc
  obtain ⟨cs,h⟩ := exists_actual_full_level_smooth_structure (⊤ : Opens Euclidean4)
    residentFunction residentFunction_smooth 0 hrI hrB hrT
  let _ := cs
  change IsManifold (𝓡∂ 4) ∞ (FullLevel (⊤ : Opens Euclidean4) residentFunction 0) ∧
    ContMDiff (𝓡∂ 4) nativeModel ∞
      (Subtype.val : FullLevel (⊤ : Opens Euclidean4) residentFunction 0 → ResidentW) ∧ _ at h
  obtain ⟨hM,hinc,hbd⟩ := h
  refine ⟨cs,hM,hinc,?_,?_⟩
  · exact (hbd actualBottomResident).mpr (Or.inl ⟨0,rfl⟩)
  · exact (hbd actualTopResident).mpr (Or.inr ⟨actualTopResidentPoint,rfl⟩)

end Poincare4D.ActualRegularMiddleLevelSmooth
