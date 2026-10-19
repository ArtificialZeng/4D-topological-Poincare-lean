import FullLevelTopologicalAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original capped W over all E4, not an assumed abstract boundary model. -/
abbrev ResidentW := CappedCylinder ((⊤ : Opens Euclidean4) : Set Euclidean4)

/-- A regular spatial-coordinate level meets both ACTUAL physical ends. -/
def residentFunction (w : ResidentW) : ℝ := w.val.1 0

theorem residentFunction_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ residentFunction := by
  exact (EuclideanSpace.proj (0 : Fin 4) : Euclidean4 →L[ℝ] ℝ).contMDiff.comp
    (contMDiff_fst.comp (contMDiff_subtype_val (I := nativeModel)
      (U := CappedBoundary.cappedOpen (⊤ : Opens Euclidean4))))

theorem coordinate_noncritical (p : Euclidean4) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : Euclidean4 => x 0) p := by
  intro hc
  change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
    (EuclideanSpace.proj (0 : Fin 4) : Euclidean4 →L[ℝ] ℝ) p=0 at hc
  have hh := congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) hc
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hh
  change (EuclideanSpace.single 0 1 : Euclidean4) 0=(0 : ℝ) at hh
  simp at hh

def actualBottomResident : FullLevel (⊤ : Opens Euclidean4) residentFunction 0 :=
  ⟨bottom _ 0,rfl⟩

def actualTopResidentPoint : (⊤ : Opens Euclidean4) := ⟨0,mem_univ _⟩

def actualTopResident : FullLevel (⊤ : Opens Euclidean4) residentFunction 0 :=
  ⟨top _ actualTopResidentPoint,rfl⟩

/-- Concrete endpoint resident verifies that the boundary-chart contract
has real inhabitants and actual nonzero end derivatives. -/
theorem actual_bottom_resident_has_halfspace_chart :
    ∃ E : OpenPartialHomeomorph (FullLevel (⊤ : Opens Euclidean4) residentFunction 0)
      (EuclideanHalfSpace 4), actualBottomResident∈E.source ∧
      ∀ w∈E.source, ((E w).val 0=0 ↔
        w.val∈range (bottom ((⊤ : Opens Euclidean4) : Set Euclidean4)) ∪
          range (top ((⊤ : Opens Euclidean4) : Set Euclidean4))) := by
  apply exists_bottom_level_halfspace_chart (⊤ : Opens Euclidean4) residentFunction
    residentFunction_smooth 0 0 rfl
  exact coordinate_noncritical 0

theorem actual_top_resident_has_halfspace_chart :
    ∃ E : OpenPartialHomeomorph (FullLevel (⊤ : Opens Euclidean4) residentFunction 0)
      (EuclideanHalfSpace 4), actualTopResident∈E.source ∧
      ∀ w∈E.source, ((E w).val 0=0 ↔
        w.val∈range (bottom ((⊤ : Opens Euclidean4) : Set Euclidean4)) ∪
          range (top ((⊤ : Opens Euclidean4) : Set Euclidean4))) := by
  apply exists_top_level_halfspace_chart (⊤ : Opens Euclidean4) residentFunction
    residentFunction_smooth 0 actualTopResidentPoint rfl
  intro hc
  apply coordinate_noncritical (0 : Euclidean4)
  change IsCriticalPointAt 𝓘(ℝ,Euclidean4)
    (fun x : (⊤ : Opens Euclidean4) => x.val 0) actualTopResidentPoint at hc
  exact (isCriticalPointAt_subtype_iff (I := 𝓘(ℝ,Euclidean4))
    (f := fun x : Euclidean4 => x 0) (x := actualTopResidentPoint) (⊤ : Opens Euclidean4)).mp hc

end Poincare4D.ActualRegularMiddleLevelBoundary
