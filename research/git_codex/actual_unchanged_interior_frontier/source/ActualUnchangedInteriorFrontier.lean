import ActualInteriorAmbientCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUnchangedInteriorFrontier
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Manifold DifferentialGeometry.Topology.Morse
open ActualRegularMiddleLevel OriginalCountableMorseDecomposition
  ActualClosedTailCompactRegion ActualOpenHalfhandleFootPairChart ActualFootCornerPullback

/-- Height translation keeps the four transverse coordinates exactly fixed. -/
def heightTranslation (c : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 4)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 4)) where
  toFun y := (y.1+c,y.2)
  invFun y := (y.1-c,y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual R-only ambient IFT chart at an unchanged STRICT-INTERIOR retained
frontier point. The real retention neighborhood is internally supplied, then
intersected with the complement of the arbitrary closed obstacle. No global
boundaryless-W, ambient chart, derivative or retention certificate is assumed. -/
theorem exists_actual_unchanged_interior_chart {U : Opens P} (R : OriginalRealization U)
    (n : ℕ) (x : CappedCylinder (U:Set P))
    (hret : x∈retainedSet R n) (hlevel : R.function x=R.inputs.level n)
    (hclock : 0<(x.val.2:ℝ) ∧ (x.val.2:ℝ)<1)
    (C : Set (CappedCylinder (U:Set P))) (hC : IsClosed C) (hxC : x∉C) :
    ∃φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 4)) (CappedCylinder (U:Set P)),
      x∈φ.target ∧ (φ.symm x).1=0 ∧ ∀y∈φ.source,
        (φ y∈retainedSet R n ↔ 0≤y.1) ∧
        R.function (φ y)=R.inputs.level n+y.1 ∧
        φ y∉C ∧ φ y∉range (bottom (U:Set P)) ∧ φ y∉range (top (U:Set P)) := by
  have hreg : ¬IsCriticalPointAt nativeModel R.function x :=
    R.inputs.regular n x ⟨hlevel.ge,hlevel.le.trans (R.inputs.lower n).le⟩
  obtain ⟨ψ,hxψ,hheight,hinterior,hcenter⟩ :=
    exists_actual_interior_ambient_coordinates U R.function R.data.smooth x
      (strict_clock_interior x hclock) hreg
  let τ := heightTranslation (R.inputs.level n)
  let θ := τ.toOpenPartialHomeomorph.trans ψ
  have hxθ : x∈θ.target := ⟨hxψ,mem_univ _⟩
  have hcenterθ : (θ.symm x).1=0 := by
    change (ψ.symm x).1-R.inputs.level n=0
    rw [hcenter,hlevel]
    ring
  obtain ⟨V,hV,hRV,hactual⟩ := exists_actual_retention_neighborhood R n
  let O := V ∩ Cᶜ
  have hO : IsOpen O := hV.inter hC.isOpen_compl
  let φ := restrictTarget θ O hO
  have hxφ : x∈φ.target := ⟨hxθ,hRV hret,hxC⟩
  refine ⟨φ,hxφ,hcenterθ,?_⟩
  intro y hy
  have hyθ : y∈θ.source := hy.1
  have hyψ : τ y∈ψ.source := hyθ.2
  have hv : φ y∈V := hy.2.1
  have hc : φ y∉C := hy.2.2
  have hh : R.function (φ y)=R.inputs.level n+y.1 := by
    have h := hheight (τ y) hyψ
    change R.function (φ y)=y.1+R.inputs.level n at h
    exact h.trans (add_comm _ _)
  have hi := hinterior (τ y) hyψ
  have he := interior_excludes_ends (θ y) hi
  refine ⟨?_,hh,hc,he.1,he.2⟩
  rw [hactual (φ y) hv,hh]
  constructor <;> intro h <;> linarith

end Poincare4D.ActualUnchangedInteriorFrontier
