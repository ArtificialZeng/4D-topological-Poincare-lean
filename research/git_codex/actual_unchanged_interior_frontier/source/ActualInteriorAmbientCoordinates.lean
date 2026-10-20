import NativeInteriorLevel
import ActualFiniteIsolatedCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUnchangedInteriorFrontier
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Manifold DifferentialGeometry.Topology.Morse
open ActualRegularMiddleLevel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Native strict-clock points really belong to the genuine open interior.
No boundaryless structure on the whole capped cylinder is asserted. -/
theorem strict_clock_interior {U : Opens P} (x : CappedCylinder (U:Set P))
    (hx : 0<(x.val.2:ℝ) ∧ (x.val.2:ℝ)<1) : nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x∉nativeModel.boundary (CappedCylinder (U:Set P))
  rw [CappedBoundary.boundary_eq_ends U]
  rintro (⟨p,hp⟩ | ⟨p,hp⟩)
  · have he := congrArg (fun z : CappedCylinder (U:Set P) => (z.val.2:ℝ)) hp
    change (0:ℝ)=(x.val.2:ℝ) at he
    linarith [hx.1]
  · have he := congrArg (fun z : CappedCylinder (U:Set P) => (z.val.2:ℝ)) hp
    change (1:ℝ)=(x.val.2:ℝ) at he
    linarith [hx.2]

/-- A genuine interior point excludes BOTH literal physical ends. -/
theorem interior_excludes_ends {U : Opens P} (x : CappedCylinder (U:Set P))
    (hx : nativeModel.IsInteriorPoint x) :
    x∉range (bottom (U:Set P)) ∧ x∉range (top (U:Set P)) := by
  have hn := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx
  change x∉nativeModel.boundary (CappedCylinder (U:Set P)) at hn
  rw [CappedBoundary.boundary_eq_ends U] at hn
  exact ⟨fun h=>hn (Or.inl h),fun h=>hn (Or.inr h)⟩

/-- Preserve the actual ambient IFT output rather than discard it to a
level-only chart. The boundaryless IFT is applied ONLY on ActualInterior U.
The actual open-subspace inclusion returns its ambient chart to literal W. -/
theorem exists_actual_interior_ambient_coordinates
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (x : CappedCylinder (U:Set P)) (hx : nativeModel.IsInteriorPoint x)
    (hreg : ¬IsCriticalPointAt nativeModel g x) :
    ∃φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 4)) (CappedCylinder (U:Set P)),
      x∈φ.target ∧
      (∀y∈φ.source,g (φ y)=y.1) ∧
      (∀y∈φ.source,nativeModel.IsInteriorPoint (φ y)) ∧
      (φ.symm x).1=g x := by
  let _ := actualInteriorAtlas U
  let _ : IsManifold 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ (ActualInterior U) :=
    interiorIsManifold nativeModel ∞
  let w : ActualInterior U := ⟨x,hx⟩
  obtain ⟨Φ,hw,-,hcoord⟩ := RegularLevel.exists_product_coordinates_of_contMDiffOn
    (m:=4) interiorModel (by simp [MorseModel]) isOpen_univ
    (interiorFunction_smooth U g hg).contMDiffOn (mem_univ w)
    (interiorFunction_noncritical U g hg w hreg)
  let ι := (intrinsicInterior nativeModel ∞ (by simp) (M:=CappedCylinder (U:Set P))).openPartialHomeomorphSubtypeCoe ⟨w⟩
  let φ := Φ.toOpenPartialHomeomorph.symm.trans ι
  have hsource : Φ w∈φ.source := ⟨Φ.map_source hw,mem_univ _⟩
  have hvalue : φ (Φ w)=x := by
    change (Φ.symm (Φ w)).val=x
    exact congrArg Subtype.val (Φ.toPartialEquiv.left_inv hw)
  have htarget : x∈φ.target := hvalue ▸ φ.map_source hsource
  have hheight (y) (hy : y∈φ.source) : g (φ y)=y.1 := by
    have h := hcoord (Φ.symm y) (Φ.map_target hy.1)
    exact h.symm.trans (congrArg Prod.fst (Φ.toPartialEquiv.right_inv hy.1))
  refine ⟨φ,htarget,hheight,?_,?_⟩
  · intro y _
    exact (Φ.symm y).property
  · have h := φ.left_inv hsource
    rw [hvalue] at h
    rw [h]
    exact hcoord w hw

end Poincare4D.ActualUnchangedInteriorFrontier
