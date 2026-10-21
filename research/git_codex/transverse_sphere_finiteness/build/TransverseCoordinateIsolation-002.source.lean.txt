import TransverseCoordinateTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.TransverseSphereFiniteness
open CleanSphereArcs

/-- The inverse-function theorem on the actual difference map isolates the
original coincidence pair. No local injectivity is assumed. -/
theorem strict_difference_isolates (f g : Plane → Euclidean4) (p : Plane × Plane)
    (hp : f p.1 = g p.2) (L : (Plane × Plane) ≃L[ℝ] Euclidean4)
    (hL : HasStrictFDerivAt (sheetDifference f g) (L : (Plane × Plane) →L[ℝ] Euclidean4) p) :
    ∃ U : Set (Plane × Plane), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, f q.1 = g q.2 → q = p := by
  let e := hL.toOpenPartialHomeomorph (sheetDifference f g)
  refine ⟨e.source,e.open_source,hL.mem_toOpenPartialHomeomorph_source,?_⟩
  intro q hq hfg
  apply e.injOn hq hL.mem_toOpenPartialHomeomorph_source
  change sheetDifference f g q = sheetDifference f g p
  simp [sheetDifference,hfg,hp]

theorem coordinateCoincidenceTarget_holds : coordinateCoincidenceTarget := by
  intro f g _ _ p hp L hL
  exact strict_difference_isolates f g p hp L hL

end Poincare4D.TransverseSphereFiniteness
