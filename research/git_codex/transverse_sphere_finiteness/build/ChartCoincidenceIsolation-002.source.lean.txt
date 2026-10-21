import TransverseSphereTarget
import TransverseCoordinateIsolation

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.TransverseSphereFiniteness
universe u
open CleanSphereArcs

/-- Pull the IFT neighbourhood back through the actual two source charts.
Continuity is needed only on their open sources. -/
theorem source_charts_isolate {V : Type u} [TopologicalSpace V]
    (f g : C(SphereTwo,V))
    (p : SphereTwo × SphereTwo) (hp : p ∈ coincidencePairs f g) :
    ∀ (A B : OpenPartialHomeomorph SphereTwo Plane) (T : V → Euclidean4),
      p.1 ∈ A.source → p.2 ∈ B.source →
      ∀ L : (Plane × Plane) ≃L[ℝ] Euclidean4,
      HasStrictFDerivAt (sheetDifference (chartSheet f A T) (chartSheet g B T))
        (L : (Plane × Plane) →L[ℝ] Euclidean4) (A p.1,B p.2) →
    ∃ U : Set (SphereTwo × SphereTwo), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, q ∈ coincidencePairs f g → q = p := by
  intro A B T ha hb L hL
  have heq : chartSheet f A T (A p.1) = chartSheet g B T (B p.2) := by
    simp only [chartSheet,A.left_inv ha,B.left_inv hb]
    rw [show f p.1 = g p.2 from hp]
  obtain ⟨N,hN,hpN,hiso⟩ := strict_difference_isolates _ _ (A p.1,B p.2) heq L hL
  let E := A.prod B
  let U := E.source ∩ E ⁻¹' N
  have hopen : IsOpen U := E.continuousOn.isOpen_inter_preimage E.open_source hN
  refine ⟨U,hopen,⟨⟨ha,hb⟩,hpN⟩,?_⟩
  intro q hq hqfg
  have hqeq : chartSheet f A T (A q.1) = chartSheet g B T (B q.2) := by
    simp only [chartSheet,A.left_inv hq.1.1,B.left_inv hq.1.2]
    rw [show f q.1 = g q.2 from hqfg]
  exact E.injOn hq.1 ⟨ha,hb⟩ (hiso (A q.1,B q.2) hq.2 hqeq)

theorem chart_transverse_isolates {V : Type u} [TopologicalSpace V]
    (f g : C(SphereTwo,V)) (ht : ChartTransverse f g)
    (p : SphereTwo × SphereTwo) (hp : p ∈ coincidencePairs f g) :
    ∃ U : Set (SphereTwo × SphereTwo), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, q ∈ coincidencePairs f g → q = p := by
  obtain ⟨A,B,T,ha,hb,_,L,hL⟩ := ht p.1 p.2 hp
  exact source_charts_isolate f g p hp A B T ha hb L hL

theorem extended_chart_transverse_isolates {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V]
    [ChartedSpace H V] (f g : C(SphereTwo,V)) (ht : ExtendedChartTransverse J f g)
    (p : SphereTwo × SphereTwo) (hp : p ∈ coincidencePairs f g) :
    ∃ U : Set (SphereTwo × SphereTwo), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, q ∈ coincidencePairs f g → q = p := by
  obtain ⟨A,B,ha,hb,L,hL⟩ := ht p.1 p.2 hp
  exact source_charts_isolate f g p hp A B (extChartAt J (f p.1)) ha hb L hL

end Poincare4D.TransverseSphereFiniteness
