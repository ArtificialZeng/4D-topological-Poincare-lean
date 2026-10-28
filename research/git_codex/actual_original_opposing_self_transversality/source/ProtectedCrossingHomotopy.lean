import ProtectedCrossingSelfCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingSelfTransversality
open Set Function Metric

/-- Concatenate the ACTUAL old and new paths with their exact protected-source,
exterior and every-time unique-crossing clauses. The smaller source ball is
checked explicitly; no endpoint-only relative-control implication is used. -/
theorem protected_crossing_homotopy_trans
    {X : Type} [TopologicalSpace X]
    (F g0 g : ℂ → X) (hF : Continuous F) (hg0 : Continuous g0) (hg : Continuous g)
    (p : ℂ) (r0 r R : ℝ) (hrr0 : r≤r0) (K : Set ℂ) (E : Set X)
    (H0 H1 : ContinuousMap (unitInterval × ℂ) X)
    (he0 : ∀ z, H0 (0,z)=F z ∧ H0 (1,z)=g0 z)
    (he1 : ∀ z, H1 (0,z)=g0 z ∧ H1 (1,z)=g z)
    (hf0 : ∀ t z, z∈closedBall p r0 → H0 (t,z)=F z)
    (hf1 : ∀ t z, z∈closedBall p r → H1 (t,z)=g0 z)
    (ho0 : ∀ t z, z∉ball (0:ℂ) (3*R) → H0 (t,z)=F z)
    (ho1 : ∀ t z, z∉ball (0:ℂ) (3*R) → H1 (t,z)=g0 z)
    (hu0 : ∀ t z, z∈K → (H0 (t,z)∈E ↔ z=p))
    (hu1 : ∀ t z, z∈K → (H1 (t,z)∈E ↔ z=p)) :
    ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=F z ∧ H (1,z)=g z) ∧
      (∀ t z, z∈closedBall p r → H (t,z)=F z) ∧
      (∀ t z, z∉ball (0:ℂ) (3*R) → H (t,z)=F z) ∧
      ∀ t z, z∈K → (H (t,z)∈E ↔ z=p) := by
  let A : ContinuousMap.Homotopy ⟨F,hF⟩ ⟨g0,hg0⟩ :=
    { toContinuousMap := H0, map_zero_left := fun z => (he0 z).1,
      map_one_left := fun z => (he0 z).2 }
  let B : ContinuousMap.Homotopy ⟨g0,hg0⟩ ⟨g,hg⟩ :=
    { toContinuousMap := H1, map_zero_left := fun z => (he1 z).1,
      map_one_left := fun z => (he1 z).2 }
  refine ⟨(A.trans B).toContinuousMap,?_,?_,?_,?_⟩
  · intro z
    exact ⟨(A.trans B).map_zero_left z,(A.trans B).map_one_left z⟩
  · intro t z hz
    have hz0 := closedBall_subset_closedBall hrr0 hz
    change (A.trans B) (t,z)=F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hf0 _ z hz0
    · exact (hf1 _ z hz).trans ((he0 z).2.symm.trans (hf0 1 z hz0))
  · intro t z hz
    change (A.trans B) (t,z)=F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact ho0 _ z hz
    · exact (ho1 _ z hz).trans ((he0 z).2.symm.trans (ho0 1 z hz))
  · intro t z hz
    change ((A.trans B) (t,z)∈E ↔ z=p)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hu0 _ z hz
    · exact hu1 _ z hz

end Poincare4D.ActualOriginalOpposingSelfTransversality
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.protected_crossing_homotopy_trans
