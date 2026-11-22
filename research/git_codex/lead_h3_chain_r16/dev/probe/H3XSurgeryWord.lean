import H3XSurgeryConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual lower-to-middle route, once the native circle surgeries
have been extracted from the marked Morse filtration. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H3X

private abbrev SurgerySphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
private abbrev SurgeryDisk (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

private theorem sphere_connected_for_surgery {n : ℕ} (hn : 1 < n) :
    IsPathConnected (SurgerySphere n) := by
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hn

structure CircleSurgeryStep {X : Type*} [TopologicalSpace X] (L M : Set X) where
  tube : Set L
  tube_closed : IsClosed tube
  frontier_model : frontier tube ≃ₜ SurgerySphere 2 × SurgerySphere 3
  keep : C(((interior tube)ᶜ : Set L),X)
  keep_emb : IsEmbedding keep
  filling : Set X
  filling_model : filling ≃ₜ SurgeryDisk 2 × SurgerySphere 3
  attached : (range keep ∩ filling).Nonempty
  result : M = range keep ∪ filling

theorem CircleSurgeryStep.connected {X : Type*} [TopologicalSpace X] {L M : Set X}
    (step : CircleSurgeryStep L M) (hL : IsPathConnected L) : IsPathConnected M := by
  letI := isPathConnected_iff_pathConnectedSpace.mp hL
  letI : PathConnectedSpace (SurgerySphere 2) :=
    isPathConnected_iff_pathConnectedSpace.mp (sphere_connected_for_surgery (n := 2) (by decide))
  letI : PathConnectedSpace (SurgerySphere 3) :=
    isPathConnected_iff_pathConnectedSpace.mp (sphere_connected_for_surgery (n := 3) (by decide))
  letI : PathConnectedSpace (SurgeryDisk 2) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩)
  have hfront : IsPathConnected (frontier step.tube) :=
    isPathConnected_iff_pathConnectedSpace.mpr
      (step.frontier_model.symm.surjective.pathConnectedSpace step.frontier_model.symm.continuous)
  have hfill : IsPathConnected step.filling :=
    isPathConnected_iff_pathConnectedSpace.mpr
      (step.filling_model.symm.surjective.pathConnectedSpace step.filling_model.symm.continuous)
  rw [step.result]
  exact circle_surgery_glue_connected step.tube_closed hfront step.keep hfill step.attached

def CircleSurgeryRel {X : Type*} [TopologicalSpace X] (L M : Set X) : Prop :=
  Nonempty (CircleSurgeryStep L M)

theorem circle_surgery_word_connected {X : Type*} [TopologicalSpace X] {L M : Set X}
    (word : Relation.ReflTransGen CircleSurgeryRel L M) (hL : IsPathConnected L) :
    IsPathConnected M := by
  induction word with
  | refl => exact hL
  | tail _ step ih =>
    obtain ⟨step⟩ := step
    exact step.connected ih

#print axioms CircleSurgeryStep.connected
#print axioms circle_surgery_word_connected
end Poincare4D.H3X
