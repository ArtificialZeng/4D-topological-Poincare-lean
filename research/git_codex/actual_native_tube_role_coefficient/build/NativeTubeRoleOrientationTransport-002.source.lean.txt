import NativeTubeRoleOrientationAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology.Manifold
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Explicit finite-index transport commutes with an actual orientation map. -/
theorem actual_orientation_map_cast {n m : ℕ} (h : n = m) (e : V ≃ₗ[ℝ] W)
    (o : Orientation ℝ V (Fin n)) :
    Orientation.map (Fin m) e (cast (congrArg (fun k => Orientation ℝ V (Fin k)) h) o) =
      cast (congrArg (fun k => Orientation ℝ W (Fin k)) h) (Orientation.map (Fin n) e o) := by
  cases h
  rfl

/-- The library's finite reindexing is the same canonical equality transport. -/
theorem actual_orientation_reindex_cast {n m : ℕ} (h : n = m)
    (o : Orientation ℝ V (Fin n)) :
    Orientation.reindex ℝ V (finCongr h) o =
      cast (congrArg (fun k => Orientation ℝ V (Fin k)) h) o := by
  cases h
  change Orientation.reindex ℝ V (Equiv.refl (Fin n)) o = o
  rw [Orientation.reindex_refl]
  rfl

/-- Rank-normalizing casts do not change the actual derivative-orientation
map; both finite-rank equalities are actual supplied type equalities. -/
theorem actual_tangent_orientation_rank_transport (e : V ≃ₗ[ℝ] W) (n : ℕ)
    (hV : Module.finrank ℝ V = n) (hW : Module.finrank ℝ W = n)
    (o : Orientation ℝ V (Fin n)) :
    tangentOrientationEquiv e
      (cast (congrArg (fun k => Orientation ℝ V (Fin k)) hV.symm) o) =
      cast (congrArg (fun k => Orientation ℝ W (Fin k)) hW.symm)
        (Orientation.map (Fin n) e o) := by
  unfold tangentOrientationEquiv
  change Orientation.reindex ℝ W (finCongr e.finrank_eq)
    (Orientation.map (Fin (Module.finrank ℝ V)) e
      (cast (congrArg (fun k => Orientation ℝ V (Fin k)) hV.symm) o)) = _
  rw [actual_orientation_map_cast hV.symm e o,actual_orientation_reindex_cast e.finrank_eq]
  simp only [cast_cast]

/-- Casting a genuine orientation field with its locality proof preserves
its evaluation. This isolates finite-index subtype bookkeeping. -/
theorem actual_orientation_field_cast_apply {X : Type} {n m : ℕ} (h : n = m)
    (P : ∀ k : ℕ, (X → Orientation ℝ V (Fin k)) → Prop)
    (f : {o : X → Orientation ℝ V (Fin n) // P n o}) (x : X) :
    (cast (congrArg (fun k => {o : X → Orientation ℝ V (Fin k) // P k o}) h) f).val x =
      cast (congrArg (fun k => Orientation ℝ V (Fin k)) h) (f.val x) := by
  cases h
  rfl

#print axioms actual_orientation_map_cast
#print axioms actual_orientation_reindex_cast
#print axioms actual_tangent_orientation_rank_transport
#print axioms actual_orientation_field_cast_apply
end Poincare4D.ActualNativeTubeRoleCoefficient
