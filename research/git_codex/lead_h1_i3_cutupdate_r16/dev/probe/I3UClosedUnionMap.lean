import I3CStatements

noncomputable section
set_option autoImplicit false

open Set Function Topology
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3U

variable {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]

/-- Glue maps on a union of two closed subspaces, keeping the exact
restrictions to both subspaces. -/
theorem closed_union_map {A D : Set Z} (hA : IsClosed A) (hD : IsClosed D)
    (f : C(A,T)) (g : C(D,T)) (hEq : ∀ z (ha : z ∈ A) (hd : z ∈ D), f ⟨z,ha⟩ = g ⟨z,hd⟩) :
    ∃ F : C((A ∪ D : Set Z),T),
      (∀ a : A, F ⟨a.val,Or.inl a.property⟩ = f a) ∧
      ∀ d : D, F ⟨d.val,Or.inr d.property⟩ = g d := by
  classical
  let h (x : (A ∪ D : Set Z)) : T :=
    if ha : x.val ∈ A then f ⟨x.val,ha⟩ else g ⟨x.val,x.property.resolve_left ha⟩
  let A' : Set (A ∪ D : Set Z) := Subtype.val ⁻¹' A
  let D' : Set (A ∪ D : Set Z) := Subtype.val ⁻¹' D
  have hLeft (x : (A ∪ D : Set Z)) (ha : x ∈ A') : h x = f ⟨x.val,ha⟩ :=
    dite_eq_left ha
  have hRight (x : (A ∪ D : Set Z)) (hd : x ∈ D') : h x = g ⟨x.val,hd⟩ := by
    dsimp [h]
    split_ifs with ha
    · exact hEq x.val ha hd
    · rfl
  have hAL : ContinuousOn h A' := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
      (fun x => (hLeft x.val x.property).symm)
  have hDR : ContinuousOn h D' := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (g.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
      (fun x => (hRight x.val x.property).symm)
  have hCov : A' ∪ D' = univ := eq_univ_of_forall fun x => x.property
  have hC : Continuous h := by
    have hc := hAL.union_of_isClosed hDR (hA.preimage continuous_subtype_val)
      (hD.preimage continuous_subtype_val)
    rwa [hCov,continuousOn_univ] at hc
  exact ⟨⟨h,hC⟩,fun a => hLeft _ a.property,fun d => hRight _ d.property⟩

end Poincare4D.H1.Handle.I3U
