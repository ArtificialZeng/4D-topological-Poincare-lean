import Poincare4D.LocalReplacementAdmissibility

/-!
# Exact graph of the glued common-part homeomorphism

Relative clopen gluing supplies an actual homeomorphism. Base compatibility
then keeps every related pair in the same piece, so the two proved local
graph identities give the exact graph identity on the entire common region.
-/

noncomputable section

open Set Topology

namespace Poincare4D.LocalReplacementCommonGraph

open LocalReplacementAdmissibility

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Exact graph identities on separated pieces glue to an exact graph identity
on their union, provided the relation respects the actual base maps. -/
theorem gluePreimageHomeomorph_graph
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {C D : Set Z} (hCD : MutuallySeparated C D)
    (R : Relation X Y) (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (kC : (r ⁻¹' C) ≃ₜ (s ⁻¹' C)) (kD : (r ⁻¹' D) ≃ₜ (s ⁻¹' D))
    (hC : ∀ x : r ⁻¹' C, ∀ y : s ⁻¹' C, (x.1, y.1) ∈ R ↔ (kC x).1 = y.1)
    (hD : ∀ x : r ⁻¹' D, ∀ y : s ⁻¹' D, (x.1, y.1) ∈ R ↔ (kD x).1 = y.1) :
    ∀ x : r ⁻¹' (C ∪ D), ∀ y : s ⁻¹' (C ∪ D),
      (x.1, y.1) ∈ R ↔ (gluePreimageHomeomorph hr hs hCD kC kD x).1 = y.1 := by
  intro x y
  by_cases hxC : r x.1 ∈ C
  · let xc : r ⁻¹' C := ⟨x.1, hxC⟩
    have hvalue : (gluePreimageHomeomorph hr hs hCD kC kD x).1 = (kC xc).1 :=
      gluePreimageHomeomorph_apply_left hr hs hCD kC kD xc
    constructor
    · intro hxy
      have hyC : s y.1 ∈ C := (hbase (x.1, y.1) hxy) ▸ hxC
      exact hvalue.trans ((hC xc ⟨y.1, hyC⟩).mp hxy)
    · intro hxy
      have hky : (kC xc).1 = y.1 := hvalue.symm.trans hxy
      have hyC : s y.1 ∈ C := hky ▸ (kC xc).2
      exact (hC xc ⟨y.1, hyC⟩).mpr hky
  · have hxD : r x.1 ∈ D := x.2.resolve_left hxC
    let xd : r ⁻¹' D := ⟨x.1, hxD⟩
    have hvalue : (gluePreimageHomeomorph hr hs hCD kC kD x).1 = (kD xd).1 :=
      gluePreimageHomeomorph_apply_right hr hs hCD kC kD xd
    constructor
    · intro hxy
      have hyD : s y.1 ∈ D := (hbase (x.1, y.1) hxy) ▸ hxD
      exact hvalue.trans ((hD xd ⟨y.1, hyD⟩).mp hxy)
    · intro hxy
      have hky : (kD xd).1 = y.1 := hvalue.symm.trans hxy
      have hyD : s y.1 ∈ D := hky ▸ (kD xd).2
      exact (hD xd ⟨y.1, hyD⟩).mpr hky

/-- The glued actual common-part homeomorphism has exactly the graph of the
actual replacement relation on the whole new common base set. No whole-region
graph identity or whole-region homeomorphism is assumed. -/
theorem localReplacementCommonHomeomorph_graph
    (r : X → Z) (s : Y → Z) (B B' U A C : Set Z) (i : Z ≃ₜ Z)
    (j : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B})
    (hr : Continuous r) (hnew : Continuous (localReplacementBase r s B B' i j))
    (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B')
    (hCB : Disjoint C B) (hAC : MutuallySeparated A C)
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    (R : Relation X Y) (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (kC : (r ⁻¹' C) ≃ₜ (s ⁻¹' C))
    (hkC : ∀ x : r ⁻¹' C, ∀ y : s ⁻¹' C, (x.1, y.1) ∈ R ↔ (kC x).1 = y.1) :
    ∀ x : r ⁻¹' (C ∪ (A ∩ U)),
    ∀ y : (localReplacementBase r s B B' i j) ⁻¹' (C ∪ (A ∩ U)),
      (x.1, y.1) ∈ localReplacementRelation r s B B' U i j R ↔
        (localReplacementCommonHomeomorph r s B B' U A C i j hr hnew
          (hUB.trans interior_subset) hiU hiB hCB hAC kC x).1 = y.1 := by
  exact gluePreimageHomeomorph_graph hr hnew
    (hAC.symm.mono Subset.rfl inter_subset_left)
    (localReplacementRelation r s B B' U i j R)
    (localReplacementRelation_base r s B B' U i j hiU hboundary hbase)
    (localReplacementProtectedHomeomorph r s B B' i j hiB C hCB kC)
    (localReplacementCoreHomeomorph r s B B' i j U (A ∩ U)
      inter_subset_right (hUB.trans interior_subset) hiU hiB)
    (localReplacementProtectedHomeomorph_graph r s B B' i j U C
      (hUB.trans interior_subset) hiB hCB kC hkC)
    (localReplacementCoreHomeomorph_graph r s B B' i j U (A ∩ U)
      inter_subset_right hUB hiU hiB hsingle R)

end Poincare4D.LocalReplacementCommonGraph
