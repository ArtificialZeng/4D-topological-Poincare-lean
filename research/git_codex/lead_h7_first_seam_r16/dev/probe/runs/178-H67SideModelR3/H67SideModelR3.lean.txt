import H67ExchangeModelR3

/-! Nonempty side chart test and the sharp obstruction to retaining a lost side. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace Poincare4D.H67.R3.Model

open Section10Skeleton Section10H6
open H7S.Model (Base modelU)
open H7S.R3.Model (rawTriad rawProd rawCert)

theorem equal_marked_triads_of_empty_sides {P : Type} [TopologicalSpace P] {U : Opens P}
    (A B : RelTriad U) (hc : A.carrier = B.carrier) (hl : A.lower = B.lower)
    (hu : A.upper = B.upper) (hs : A.side = ∅) (hs' : B.side = ∅) : A = B := by
  cases A with
  | mk c l u s e b cc lc uc sc li ui si be ee chart sl su =>
    cases B with
    | mk c' l' u' s' e' b' cc' lc' uc' sc' li' ui' si' be' ee' chart' sl' su' =>
      dsimp at hc hl hu hs hs'
      subst c'
      subst l'
      subst u'
      subst s
      subst s'
      subst e
      subst e'
      subst b
      subst b'
      have hchart : chart = chart' := Homeomorph.ext (fun x => x.property.elim)
      subst chart'
      rfl

theorem constructed0_eq_model : constructed0 = rawTriad 0 :=
  equal_marked_triads_of_empty_sides constructed0 (rawTriad 0)
    carrier_eq_model.symm rfl rfl rfl (H7S.R3.Model.raw_side_empty 0)

theorem constructed0_certified :
    ExchangeTopLeaf constructed0 ∧ Nonempty (TriadProduct constructed0) := by
  rw [constructed0_eq_model]
  exact ⟨⟨rawCert 0⟩, ⟨rawProd 0⟩⟩

/-- A real chart on a nonempty retained side, using the lower product
mark of the band. This tests the side transport of the set constructor. -/
def chartedSide (Z : RelTriad modelU) (D : TriadProduct Z) : RelTriad modelU where
  carrier := Z.carrier
  lower := Z.lower
  upper := Z.upper
  side := Z.carrier
  edge := Z.lower
  boundary := Z.lower ∪ Z.carrier ∪ Z.upper
  compact := Z.compact
  lower_compact := Z.lower_compact
  upper_compact := Z.upper_compact
  side_compact := Z.compact
  lower_in := Z.lower_in
  upper_in := Z.upper_in
  side_in := subset_rfl
  boundary_eq := rfl
  edge_eq := (inter_eq_right.mpr Z.lower_in).symm
  side_chart := D.e
  side_lower x := by
    constructor
    · intro hx
      exact congrArg Prod.snd (D.lower ⟨x.val,hx⟩)
    · intro hx
      let y := (D.e x).1
      have hxy : x = ⟨y.val,Z.lower_in y.property⟩ := by
        apply D.e.injective
        rw [D.lower y]
        exact Prod.ext rfl hx
      exact (congrArg Subtype.val hxy).symm ▸ y.property
  side_upper := D.upper

abbrev sidePre : RelTriad modelU := chartedSide (rawTriad 0) (rawProd 0)

theorem sidePre_nonempty : sidePre.side.Nonempty := by
  change (rawTriad 0).carrier.Nonempty
  rw [← populated_transfer_constructor.2.2.1]
  exact populated_transfer_constructor.2.1

def copyFaces : ExchangeFaceData sidePre (exchangedCarrier sidePre.carrier ∅ ∅) where
  lower := sidePre.lower
  upper := sidePre.upper
  lower_compact := sidePre.lower_compact
  upper_compact := sidePre.upper_compact
  lower_in := fun _ hx => Or.inl (subset_closure ⟨sidePre.lower_in hx, fun h => h.elim⟩)
  upper_in := fun _ hx => Or.inl (subset_closure ⟨sidePre.upper_in hx, fun h => h.elim⟩)
  lower_on_side := fun _ _ => Iff.rfl
  upper_on_side := fun _ _ => Iff.rfl

def copiedSide : RelTriad modelU :=
  exchangeTriad sidePre ∅ ∅ isCompact_empty
    (sideRetention_of_removed_off_side sidePre ∅ ∅ (disjoint_empty _)) copyFaces

theorem retained_side_chart_nonvacuous :
    ∃ x : copiedSide.side,
      H2R5PortH6.sideCoordinate copiedSide x = H2R5PortH6.sideCoordinate sidePre x := by
  obtain ⟨x,hx⟩ := sidePre_nonempty
  exact ⟨⟨x,hx⟩, rfl⟩

theorem removing_sidePre_refutes_literal_side :
    ¬ ∃ Z : RelTriad modelU,
      Z.carrier = exchangedCarrier sidePre.carrier sidePre.carrier ∅ ∧ Z.side = sidePre.side := by
  rintro ⟨Z, hc, hs⟩
  obtain ⟨x,hx⟩ := sidePre_nonempty
  have hmem := sideRetention_necessary sidePre Z sidePre.carrier ∅ hc hs hx
  simp [exchangedCarrier] at hmem

end Poincare4D.H67.R3.Model
