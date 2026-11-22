import H67ExchangeR3
import H7SModelLeavesR3
import H7SModelExchange

/-! Nontrivial carrier transfer for the generic constructor. The original
realization and the live R3 master are deliberately outside this model. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace Poincare4D.H67.R3.Model

open Section10Skeleton Section10H6
open H7S.Model (Base modelU Ambient left zero_quarter before0 transfer1 exchange0
  transfer1_has_interior mem_before0 spherePoint)
open Section10H6.Sanity (pt)

abbrev pre0 : RelTriad modelU := H7S.Model.band (g := left) continuous_inl Sum.inl_injective zero_quarter

private theorem oldSideEmpty : pre0.side = ∅ := rfl

theorem carrier_eq_model : (H7S.R3.Model.rawTriad 0).carrier =
    exchangedCarrier pre0.carrier ∅ transfer1 :=
  (H7S.R3.Model.same_carrier 0).trans exchange0

theorem modelAdded_compact : IsCompact transfer1 := by
  have hleft : IsClosed (range (left : Sphere4 → Base)) := isClosed_range_inl
  have ha : Continuous (fun x : Ambient => x.val.1) := continuous_fst.comp continuous_subtype_val
  have ht : Continuous (fun x : Ambient => x.val.2) := continuous_snd.comp continuous_subtype_val
  exact ((hleft.preimage ha).inter
    ((isClosed_Ici.preimage ht).inter (isClosed_Iic.preimage ht))).isCompact

def faces0 : ExchangeFaceData pre0 (exchangedCarrier pre0.carrier ∅ transfer1) where
  lower := (H7S.R3.Model.rawTriad 0).lower
  upper := (H7S.R3.Model.rawTriad 0).upper
  lower_compact := (H7S.R3.Model.rawTriad 0).lower_compact
  upper_compact := (H7S.R3.Model.rawTriad 0).upper_compact
  lower_in := carrier_eq_model ▸ (H7S.R3.Model.rawTriad 0).lower_in
  upper_in := carrier_eq_model ▸ (H7S.R3.Model.rawTriad 0).upper_in
  lower_on_side := by rw [oldSideEmpty]; exact fun _ x => x.elim
  upper_on_side := by rw [oldSideEmpty]; exact fun _ x => x.elim

def constructed0 : RelTriad modelU :=
  exchangeTriad pre0 ∅ transfer1 modelAdded_compact
    (sideRetention_of_removed_off_side pre0 ∅ transfer1 (disjoint_empty _)) faces0

theorem populated_transfer_constructor :
    (interior transfer1).Nonempty ∧ constructed0.carrier.Nonempty ∧
      constructed0.carrier = (H7S.R3.Model.rawTriad 0).carrier ∧
      constructed0.lower = (H7S.R3.Model.rawTriad 0).lower ∧
      constructed0.upper = (H7S.R3.Model.rawTriad 0).upper := by
  obtain ⟨x,hx⟩ := transfer1_has_interior
  exact ⟨transfer1_has_interior, ⟨x, Or.inr (interior_subset hx)⟩,
    carrier_eq_model.symm, rfl, rfl⟩

theorem exchanged_geometry_nonvacuous :
    (interior transfer1).Nonempty ∧
    ∃ Z : RelTriad modelU, Z.carrier = constructed0.carrier ∧
      ExchangeTopLeaf Z ∧ Nonempty (TriadProduct Z) :=
  ⟨transfer1_has_interior, H7S.R3.Model.rawTriad 0, carrier_eq_model,
    ⟨H7S.R3.Model.rawCert 0⟩, ⟨H7S.R3.Model.rawProd 0⟩⟩

end Poincare4D.H67.R3.Model
