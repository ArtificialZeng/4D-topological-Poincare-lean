import H7SAllSeamsR3
import H7SModelChain

/-! The accepted three carriers with the H2 physical raw parity. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H7S.R3.Model

open Section10Skeleton Section10H6
open Poincare4D.H7S.Model (Base modelU Ambient half zero_half half_one
  left right lowLeft lowRight high emptyTriad emptyCert emptyProd bandCert bandProd)

def rawTriad : ℕ → RelTriad modelU
  | 0 => lowLeft
  | 1 => flipTriad high
  | 2 => lowRight
  | _ + 3 => emptyTriad

def rawCert : ∀ i, TopCertificate (rawTriad i)
  | 0 => bandCert continuous_inl Sum.inl_injective zero_half
  | 1 => flipCertificate (bandCert (Q := Base) continuous_id Function.injective_id half_one)
  | 2 => bandCert continuous_inr Sum.inr_injective zero_half
  | _ + 3 => emptyCert

def rawProd : ∀ i, TriadProduct (rawTriad i)
  | 0 => bandProd continuous_inl Sum.inl_injective zero_half
  | 1 => flipProduct (bandProd (Q := Base) continuous_id Function.injective_id half_one)
  | 2 => bandProd continuous_inr Sum.inr_injective zero_half
  | _ + 3 => emptyProd

theorem same_carrier (i : ℕ) : (rawTriad i).carrier = (H7S.Model.rawTriad i).carrier := by
  rcases i with _ | (_ | (_ | i)) <;> rfl

theorem same_side (i : ℕ) : (rawTriad i).side = (H7S.Model.rawTriad i).side := by
  rcases i with _ | (_ | (_ | i)) <;> rfl

theorem upper_was_lower (i : ℕ) : (rawTriad i).upper = (H7S.Model.rawTriad i).lower := by
  rcases i with _ | (_ | (_ | i)) <;> rfl

theorem raw_small {i : ℕ} {x : Ambient} (hx : x ∈ (rawTriad i).carrier) : i < 3 :=
  H7S.Model.raw_small (same_carrier i ▸ hx)

theorem raw_empty_of_large {i : ℕ} (hi : 3 ≤ i) : rawTriad i = emptyTriad := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  rw [hk, Nat.add_comm]
  rfl

theorem raw_side_empty (i : ℕ) : (rawTriad i).side = ∅ :=
  (same_side i).trans (H7S.Model.raw_side_empty i)

theorem lower0 (x : Ambient) :
    x ∈ (rawTriad 0).lower ↔ x.val.1 ∈ range left ∧ x.val.2 = 0 :=
  H7S.Model.upper0 x

theorem lower2 (x : Ambient) :
    x ∈ (rawTriad 2).lower ↔ x.val.1 ∈ range right ∧ x.val.2 = 0 :=
  H7S.Model.upper2 x

theorem upper0 (x : Ambient) :
    x ∈ (rawTriad 0).upper ↔ x.val.1 ∈ range left ∧ x.val.2 = half :=
  H7S.Model.lower0 x

theorem upper1 (x : Ambient) :
    x ∈ (rawTriad 1).upper ↔ x.val.2 = half :=
  H7S.Model.lower1 x

theorem upper2 (x : Ambient) :
    x ∈ (rawTriad 2).upper ↔ x.val.1 ∈ range right ∧ x.val.2 = half :=
  H7S.Model.lower2 x

def rawSystem : ChunkSystem modelU where
  Z := rawTriad
  certificate := rawCert
  product := rawProd
  cover := by
    intro x
    obtain ⟨i,hi⟩ := H7S.Model.rawSystem.cover x
    change x ∈ (H7S.Model.rawTriad i).carrier at hi
    exact ⟨i,(same_carrier i).symm ▸ hi⟩
  locallyFinite :=
    H7S.Model.rawSystem.locallyFinite.subset fun i => (same_carrier i).subset

theorem modelIncidence : ExchangedSeamIncidence rawSystem.Z := by
  change ExchangedSeamIncidence rawTriad
  have h := H7S.Model.modelIncidence
  change H7S.ExchangedSeamIncidence H7S.Model.rawTriad at h
  unfold ExchangedSeamIncidence H7S.ExchangedSeamIncidence at *
  simpa only [same_carrier, same_side, upper_was_lower] using h

theorem both_model_seams :
    ((rawTriad 0).upper ∩ (rawTriad 1).upper).Nonempty ∧
      ((rawTriad 2).upper ∩ (rawTriad 1).upper).Nonempty :=
  H7S.Model.both_model_seams

end Poincare4D.H7S.R3.Model
