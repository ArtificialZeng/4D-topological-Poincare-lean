import H7SStatementsR2

/-! Keep the physical H2 parity, with even lower at the bottom. Only the
raw-to-itinerary convention changes. Pasting and the trajectory interfaces
read the resulting oriented system. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Poincare4D.H7S.R3

open Section10Skeleton Section10H6

variable {P : Type} [TopologicalSpace P] {U : Opens P}

def ExchangedSeamIncidence (Z : ℕ → RelTriad U) : Prop :=
  ∀ i j (x : W U), i ≠ j →
    x ∈ (Z i).carrier → x ∈ (Z j).carrier →
    x ∉ (Z i).side ∩ (Z j).side →
    i % 2 ≠ j % 2 ∧ x ∈ (Z i).upper ∧ x ∈ (Z j).upper

def flipEven : Bool := false

abbrev flowSystem (S : ChunkSystem U) : ChunkSystem U := orientSystem flipEven S

def AllSeamsAdapterTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}
    (S : ChunkSystem U), ExchangedSeamIncidence S.Z →
    ∀ D : SeamPastingInput (flowSystem S), Nonempty (AllSeamReads (flowSystem S) D)

end Poincare4D.H7S.R3
