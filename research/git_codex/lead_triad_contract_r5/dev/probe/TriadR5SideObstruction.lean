import TriadContractR4Target

/-! A diagnostic obstruction, not the R5 contract. Only the cut, transport,
side propagation and product endpoint requirements are used. No manifold
hypothesis is needed, so changing the corner model cannot remove it. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.Obstruction

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

/-- The subset of the requested R5 fields responsible for the obstruction.
The side equations are the old RelativeLayer.side_eq for both stages.
The transport equations have precisely the R4 Regular.initial_* form,
with initial_fixed extended from the lower face to the side. -/
structure SideCutTransport (A B X : Type) [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] where
  lower : Set X
  upper : Set X
  side : Set X
  initialSide : Set A
  middleSide : Set B
  twoInclusion : C(A,B)
  threeInclusion : C(B,X)
  two_side : middleSide = twoInclusion '' initialSide
  three_side : side = threeInclusion '' middleSide
  height : C(X,ℝ)
  cut : ℝ
  cut_lt_one : cut < 1
  upper_height : ∀ x ∈ upper, height x = 1
  initial : A ≃ₜ {x : X | height x ≤ cut}
  transport : C(unitInterval × A,X)
  transport_start : ∀ a, transport (0,a) = (initial a).val
  transport_end : ∀ a, transport (1,a) = threeInclusion (twoInclusion a)
  side_fixed : ∀ t a, a ∈ initialSide → transport (t,a) = (initial a).val
  side_product : side ≃ₜ (side ∩ lower : Set X) × unitInterval
  side_upper : ∀ x : side, x.val ∈ upper ↔ (side_product x).2 = 1

/-- Pointwise fixation places the entire propagated side below the initial cut. -/
theorem SideCutTransport.side_below_cut (D : SideCutTransport A B X) :
    ∀ x ∈ D.side, D.height x ≤ D.cut := by
  intro x hx
  rw [D.three_side] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  rw [D.two_side] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have he : D.threeInclusion (D.twoInclusion a) = (D.initial a).val :=
    (D.transport_end a).symm.trans (D.side_fixed 1 a ha)
  rw [he]
  exact (D.initial a).property

/-- A nonempty product side always has an upper endpoint. -/
theorem SideCutTransport.upper_endpoint (D : SideCutTransport A B X)
    (hne : D.side.Nonempty) : (D.side ∩ D.upper).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  let q : D.side := D.side_product.symm ((D.side_product ⟨x,hx⟩).1,1)
  refine ⟨q.val,q.property,(D.side_upper q).mpr ?_⟩
  change (D.side_product (D.side_product.symm _)).2 = 1
  rw [D.side_product.apply_symm_apply]

/-- Literal side fixation is incompatible with any nonempty propagated side. -/
theorem SideCutTransport.side_empty (D : SideCutTransport A B X) : D.side = ∅ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y,hyS,hyU⟩ := D.upper_endpoint ⟨x,hx⟩
    have hle := D.side_below_cut y hyS
    rw [D.upper_height y hyU] at hle
    exact (not_le_of_gt D.cut_lt_one) hle
  · intro hx
    exact False.elim hx

/-- In particular the diagnostic field set has no term with nonempty side. -/
theorem SideCutTransport.not_nonempty (D : SideCutTransport A B X) :
    ¬ D.side.Nonempty := by
  rw [D.side_empty]
  exact Set.not_nonempty_empty

/-- Direct no-handle product version: time compression cannot fix a nonempty
vertical side pointwise, even before collars or smoothness are considered. -/
theorem product_compression_not_side_fixed {P : Type} (S : Set P)
    (hne : S.Nonempty) (c : ℝ) (hc : c < 1)
    (initial : P × unitInterval → {x : P × unitInterval | (x.2 : ℝ) ≤ c}) :
    ¬ (∀ x : P × unitInterval, x.1 ∈ S → (initial x).val = x) := by
  intro hfix
  obtain ⟨p,hp⟩ := hne
  have hle := (initial (p,1)).property
  rw [hfix (p,1) hp] at hle
  exact (not_le_of_gt hc) hle

end Poincare4D.TriadContractR5.Obstruction
