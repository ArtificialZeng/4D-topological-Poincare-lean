import WhiteheadTaggedRelevel

/-! DRAFT CONTRACT ONLY. These are definitions of requested propositions,
not proofs of those propositions. No new theorem or axiom is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.BingShrinking.Whitehead.UpperDiagonalDraft
open Set Metric Real
open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

def spatialParent (n : ℕ) : (Real.Angle × ℂ) → (Real.Angle × ℂ) := rotChart^[n]
def parentLift (n : ℕ) (x : Ambient) : Ambient :=
  ((spatialParent n (x.1, x.2.2)).1, x.2.1,
   (spatialParent n (x.1, x.2.2)).2)

/-- A word of length m is an (m+1)-st middle third. The upper-diagonal
box uses the PARENT spatial stage m, not the diagonal stage m+1. -/
def upperBox (e : List Bool) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ rotStage e.length ∧ x.2.1 ∈ closedGap e}
def futureUpperBoxes (v : List Bool) : Set Ambient :=
  {x | ∃ e : List Bool, v.length < e.length ∧ x ∈ upperBox e}
def radialThickening (e : List Bool) (r : ℝ) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ rotStage e.length ∧
    ∃ a ∈ closedGap e, |x.2.1 - a| < r}
def placedDisk (v : List Bool) (θ : ℝ × ℝ → ℝ) : Set Ambient :=
  parentLift v.length '' (heightLift θ '' truncDisk 2)

/-- Verbatim complete result body of exists_tagged_subinduction at 5c819b3b.
This is a proposition naming existing output, NOT an additional assumption
on an existence theorem. -/
def TaggedOutput (I : Type*) (v : List Bool) (ε κ W : ℝ)
    (θ : I → ℝ × ℝ → ℝ) : Prop :=
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      (∀ t : I,
        Continuous (θ t) ∧
        (∀ p, |θ t p - (gapCentre v + boxHeight W p)| ≤ κ) ∧
        (∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) →
          θ t p = gapCentre v + boxHeight W p) ∧
        (∀ p ∈ truncEdge 2, θ t p = gapCentre v) ∧
        (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ t (r, 0) ≠ θ t (r + 2 * π, 0)) ∧
        InjOn (heightLift (θ t)) spanDomain ∧
        IsFlatTwoCell (heightLift (θ t) '' truncDisk 2) ∧
        (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
          ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ t (hatchHomeo h z) ∉ closedGap e) ∧
        Disjoint (heightLift (θ t) '' truncDisk 2) (spanOpenBox 2 (gapCentre v) (gapHalfWidth v)) ∧
        InjOn (θ t) {p | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧ ∀ j : ℕ, spanMap p ∈ rotStage (j + 1)}) ∧
      InjOn (fun x : I × (ℝ × ℝ) => θ x.1 x.2)
        {x : I × (ℝ × ℝ) | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ x.2 = hatchHomeo h z ∧
          ∀ j : ℕ, spanMap x.2 ∈ rotStage (j + 1)}

/-- Checkpoint 1: actual iterated parent geometry and the whole original
truncated disk, including its boundary (not only points already in hatches). -/
def Checkpoint1 : Prop :=
  (∀ n : ℕ, InjOn (spatialParent n) stageT) ∧
  (∀ n m : ℕ, rotStage (n + m) = spatialParent n '' rotStage m) ∧
  (∀ (n m : ℕ) (x : Real.Angle × ℂ), x ∈ stageT →
    (spatialParent n x ∈ rotStage (n + m) ↔ x ∈ rotStage m)) ∧
  (∀ (q : ℕ) (p : ℝ × ℝ), p ∈ truncDisk 2 →
    spanMap p ∈ rotStage (q + 1) →
    p ∈ truncEdge 2 ∨ ∃ (h : Bool) (z : ℂ),
      ‖z‖ ≤ 2 ∧ p = hatchHomeo h z) ∧
  (∀ e : List Bool, IsCompact (upperBox e))

/-- The genuine new consumer, whose local assumptions are outputs of the
existing sub-induction. Future global box avoidance is NOT an input. -/
def FutureBoxConsumer : Prop :=
  ∀ (v : List Bool) (θ : ℝ × ℝ → ℝ),
    (∀ p ∈ truncEdge 2, θ p = gapCentre v) →
    (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ,
      spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∀ e : List Bool, e.length ≤ v.length + j + 1 →
      θ (hatchHomeo h z) ∉ closedGap e) →
    Disjoint (placedDisk v θ) (futureUpperBoxes v)

/-- Checkpoint 2: preserve every old conclusion and produce actual future
upper-box avoidance plus a common positive radial clearance for a fixed
next level. No actual inter-tag disk disjointness is asserted. -/
def Checkpoint2 : Prop :=
  ∀ (I : Type) [Finite I] (v : List Bool) (ε κ : ℝ),
    0 < ε → 0 < κ →
    ∃ (W : ℝ) (θ : I → ℝ × ℝ → ℝ),
      TaggedOutput I v ε κ W θ ∧
      (∀ t : I, IsCompact (placedDisk v (θ t)) ∧
        Disjoint (placedDisk v (θ t)) (futureUpperBoxes v)) ∧
      (∀ m : ℕ, v.length < m → ∃ r : ℝ, 0 < r ∧
        ∀ (t : I) (e : List Bool), e.length = m →
          Disjoint (placedDisk v (θ t)) (radialThickening e r))

#check exists_tagged_subinduction
#check truncDisk_inter_preimage
#check rotStage_one
#check rotStage_subset_stageT
#check injOn_rotChart
#check norm_spanMap_snd_le
#check hatchHomeo
#check Checkpoint1
#check FutureBoxConsumer
#check Checkpoint2
end Poincare4D.BingShrinking.Whitehead.UpperDiagonalDraft
