import IdealDisksTarget

/-!
# Ideal design: the separation of the hatch pieces of a disk (frozen target)

Freedman 1982, p. 408, sub-induction hypothesis (II): the intersections of the disk with the stage are horizontal,
"with each component assuming a distinct radial coordinate value"; p. 428, Diagram 8.2: "The points `w`, `x`, `y`
are not intersections since `d` and `S_n` have distinct 4-coordinates there."

The independent review of the §6 chain (`ideal_disk_heights/REVIEW-P5-20261110.md`, finding 1) found that
`IsDiskHeight` exports gap avoidance, clearance and injectivity on the limit set, but not the separation of the
realized pieces, which exists inside the proof of `idealDiskHeights_holds` (values `8 ε_j` apart, heights within
`2 ε_j` of the values). Lemma 8.1 needs it.

* `IsDiskSep e s R θ`: for every word `w` there is `δ > 0` such that two hatch points in the tube of one
  `r ∈ R w`, with heights on the word `w` and less than `δ` apart, lie on the same hatch and in the same trace disk
  (`hatchDisk s h r β` for one reached angle `β`).

**`idealDiskSepTarget`.**
1. One disk: for every relative design and tolerances there are `W`, `θ` with `IsDiskHeight` and `IsDiskSep`.
2. All disks: for every path design and positive tolerance `ρ` there is a disk family (`IsDiskFamily`) all of whose
   disks satisfy `IsDiskSep`.

The statements about a disk family proved earlier (`idealDiskDisjoint_holds`, `idealDiskHoles_holds`,
`idealDiskLimit_holds`, `idealWhDisks_holds`) hold for every `IsDiskFamily`, hence for this one.

Not claimed: Lemma 8.1, flatness in the decomposition space, Steps 2–3, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (spanMap hatchHomeo)

/-- The separation of the hatch pieces of one disk. -/
def IsDiskSep (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)) (θ : ℝ × ℝ → ℝ) : Prop :=
  ∀ w : List Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ R w, ∀ (h h' : Bool) (z z' : ℂ), ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 →
    spanMap (hatchHomeo h z) ∈ coreTube s r → spanMap (hatchHomeo h' z') ∈ coreTube s r →
    OnWord e w (θ (hatchHomeo h z)) → OnWord e w (θ (hatchHomeo h' z')) →
    |θ (hatchHomeo h z) - θ (hatchHomeo h' z')| < δ →
    h = h' ∧ ∃ β ∈ anglesFrom r.length (hatchGood h), z ∈ hatchDisk s h r β ∧ z' ∈ hatchDisk s h r β

/-- **The separation of the hatch pieces.** -/
def idealDiskSepTarget : Prop :=
  (∀ (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)), IsRelDesign R →
    ∀ (ε κ : ℝ), 0 < ε → 0 < κ →
      ∃ (W : ℝ) (θ : ℝ × ℝ → ℝ), IsDiskHeight e s R ε κ W θ ∧ IsDiskSep e s R θ) ∧
  (∀ (P : List Bool → Set (List Step)), IsPathDesign P → ∀ ρ : List Bool → ℝ, (∀ e, 0 < ρ e) →
    ∃ (ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
      IsDiskFamily P ρ ε κ W θ ∧
      ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p))

end Poincare4D.IdealDesign
