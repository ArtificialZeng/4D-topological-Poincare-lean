import IdealPathTraceTarget
import WhiteheadRotatedRelevel

/-!
# Ideal design P3: the hatch pieces of a tube in the capsule plane (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §4. The disk of a tube lives in the accepted model
capsule of its last step: `spanMap`, the two hatches `hatchHomeo h '' closedBall 0 2`, and the hatch points
`spanMap (hatchHomeo h z) = tubeChart ((c_h : Angle), z)` with `c_low = cA`, `c_high = cB`.

For a tube whose last step has the sign bit `s`:
* `hatchPoint s h z` is that hatch point in the tube's own ideal parameters (the gauge and the twist undone). Its
  angle is `hatchGood h + idealShift`, with `hatchGood false = 15π/8` and `hatchGood true = 7π/8`.
* `coreTube s r` is the tube of the relative path `r` (a descendant) seen in the core frame of the capsule.
* `hatchDisk s h r β` is the set of hatch coordinates `z` whose hatch point lies on the meridian disk of `r` at the
  angle `β`.

**`idealHatchPiecesTarget`.** For every sign bit and hatch:
0. `hatchGood h` is a good angle; the accepted hatch-point formula; the angle and the norm of `hatchPoint`.
1. The exact trace: a hatch point lies in `coreTube s r` iff its coordinate lies in a hatch disk of `r`.
2. Every hatch disk at a reached angle is a round closed disk of radius `2 · pathScale r`, and the same centre gives
   the open disk of the open meridian.
3. Hatch disks of one path at different reached angles are disjoint; hatch disks of sibling paths are disjoint.
4. A hatch disk of a longer path lies in the open disk of each of its heads.
5. The hatch disk of the empty path is the whole hatch coordinate disk.

Not claimed: heights, the four-dimensional design, shrinking, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT cA cB spanMap hatchHomeo)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)

/-- The tube parameter of a hatch: `cA` for the low hatch (`false`), `cB` for the high hatch (`true`). -/
def hatchPar (h : Bool) : ℝ := if h then cB else cA

/-- The good angle of a hatch. -/
def hatchGood (h : Bool) : ℝ := if h then 7 * π / 8 else 15 * π / 8

/-- The hatch point `tubeChart (hatchPar h, z)` in the ideal parameters of a tube with sign bit `s`. -/
def hatchPoint (s h : Bool) (z : ℂ) : Real.Angle × ℂ :=
  (gaugeH s).symm (twistH.symm (((hatchPar h : ℝ) : Real.Angle), z))

/-- The tube of a relative path in the core frame of the capsule of a tube with sign bit `s`. -/
def coreTube (s : Bool) (r : List Step) : Set (Real.Angle × ℂ) :=
  tubeChart '' (twistH '' (gaugeH s '' (pathMap r '' stageT)))

/-- The trace disk of the relative path `r` at the angle `β` on the hatch `h`, in the hatch coordinate. -/
def hatchDisk (s h : Bool) (r : List Step) (β : ℝ) : Set ℂ := {z | hatchPoint s h z ∈ pathMap r '' meridian β}

/-- The open version. -/
def hatchOpenDisk (s h : Bool) (r : List Step) (β : ℝ) : Set ℂ :=
  {z | hatchPoint s h z ∈ pathMap r '' openMeridian β}

/-- **The hatch pieces of a tube.** -/
def idealHatchPiecesTarget : Prop :=
  ∀ s h : Bool,
    hatchGood h ∈ goodAngles ∧
    (∀ z : ℂ, ‖z‖ ≤ 2 → spanMap (hatchHomeo h z) = tubeChart (((hatchPar h : ℝ) : Real.Angle), z)) ∧
    (∀ z : ℂ, (hatchPoint s h z).1 = ((hatchGood h + idealShift : ℝ) : Real.Angle) ∧
      ‖(hatchPoint s h z).2‖ = ‖z‖) ∧
    (∀ (r : List Step) (z : ℂ), ‖z‖ ≤ 2 →
      (spanMap (hatchHomeo h z) ∈ coreTube s r ↔
        ∃ β ∈ anglesFrom r.length (hatchGood h), z ∈ hatchDisk s h r β)) ∧
    (∀ (r : List Step), ∀ β ∈ anglesFrom r.length (hatchGood h), ∃ c : ℂ,
      hatchDisk s h r β = closedBall c (2 * pathScale r) ∧
      hatchOpenDisk s h r β = ball c (2 * pathScale r)) ∧
    (∀ (r : List Step), ∀ β ∈ anglesFrom r.length (hatchGood h), ∀ β' ∈ anglesFrom r.length (hatchGood h),
      β ≠ β' → Disjoint (hatchDisk s h r β) (hatchDisk s h r β')) ∧
    (∀ (q : List Step) (st st' : Step) (r r' : List Step) (γ γ' : ℝ), st.n = st'.n →
      (st.k : ℕ) ≠ (st'.k : ℕ) → Disjoint (hatchDisk s h (q ++ st :: r) γ) (hatchDisk s h (q ++ st' :: r') γ')) ∧
    (∀ (q r : List Step), r ≠ [] → ∀ β ∈ anglesFrom q.length (hatchGood h), ∀ γ ∈ anglesFrom r.length β,
      hatchDisk s h (q ++ r) γ ⊆ hatchOpenDisk s h q β) ∧
    hatchDisk s h [] (hatchGood h) = closedBall (0 : ℂ) 2

end Poincare4D.IdealDesign
