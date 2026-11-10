import DesignOpenCharts
import WhiteheadSpanningDiskSlice
import DepthTubes

/-!
# Lead plan I1 + I3: the ideal standard design and its all-depth clean meridian trace (frozen target)

Lead plan `integration coord/lead/LEAD_PLAN-20261110.md` §3. The accepted one-step chart is

`stepChart sign k = gaugeH ≫ twistH ≫ tubeChart ≫ conjH ≫ rotH (childPhase sign k) ≫ affH (childA k) childC`.

The clasp-slice certificate (`actual_type_ii_clasp_slice_certificate`) shows that its meridian traces are not two
disks at every depth. The **ideal one-step chart** replaces the phase by the constant rotation `idealShift`:

`idealStep sign k = gaugeH ≫ twistH ≫ tubeChart ≫ conjH ≫ rotC idealShift ≫ affH (childA k) childC`.

Everything else is unchanged: the same Whitehead tube chart, the same gauge, twist and mirror, the same child centres
`childA k` and scale `childC`.

* `relIdeal T d e u` is the composite of the ideal one-step charts from the depth-`d` ancestor of `u` down to `u`,
  along the original ports of the tree. `relIdeal T d e u '' stageT` is the ideal tube of `u` in the coordinates of
  that ancestor.
* `branch b` are the two angle maps `α ↦ 5π/8 − α/4` (arc I) and `α ↦ 9π/8 + α/4` (arc III). They map
  `goodAngles = [π/8, 15π/8]` into itself. `anglesAt e α` is the set of angles reached from `α` in `e` steps.
* `relScale T d e u` is the product of the child scales `childC · wtr` along the path.

**`idealCleanTraceTarget`** has three parts.

1. **The trace.** For every tree, every vertex `u` at relative depth `e`, and every `α ∈ goodAngles`: the ideal tube
   of `u` meets the meridian disk at the angle `α + idealShift` in exactly the meridian disks of `u` at the angles
   `β + idealShift`, `β ∈ anglesAt e α`. Each of them is carried onto a round disk by an explicit similarity
   `ζ ↦ c + relScale • U ζ` with `U` a real-linear isometry of `ℂ`. Different angles give disjoint disks. The scale is
   positive and at most `(7/8192)^e`. The tube map is injective on the frame `stageT`, maps it into itself, and
   strictly inside it below depth zero.
2. **Different vertices.** Two different vertices at the same relative depth below the same ancestor have disjoint
   ideal tubes.
3. **Nesting.** Each meridian disk of a child at the angle `branch b β + idealShift` lies in the OPEN meridian disk of
   its parent at the angle `β + idealShift`.

The two hatch angles of the accepted chain are covered: `hatchAlpha true = 7π/8 + idealShift` and
`hatchAlpha false = 15π/8 + idealShift − 2π`.

Not claimed: any comparison of the ideal tubes with the standard or the actual tubes (lead plan I2); heights, disks,
decompositions, shrinking, Casson standardness, DET or Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH conjH affH childA childC childC_ne)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualDepthDesign (ancestor)

/-- The constant rotation of the ideal child clasp. -/
def idealShift : ℝ := 5 * π / 8 + 3 / 16

/-- Rotation of the angle by a real constant. -/
def rotC (σ : ℝ) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  (Homeomorph.addRight ((σ : ℝ) : Real.Angle)).prodCongr (Homeomorph.refl ℂ)

/-- **The ideal one-step chart** of child `k`. -/
def idealStep {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  (gaugeH (sign k)).toOpenPartialHomeomorph.trans (twistH.toOpenPartialHomeomorph.trans
    (tubeChart.trans ((conjH (sign k ^^ true)).toOpenPartialHomeomorph.trans
      ((rotC idealShift).toOpenPartialHomeomorph.trans
        (affH (childA k) (childC (n := n)) (childC_ne (n := n))).toOpenPartialHomeomorph))))

/-- The ideal path from the depth-`d` ancestor down to a vertex at depth `d + e`, along the original ports. -/
noncomputable def relIdeal (T : LevelTree) (d e : ℕ) : Vertex T (d + e) → Real.Angle × ℂ → Real.Angle × ℂ :=
  Nat.rec (motive := fun e => Vertex T (d + e) → Real.Angle × ℂ → Real.Angle × ℂ) (fun _ => id)
    (fun e ih w => ih (T.children (d + e) w).1 ∘
      idealStep (T.sign (d + e) (T.children (d + e) w).1) (T.children (d + e) w).2) e

/-- The scale of the ideal tube of a vertex relative to its depth-`d` ancestor. -/
noncomputable def relScale (T : LevelTree) (d e : ℕ) : Vertex T (d + e) → ℝ :=
  Nat.rec (motive := fun e => Vertex T (d + e) → ℝ) (fun _ => 1)
    (fun e ih w => ih (T.children (d + e) w).1 *
      (childC (n := T.kinkCount (d + e) (T.children (d + e) w).1) * wtr)) e

/-- The two angle maps: arc I for `false`, arc III for `true`. -/
def branch (b : Bool) (α : ℝ) : ℝ := if b then 9 * π / 8 + α / 4 else 5 * π / 8 - α / 4

/-- The angles reached from `α` in `e` steps: `anglesAt 0 α = {α}` and
`anglesAt (e + 1) α = ⋃ b, branch b '' anglesAt e α`. (An explicit `Nat.rec`, so that no compiler-only unsafe
auxiliary declaration is generated.) -/
def anglesAt (e : ℕ) (α : ℝ) : Set ℝ :=
  Nat.rec (motive := fun _ => Set ℝ) {α} (fun _ S => ⋃ b : Bool, branch b '' S) e

/-- The invariant interval of angles. -/
def goodAngles : Set ℝ := Icc (π / 8) (15 * π / 8)

/-- The meridian disk of the frame at the angle `β + idealShift`, of normal radius `2`. -/
def meridian (β : ℝ) : Set (Real.Angle × ℂ) := {((β + idealShift : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2

/-- The open meridian disk at the angle `β + idealShift`. -/
def openMeridian (β : ℝ) : Set (Real.Angle × ℂ) := {((β + idealShift : ℝ) : Real.Angle)} ×ˢ ball (0 : ℂ) 2

/-- **The ideal design has a clean meridian trace at every depth.** -/
def idealCleanTraceTarget : Prop :=
  -- (1) the trace
  (∀ (T : LevelTree) (d e : ℕ) (u : Vertex T (d + e)) (α : ℝ), α ∈ goodAngles →
    (anglesAt e α).Finite ∧ anglesAt e α ⊆ goodAngles ∧
    relIdeal T d e u '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} =
      ⋃ β ∈ anglesAt e α, relIdeal T d e u '' meridian β ∧
    (∀ β ∈ anglesAt e α, ∃ (c : ℂ) (U : ℂ ≃ₗᵢ[ℝ] ℂ), ∀ ζ : ℂ,
      relIdeal T d e u (((β + idealShift : ℝ) : Real.Angle), ζ) =
        (((α + idealShift : ℝ) : Real.Angle), c + relScale T d e u • U ζ)) ∧
    (∀ β ∈ anglesAt e α, ∀ β' ∈ anglesAt e α, β ≠ β' →
      Disjoint (relIdeal T d e u '' meridian β) (relIdeal T d e u '' meridian β')) ∧
    0 < relScale T d e u ∧ relScale T d e u ≤ (7 / 8192) ^ e ∧
    InjOn (relIdeal T d e u) stageT ∧ MapsTo (relIdeal T d e u) stageT stageT ∧
    (0 < e → ∀ x ∈ stageT, ‖(relIdeal T d e u x).2‖ < 2)) ∧
  -- (2) different vertices below the same ancestor
  (∀ (T : LevelTree) (d e : ℕ) (u u' : Vertex T (d + e)), u ≠ u' → ancestor T d e u = ancestor T d e u' →
    Disjoint (relIdeal T d e u '' stageT) (relIdeal T d e u' '' stageT)) ∧
  -- (3) nesting in the open parent disk
  (∀ (T : LevelTree) (d e : ℕ) (u : Vertex T (d + (e + 1))) (α : ℝ), α ∈ goodAngles →
    ∀ β ∈ anglesAt e α, ∀ b : Bool,
      relIdeal T d (e + 1) u '' meridian (branch b β) ⊆
        relIdeal T d e (T.children (d + e) u).1 '' openMeridian β)

end Poincare4D.IdealDesign
