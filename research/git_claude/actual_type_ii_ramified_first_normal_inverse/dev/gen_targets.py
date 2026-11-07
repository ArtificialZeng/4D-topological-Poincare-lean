#!/usr/bin/env python3
"""Generate the frozen raw and the independent full literal for CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE
(root 65f300267).

Raw: the ENTIRE RHS of the accepted `originalRamifiedComponentDescendantTraceTarget`, copied verbatim from its frozen
source. Root's block is appended inside the SAME `∃ P`, after the final old depth-one clause.
Full literal: the ENTIRE accepted `originalRamifiedComponentDescendantTraceFullLiteralTarget` body, copied verbatim,
with the same block appended. In the literal, the ball abbreviation and every owned helper are expanded."""
import pathlib, re

HERE = pathlib.Path(__file__).resolve().parent.parent
GIT = HERE.parent
OLD = GIT / 'actual_type_ii_ramified_component_descendants' / 'source'
S = HERE / 'source'


def body(path, name):
    txt = (OLD / path).read_text()
    head = 'def %s : Prop :=\n' % name
    i = txt.index(head) + len(head)
    j = txt.index('\nend Poincare4D.ActualTypeIIComponentDescendant')
    return txt[i:j].rstrip('\n')


RAW_OLD = body('TypeIIComponentDescendantTarget.lean', 'originalRamifiedComponentDescendantTraceTarget')
LIT_OLD = body('TypeIIComponentDescendantFullLiteralTarget.lean',
               'originalRamifiedComponentDescendantTraceFullLiteralTarget')
assert RAW_OLD.endswith("p'' = p'))") and LIT_OLD.endswith("p'' = p'))")

BLOCK = """\
      -- (4) the actual phase bound, `1 < α`, and the Lipschitz angle on the whole first ball
      (∀ (b : Bool) (ξ : B), |phaseLift sign k (v b ξ)| ≤
        (phaseBudget k) / 30 ∧ 1 < α b ξ) ∧
      (∀ (b : Bool) (ξ ξ' : B),
        |α b ξ - α b ξ'| ≤ (1 / 32 : ℝ) * dist ξ ξ') ∧
      -- (5) the native normal read of the SAME `P` is a bi-Lipschitz homeomorphism of the whole ball
      ∃ N : Bool → (B ≃ₜ B),
        (∀ (b : Bool) (ξ : B),
          (N b ξ : ℂ) = c b ξ ∧ (N b ξ : ℂ) = ((P b ξ).2 : ℂ) ∧
          ‖(N b ξ : ℂ)‖ = ‖(ξ : ℂ)‖) ∧
        (∀ (b : Bool) (ξ ξ' : B),
          (31 / 32 : ℝ) * dist ξ ξ' ≤ dist (N b ξ) (N b ξ') ∧
          dist (N b ξ) (N b ξ') ≤ (33 / 32 : ℝ) * dist ξ ξ') ∧
        (∀ (b : Bool) (Z Z' : B), dist ((N b).symm Z) ((N b).symm Z') ≤
          (32 / 31 : ℝ) * dist Z Z') ∧
        -- (6) the exact inverse identity, the real angle lift and the original read
        (∀ (b : Bool) (Z : B),
          let ξ := (N b).symm Z
          let θ := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ξ
          let JZ := frameMap (if b then AIII (α b ξ) else AI (α b ξ)) b
            (((angleH ((σ b ξ : ℝ) : Real.Angle) ^ 2 : Circle) : ℂ) *
              conjIf (sign k) (Z : ℂ))
          (ξ : ℂ) = JZ ∧ ‖(ξ : ℂ)‖ = ‖(Z : ℂ)‖ ∧
          toPair (P b ξ) = ((θ : Real.Angle), (Z : ℂ)) ∧
          |θ - secondInputAngle h b| ≤ (phaseBudget k) / 120 ∧
          sourceRead T D w L (G b ξ) =
            toPair (stdPath T (D+1+1) v₀.val (P b ξ))) ∧
        (∀ (b : Bool) (Z Z' : B),
          let θ := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z)
          let θ' := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z')
          |θ - θ'| ≤ (1 / 124 : ℝ) * dist Z Z') ∧
        -- (7) the original second-port guard in the native normal coordinate
        (∀ u : Desc T D w 1,
          let a' := (T.children (D+1+1) (liftVertex u)).1
          let k' := (T.children (D+1+1) (liftVertex u)).2
          let sign' := T.sign (D+1+1) a'
          a' = v₀.val →
          ∀ (b : Bool) (Z : B),
            let ξ := (N b).symm Z
            let θ := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ξ
            let v' := (childC (n := T.kinkCount (D+1+1) a'))⁻¹ • ((Z : ℂ) - childA k')
            let y' : Real.Angle × ℂ :=
              (angleH.symm ((childPhase sign' k' v')⁻¹ * angleH (θ : Real.Angle)),
                conjIf (sign' k' ^^ true) v')
            G b ξ ∈ descPiece T D w L 1 (h,u) ↔
              y' ∈ tubeChart.target ∧ ‖(tubeChart.symm y').2‖ ≤ 2)"""

ALPHA_H = '(if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16)'
THETA0 = ('(if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)\n'
          '            else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64))')
SIGMA0 = ('(if b then (9 * Real.pi - 3 / 4 - %s) / 4\n'
          '            else (%s + 3 * Real.pi - 3 / 4) / 4)') % (ALPHA_H, ALPHA_H)
BALL = 'closedBall (0 : ℂ) 2'

lit_block = BLOCK
for a, b in [('(B ≃ₜ B)', '(%s ≃ₜ %s)' % (BALL, BALL)), (': B)', ': %s)' % BALL),
             ('phaseLift sign k (v b ξ)', 'φ (v b ξ)'), ('(phaseBudget k)', 'B'),
             ('secondInputAngle h b', THETA0), ('sigmaOf b (hatchAlpha h)', SIGMA0),
             ('conjIf (sign k)', 'C (sign k)'), ("conjIf (sign' k' ^^ true)", "C (sign' k' ^^ true)"),
             ('liftVertex u', 'lift 1 u')]:
    assert a in lit_block, a
    lit_block = lit_block.replace(a, b)
for bad in ['phaseLift', 'phaseBudget', 'secondInputAngle', 'sigmaOf', 'hatchAlpha', 'conjIf', 'liftVertex', 'compW',
            ': B)', 'B ≃ₜ']:
    assert bad not in lit_block, bad

RAW_HEAD = '''import TypeIIComponentDescendantTarget
import TypeIIRamifiedComponents
import TypeIISecondPortTarget

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: frozen raw target (root 65f300267)

Codex root dispatched this successor (`integration 65f300267`,
`CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE/TASK.md`).

**`originalRamifiedFirstNormalInverseTarget`** is the ENTIRE accepted `originalRamifiedComponentDescendantTraceTarget`
(`dd6d2668b`), copied verbatim from its frozen source. It keeps the SAME inputs, the same `let`s
(`a k sign m v z G α σ ζ c`), the SAME first-port eligibility `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`, the
same `∃ P` and every old conjunction. It assumes no unary first port and no success.

Inside the same `∃ P`, after the final old depth-one clause, root's block is appended verbatim:
- **(4) The phase.** `|phaseLift sign k (v b ξ)| ≤ phaseBudget k / 30`, `1 < α b ξ`, and `α b` is `1/32`-Lipschitz on
  the whole first ball.
- **(5) The native normal read.** `N : Bool → (B ≃ₜ B)`, a homeomorphism of the WHOLE closed radius-2 ball, with
  `N b ξ = c b ξ = (P b ξ).2` and norm preserved. `N` is bi-Lipschitz with constants `31/32` and `33/32`, and its
  inverse is `32/31`-Lipschitz.
- **(6) The inverse.** The exact inverse identity `ξ = J_{α(ξ)} Z` at the SAME `ξ`, the real angle lift
  `toPair (P b ξ) = (θ, Z)` with `|θ − θ₀| ≤ phaseBudget k / 120`, the original read, and a `1/124`-Lipschitz `θ`.
- **(7) The second guard.** The original second-port guard, written in the native normal coordinate `Z`.

`B` abbreviates the closed-ball subtype `↥(closedBall (0 : ℂ) 2)`.

Not claimed:
- variable-angle second components, hook or connector classification;
- all-depth shrinking, survival, singletons, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr lq AI AIII frameInv frameMap)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv hatchParam)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha sigmaOf)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex compW)
open Poincare4D.ActualTypeIISecondPort (secondInputAngle)

/-- The closed radius-2 ball `B = ↥(closedBall (0 : ℂ) 2)`. -/
abbrev B : Type := closedBall (0 : ℂ) 2

/-- **The SAME fixed-first-component descendant tuple with the whole-ball ramified first normal inverse.** -/
def originalRamifiedFirstNormalInverseTarget : Prop :=
'''

LIT_HEAD = '''import TypeIIRamifiedHatchTarget
import DepthTubes

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: frozen complete full literal (root 65f300267)

This is `originalRamifiedFirstNormalInverseTarget`, independently written out. Its old part is the ENTIRE accepted
`originalRamifiedComponentDescendantTraceFullLiteralTarget` body (`dd6d2668b`), copied verbatim from its frozen
source. The new block is appended inside the same `∃ P`.

It uses NO owned global helper:
- the ball abbreviation `B` is written out as `closedBall (0 : ℂ) 2`;
- `phaseLift`, `phaseBudget`, `conjIf` and `liftVertex` are replaced by the old literal's own `let`s (`φ`, `B`, `C`,
  `lift`);
- `secondInputAngle`, `sigmaOf` and `hatchAlpha` are expanded inline.

Upstream original symbols (`descPiece`, `sourceRead`, `stdPath`, `stdPattern`, `relStd`, `ancestor`, `toPair`,
`angleH`, `childA`, `childC`, `childPhase`, `phaseExponent`, `tubeChart`, `frameMap`, `frameInv`, `AI`, `AIII`) are
kept.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr wtε lq AI AIII frameInv frameMap cA cB)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)

/-- **The complete literal** of the whole-ball ramified first normal inverse. -/
def originalRamifiedFirstNormalInverseFullLiteralTarget : Prop :=
'''

raw = RAW_HEAD + RAW_OLD + ' ∧\n' + BLOCK + '\n\nend Poincare4D.ActualTypeIIRamifiedFirstNormal\n'
lit = LIT_HEAD + LIT_OLD + ' ∧\n' + lit_block + '\n\nend Poincare4D.ActualTypeIIRamifiedFirstNormal\n'
(S / 'TypeIIRamifiedFirstNormalTarget.lean').write_text(raw)
(S / 'TypeIIRamifiedFirstNormalFullLiteralTarget.lean').write_text(lit)
print('ok', len(raw), len(lit))
