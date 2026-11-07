#!/usr/bin/env python3
"""Generator for the frozen raw targets of CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT (kept for provenance).

Raw: the ENTIRE accepted `originalRefinedAllDepthContinuationTarget` body, verbatim, then the single limit block
inside its `∃ Θ b η rseq`, after `∀ n x, |Θ n x - θ₁ x| ≤ 2 * ε₀`. Full literal: the ENTIRE accepted
`originalRefinedAllDepthContinuationFullLiteralTarget` body, verbatim, with the same block inserted inside its inner
`let` block (`RA`, `KA`, `PA` there) and every new local notation expanded.
"""
import os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
PRED = os.path.join(os.path.dirname(ROOT), 'actual_type_ii_refined_all_depth_continuation', 'source')
RAW_LAST = '              (∀ (n : ℕ) (x : ℝ × ℝ), |Θ n x - θ₁ x| ≤ 2 * ε₀)'
LIT_LAST = '                (∀ (n : ℕ) (x : ℝ × ℝ), |Θ n x - θ₁ x| ≤ 2 * ε₀)))'


def body(fname, defname, last):
    t = open(os.path.join(PRED, fname)).read()
    i = t.index(f'def {defname} : Prop :=') + len(f'def {defname} : Prop :=')
    j = t.index('\n\nend Poincare4D.ActualTypeIIRefinedAllDepth')
    b = t[i:j]
    assert b.endswith(last), b[-150:]
    return b


raw = body('TypeIIRefinedAllDepthTarget.lean', 'originalRefinedAllDepthContinuationTarget', RAW_LAST)
lit = body('TypeIIRefinedAllDepthFullLiteralTarget.lean', 'originalRefinedAllDepthContinuationFullLiteralTarget',
           LIT_LAST)


def block(t, R, K, P, GAMMA, POINT, SPATIAL, DISK):
    """The limit block. `R n`, `K n q`, `P n q`, `Γ`, `point x`, `spatial z` and `DiskInf` are spelled by the
    caller."""
    pt = POINT('x')
    sp = SPATIAL(pt)
    return (" ∧\n"
     f"{t}∃ Θinf : ℝ × ℝ → ℝ,\n"
     f"{t}  -- the analytic limit of the SAME sequence\n"
     f"{t}  Summable η ∧ (∀ n : ℕ, ∑' j : ℕ, η (j + n) ≤ 2 * η n) ∧\n"
     f"{t}  Continuous Θinf ∧ TendstoUniformly Θ Θinf Filter.atTop ∧\n"
     f"{t}  (∀ (n : ℕ) (x : ℝ × ℝ), |Θinf x - Θ n x| ≤ 2 * η n) ∧\n"
     f"{t}  (∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : {R('n')}, x ∉ interior ({K('n', 'q')})) → Θinf x = Θ n x) ∧\n"
     f"{t}  (∀ x : ℝ × ℝ, (∀ i : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i)) →\n"
     f"{t}    Θinf x = θ₁ x) ∧\n"
     f"{t}  (∀ x : ℝ × ℝ, |Θinf x - θ₁ x| ≤ 2 * ε₀) ∧\n"
     f"{t}  (∀ (n : ℕ) (q : {R('n')}) (x : ℝ × ℝ), x ∈ {K('n', 'q')} →\n"
     f"{t}    ∀ u : List Bool, u.length < e.length + n + 4 → Θinf x ∉ closedGap u) ∧\n"
     f"{t}  -- the nine actual marked geometry outputs of the SAME limit (`nine_outputs`)\n"
     f"{t}  (∀ p : ℝ × ℝ, |Θinf p - (gapCentre e + boxHeight W p)| ≤ κ + 2 * ε₀) ∧\n"
     f"{t}  (∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) →\n"
     f"{t}    Θinf p = gapCentre e + boxHeight W p) ∧\n"
     f"{t}  (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), Θinf (r, 0) ≠ Θinf (r + 2 * Real.pi, 0)) ∧\n"
     f"{t}  (∀ p ∈ truncEdge 2, Θinf p = gapCentre e) ∧\n"
     f"{t}  (∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ Θinf p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧\n"
     f"{t}  heightLift Θinf '' spanDomain ⊆ E.source ∧\n"
     f"{t}  (∀ u : Real.Angle, stagePlacement T D w (heightLift Θinf (innerCircleMap 2 u)) =\n"
     f"{t}    ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧\n"
     f"{t}  Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift Θinf '' truncDisk 2)) ∧\n"
     f"{t}  stagePlacement T D w '' (heightLift Θinf '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =\n"
     f"{t}    range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) ∧\n"
     f"{t}  (∀ x : ℝ × ℝ, Θinf x ∈ Ioo (0 : ℝ) 1) ∧\n"
     f"{t}  -- the physical spatial read of the SAME refined persistent source set\n"
     f"{t}  (∀ x ∈ truncDisk 2, ({pt}).2.1 = Θinf x ∧ {sp} = sourceRead T D w (gapCentre e) x) ∧\n"
     f"{t}  (∀ x ∈ truncDisk 2, x ∈ {GAMMA} ↔ ∀ n : ℕ, ∃ v : Desc T D w (n + 1),\n"
     f"{t}    {sp} ∈ tubeOf T (D + 1 + ((n + 1) + 1)) v.val) ∧\n"
     f"{t}  (∀ (n : ℕ) (v : Desc T D w (n + 1)) (u : List Bool), u.length < e.length + n + 4 →\n"
     f"{t}    Disjoint {DISK} (stageBox T (D + 1 + (n + 1)) v.val (gapCentre u) (gapHalfWidth u))) ∧\n"
     f"{t}  -- the refined address classes and the exact fibre law\n"
     f"{t}  IsCompact {GAMMA} ∧ {GAMMA} ⊆ truncDisk 2 ∧\n"
     f"{t}  (∀ x ∈ {GAMMA}, Θinf x ∈ cantorExitLevels) ∧\n"
     f"{t}  (∀ x ∈ {GAMMA}, ∃! i : (n : ℕ) → {R('n')},\n"
     f"{t}    (∀ n : ℕ, x ∈ {K('n', '(i n)')}) ∧ (∀ n : ℕ, i n = {P('n', '(i (n + 1))')})) ∧\n"
     f"{t}  (∀ (n : ℕ) (q q' : {R('n')}) (x y : ℝ × ℝ), x ∈ {K('n', 'q')} → y ∈ {K('n', chr(113) + chr(39))} →\n"
     f"{t}    q ≠ q' → 4 * η n ≤ |Θinf x - Θinf y|) ∧\n"
     f"{t}  (∀ x ∈ {GAMMA}, ∀ y ∈ {GAMMA}, Θinf x = Θinf y ↔\n"
     f"{t}    ∀ n : ℕ, ∃ q : {R('n')}, x ∈ {K('n', 'q')} ∧ y ∈ {K('n', 'q')})")


RAW_BLOCK = block('              ',
  R=lambda n: f"RefinedAt T D w ({n})",
  K=lambda n, q: f"pieceAt T D w (gapCentre e) ({n}) {q}",
  P=lambda n, q: f"parentAt T D w ({n}) {q}",
  GAMMA="(⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w (gapCentre e) n q)",
  POINT=lambda x: f"stagePlacement T D w (heightLift Θinf {x})",
  SPATIAL=lambda z: f"(({z}).1, ({z}).2.2)",
  DISK="(stagePlacement T D w '' (heightLift Θinf '' truncDisk 2))")
LIT_BLOCK = block('                ',
  R=lambda n: f"RA ({n})",
  K=lambda n, q: f"KA ({n}) {q}",
  P=lambda n, q: f"PA ({n}) {q}",
  GAMMA="(⋂ n : ℕ, ⋃ q : RA n, KA n q)",
  POINT=lambda x: f"stagePlacement T D w (heightLift Θinf {x})",
  SPATIAL=lambda z: f"(({z}).1, ({z}).2.2)",
  DISK="(stagePlacement T D w '' (heightLift Θinf '' truncDisk 2))")

OPENS = '''noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedSameLimit

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.ActualTypeIIRefinedRelevel (eligible Refined firstDisk refinedK refinedU)
open Poincare4D.ActualTypeIIRefinedAllDepth (firstAncestor RefinedAt parentAt pieceAt)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)
'''
DOC_COMMON = '''Codex root dispatched this successor (`integration 61ccae657`, `CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT/TASK.md`).
The ENTIRE accepted `originalRefinedAllDepthContinuationTarget` is kept verbatim. That includes every input and
output, the ONE base tuple, the SAME `θ₂, b₂, ε₂, r`, the routing and geometry, and the SAME chosen `Θ, b, η, rseq`.

Inside its `∃ Θ b η rseq`, after `∀ n x, |Θ n x − θ₁ x| ≤ 2 ε₀`, a single limit block is appended. Its limit `Θinf`
has the following properties.
- **The analytic limit.** `Summable η`, the tails `∑' η (j + n) ≤ 2 η n`, uniform convergence of the SAME `Θ`, and
  `|Θinf − Θ n| ≤ 2 η n`.
- **Fixed rooms.** `Θinf = Θ n` off the stage-`n` interiors, and `Θinf = θ₁` off the old depth-zero interiors. Also
  `|Θinf − θ₁| ≤ 2 ε₀`.
- **Gaps.** The finite gaps are avoided on every stage piece.
- **Marked geometry.** The nine actual marked outputs of `nine_outputs` hold for `Θinf`, with the SAME `E` and `Fdisk`,
  and `Θinf ∈ (0, 1)`.
- **The physical read** of the SAME refined persistent source set, and the deep `stageBox` avoidance.
- **Addresses.** The persistent set `Γ` is compact, takes Cantor EXIT values, and has unique coherent refined
  addresses. Separation is `4 η n`, with the exact height-fibre law.

Internally, the proof picks the width `εuse = min ε (min (leftEndpoint e) (1 − rightEndpoint e) / 4)` before the ONE
predecessor call. Only the outer bound `W < gapHalfWidth e + ε` is weakened back to the caller's `ε`.

Not claimed:
- physical diameter decay, nonemptiness of every branch, singleton fibres or shrinking;
- ambient isotopy, new deeper-port splits, hairs and the mapping cylinder;
- Casson standardness, DET and Poincaré.
-/
'''
IMPORTS = 'import TypeIIRefinedAllDepthTarget\n\n'
DOC1 = IMPORTS + '/-!\n# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: frozen raw target (root 61ccae657)\n\n' + DOC_COMMON + '\n'
DOC2 = (IMPORTS + '/-!\n# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: frozen complete full literal (root 61ccae657)\n\n'
  'This is the ENTIRE accepted `originalRefinedAllDepthContinuationFullLiteralTarget`, verbatim. It keeps all six\n'
  'expanded `StageInv` fields, the expanded refined depth-one block, and the all-depth `fA / RA / PA / KA` lets. The\n'
  'limit block is inserted inside its inner `let` block, with `L`, `R`, `K`, `P`, `Γ`, `point`, `spatial` and\n'
  '`DiskInf` written out.\n\n' + DOC_COMMON + '\n')
src = os.path.join(ROOT, 'source')
lit_cut = lit[:-2]  # drop the two ')' closing the old let blocks; re-closed after the block
open(os.path.join(src, 'TypeIIRefinedSameLimitTarget.lean'), 'w').write(
    DOC1 + OPENS +
    '\n/-- **The SAME refined all-depth tuple with the uniform limit of the SAME sequence.** -/\n'
    'def originalRefinedSameUniformLimitTarget : Prop :=' + raw + RAW_BLOCK +
    '\n\nend Poincare4D.ActualTypeIIRefinedSameLimit\n')
open(os.path.join(src, 'TypeIIRefinedSameLimitFullLiteralTarget.lean'), 'w').write(
    DOC2 + OPENS +
    '\n/-- **The complete literal** of the same refined uniform limit. -/\n'
    'def originalRefinedSameUniformLimitFullLiteralTarget : Prop :=' + lit_cut + LIT_BLOCK + '))' +
    '\n\nend Poincare4D.ActualTypeIIRefinedSameLimit\n')
print('ok')
