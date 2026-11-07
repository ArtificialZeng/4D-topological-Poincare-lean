#!/usr/bin/env python3
"""Generator for the frozen raw targets of CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION (kept for provenance).

Raw: the ENTIRE accepted `originalRefinedDepthOneRelevelTarget` body, copied verbatim. The all-depth geometry and the
recursive scalar tail are appended INSIDE its `∃ θ₂ b₂ ε₂ r`, after `∀ x, |θ₂ x - θ₁ x| ≤ ε₀`. Full literal: the ENTIRE
accepted `originalRefinedDepthOneRelevelFullLiteralTarget` body, verbatim, with the same insertion inside its final
`let` block, written with literal local `let`s for every new helper.
"""
import os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
PRED = os.path.join(os.path.dirname(ROOT), 'actual_type_ii_refined_depth_one_relevel', 'source')

def body(fname, defname, last):
    t = open(os.path.join(PRED, fname)).read()
    i = t.index(f'def {defname} : Prop :=') + len(f'def {defname} : Prop :=')
    j = t.index('\n\nend Poincare4D.ActualTypeIIRefinedRelevel')
    b = t[i:j]
    assert b.endswith(last), b[-120:]
    return b

RAW_LAST = '            (∀ x, |θ₂ x - θ₁ x| ≤ ε₀)'
LIT_LAST = '             (∀ x, |θ₂ x - θ₁ x| ≤ ε₀))'
raw = body('TypeIIRefinedDepthOneRelevelTarget.lean', 'originalRefinedDepthOneRelevelTarget', RAW_LAST)
lit = body('TypeIIRefinedDepthOneRelevelFullLiteralTarget.lean', 'originalRefinedDepthOneRelevelFullLiteralTarget',
           LIT_LAST)


def tail(ind, R, K, P, A, extra_lets=''):
    """The appended all-depth geometry and recursive scalar tail (`R n`, `K n q`, `P n q`, `A j u` are spelled by
    the caller)."""
    t = ind
    return (" ∧\n" + extra_lets +
     f"{t}-- the fixed-first refined all-depth geometry, with the exact routing\n"
     f"{t}(∀ (j : ℕ) (u : Desc T D w j),\n"
     f"{t}  ancestor T (D + 1 + 1) j (Poincare4D.ActualTypeIIComponentDescendant.liftVertex u) = ({A('j', 'u')}).val) ∧\n"
     f"{t}(∀ (n : ℕ) (q : {R('n')}), IsCompact ({K('n', 'q')})) ∧\n"
     f"{t}(∀ (n : ℕ) (q q' : {R('n')}), q ≠ q' → Disjoint ({K('n', 'q')}) ({K('n', chr(113) + chr(39))})) ∧\n"
     f"{t}(∀ (n : ℕ) (i : Bool × Desc T D w (n + 1)), descPiece T D w (gapCentre e) (n + 1) i =\n"
     f"{t}  ⋃ q : {R('n')}, ⋃ (_ : q.1.1 = i), {K('n', 'q')}) ∧\n"
     f"{t}(∀ (n : ℕ) (q : {R('n + 1')}), {K('n + 1', 'q')} ⊆\n"
     f"{t}  interior ({K('n', '(' + P('n', 'q') + ')')})) ∧\n"
     f"{t}-- the actual recursive scalar continuation from the SAME θ₂\n"
     f"{t}∃ (Θ : ℕ → ℝ × ℝ → ℝ) (b : (n : ℕ) → {R('n')} → ℝ) (η rseq : ℕ → ℝ),\n"
     f"{t}  Θ 0 = θ₂ ∧ b 0 = b₂ ∧ η 0 = ε₂ ∧\n"
     f"{t}  (∀ n : ℕ, Continuous (Θ n) ∧ Function.Injective (b n) ∧\n"
     f"{t}    (∀ q : {R('n')}, b n q ∈ cantorExitLevels) ∧\n"
     f"{t}    (∀ q : {R('n')}, ∀ x ∈ {K('n', 'q')}, Θ n x = b n q) ∧\n"
     f"{t}    0 < η n ∧\n"
     f"{t}    (∀ q q' : {R('n')}, q ≠ q' → 8 * η n ≤ |b n q - b n q'|) ∧\n"
     f"{t}    (∀ (q : {R('n')}) (y : ℝ), |y - b n q| < 4 * η n →\n"
     f"{t}      ∀ v : List Bool, v.length < e.length + n + 4 → y ∉ closedGap v)) ∧\n"
     f"{t}  (∀ n : ℕ, 0 < rseq n ∧ η (n + 1) ≤ η n / 2 ∧\n"
     f"{t}    (∀ q : {R('n + 1')}, |b (n + 1) q - b n ({P('n', 'q')})| < η n) ∧\n"
     f"{t}    (∀ q : {R('n + 1')}, ({K('n + 1', 'q')}).Nonempty →\n"
     f"{t}      thickening (rseq n) ({K('n + 1', 'q')}) ⊆ interior ({K('n', '(' + P('n', 'q') + ')')})) ∧\n"
     f"{t}    (∀ x, (∀ q : {R('n')}, x ∉ interior ({K('n', 'q')})) → Θ (n + 1) x = Θ n x) ∧\n"
     f"{t}    (∀ x, (∀ q : {R('n + 1')}, ({K('n + 1', 'q')}).Nonempty →\n"
     f"{t}      x ∉ thickening (rseq n) ({K('n + 1', 'q')})) → Θ (n + 1) x = Θ n x) ∧\n"
     f"{t}    (∀ x, |Θ (n + 1) x - Θ n x| ≤ η n)) ∧\n"
     f"{t}  (∀ n m : ℕ, η (n + m) ≤ η n * (1 / 2 : ℝ) ^ m) ∧\n"
     f"{t}  (∀ (n m : ℕ) (x : ℝ × ℝ), |Θ (n + m) x - Θ n x| ≤ 2 * η n - 2 * η (n + m)) ∧\n"
     f"{t}  (∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : {R('0')}, x ∉ interior ({K('0', 'q')})) → Θ n x = θ₂ x) ∧\n"
     f"{t}  (∀ (n : ℕ) (x : ℝ × ℝ), |Θ n x - θ₁ x| ≤ 2 * ε₀)")

# raw: owned helpers
RAW_TAIL = tail('            ',
  R=lambda n: f"RefinedAt T D w ({n})",
  K=lambda n, q: f"pieceAt T D w (gapCentre e) ({n}) {q}",
  P=lambda n, q: f"parentAt T D w ({n}) {q}",
  A=lambda j, u: f"firstAncestor T D w {j} {u}")

# literal: local lets inside the existing let block, all helpers expanded
t = '             '
LIT_LETS = (
 f"{t}(let fA : (j : ℕ) → Desc T D w j → Desc T D w 0 := fun j =>\n"
 f"{t}   Nat.rec (motive := fun j => Desc T D w j → Desc T D w 0) (fun u => u)\n"
 f"{t}     (fun j ih u => ih (par T D w j u)) j\n"
 f"{t} let RA : ℕ → Type := fun n => {{q : (Bool × Desc T D w (n + 1)) × Bool //\n"
 f"{t}   q.2 = false ∨ (B (fA (n + 1) q.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9)}}\n"
 f"{t} let PA : (n : ℕ) → RA (n + 1) → RA n := fun n q =>\n"
 f"{t}   ⟨((q.1.1.1, par T D w (n + 1) q.1.1.2), q.1.2), q.2⟩\n"
 f"{t} let KA : (n : ℕ) → RA n → Set (ℝ × ℝ) := fun n q =>\n"
 f"{t}   if B (fA (n + 1) q.1.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9 then\n"
 f"{t}     descPiece T D w (gapCentre e) (n + 1) q.1.1 ∩ FD q.1.1.1 (fA (n + 1) q.1.1.2) q.1.2\n"
 f"{t}   else descPiece T D w (gapCentre e) (n + 1) q.1.1\n")
LIT_TAIL = tail(t + ' ',
  R=lambda n: f"RA ({n})",
  K=lambda n, q: f"KA ({n}) {q}",
  P=lambda n, q: f"PA ({n}) {q}",
  A=lambda j, u: f"fA {j} {u}",
  extra_lets=LIT_LETS) + '))'

OPENS = '''noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedAllDepth

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.ActualTypeIIRefinedRelevel (eligible Refined firstDisk refinedK refinedU)
'''
OPENS2 = '''open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)
'''
HELPERS = '''
/-- The first original ancestor (depth zero) of a descendant at depth `j`, through the literal `par`:
`firstAncestor 0 u = u` and `firstAncestor (j + 1) u = firstAncestor j (par j u)`. It is spelled as the explicit
dependent `Nat.rec`, so that both equations hold by `rfl` and the full literal is definitionally equal. -/
noncomputable def firstAncestor (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    (j : ℕ) → Desc T D w j → Desc T D w 0 := fun j =>
  Nat.rec (motive := fun j => Desc T D w j → Desc T D w 0) (fun u => u) (fun j ih u => ih (par T D w j u)) j

/-- The refined labels at stage `n` (original depth `n + 1`): coarse label and the FIXED first-component tag. -/
def RefinedAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (n : ℕ) : Type :=
  {q : (Bool × Desc T D w (n + 1)) × Bool // q.2 = false ∨ eligible (firstAncestor T D w (n + 1) q.1.2)}

/-- The refined parent: the literal `par` with the SAME tag. -/
noncomputable def parentAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (n : ℕ)
    (q : RefinedAt T D w (n + 1)) : RefinedAt T D w n :=
  ⟨((q.1.1.1, par T D w (n + 1) q.1.1.2), q.1.2), q.2⟩

/-- The actual refined source piece at stage `n`. -/
noncomputable def pieceAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (n : ℕ) (q : RefinedAt T D w n) :
    Set (ℝ × ℝ) :=
  if eligible (firstAncestor T D w (n + 1) q.1.1.2) then
    descPiece T D w L (n + 1) q.1.1 ∩ firstDisk q.1.1.1 (firstAncestor T D w (n + 1) q.1.1.2) q.1.2
  else descPiece T D w L (n + 1) q.1.1
'''
DOC_COMMON = '''Codex root dispatched this successor (`integration f70bac77a`,
`CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION/TASK.md`). The ENTIRE accepted
`originalRefinedDepthOneRelevelTarget` is kept verbatim: every input and output, the ONE base tuple, the SAME `θ₂`,
`b₂`, `ε₂`, and the first radius `r`. Inside its `∃ θ₂ b₂ ε₂ r`, after `∀ x, |θ₂ x − θ₁ x| ≤ ε₀`, two blocks are
appended.

**The fixed-first refined all-depth geometry.**
- The exact routing `ancestor T (D + 2) j (liftVertex u) = (firstAncestor j u).val`, for every `j`.
- For every stage `n`, the actual pieces `pieceAt n` are compact and pairwise disjoint, and they exactly cover each
  coarse original piece at depth `n + 1`.
- Strict nesting in the ambient `ℝ × ℝ`: `pieceAt (n + 1) q ⊆ interior (pieceAt n (parentAt n q))`.

The first-component tag is fixed, with the same eligibility, and the unsplit fallback is kept. Empty pieces and labels
are supported.

**The actual recursive scalar continuation.** `Θ 0 = θ₂`, `b 0 = b₂` and `η 0 = ε₂`. At every stage:
- Cantor-exit plateaus with `8 η n` separation and the gap margin at depth `e.length + n + 4`;
- transitions with `η (n + 1) ≤ η n / 2`, exits within `η n` of the parent, support in the parent interiors, and
  `|Θ (n + 1) − Θ n| ≤ η n`.

Overall: dyadic decay, finite telescoping `|Θ (n + m) − Θ n| ≤ 2 η n − 2 η (n + m)`, `Θ n = θ₂` off the initial refined
interiors, and `|Θ n − θ₁| ≤ 2 ε₀`.

Not claimed:
- a limit, spatial diameter decay, survival or singletons;
- new per-port splitting, ambient flatness or isotopy;
- hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
-/
'''
IMPORTS = 'import TypeIIRefinedDepthOneRelevelTarget\nimport TypeIIComponentDescendantTarget\n\n'
DOC1 = IMPORTS + '/-!\n# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: frozen raw target (root f70bac77a)\n\n' + DOC_COMMON + '\n'
DOC2 = (IMPORTS + '/-!\n# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: frozen complete full literal (root f70bac77a)\n\n'
  'This is the ENTIRE accepted `originalRefinedDepthOneRelevelFullLiteralTarget`, verbatim. It keeps all six expanded\n'
  '`StageInv` fields and the expanded refined depth-one block. The new blocks are inserted inside its final `let`\n'
  'block, with `firstAncestor` as an explicit dependent `Nat.rec` and `RefinedAt`, `parentAt` and `pieceAt` as\n'
  'literal local `let`s.\n\n' + DOC_COMMON + '\n')
src = os.path.join(ROOT, 'source')
assert lit.endswith(LIT_LAST)
lit_cut = lit[:-1]  # drop the final ')' closing the old let block; LIT_TAIL re-closes it
open(os.path.join(src, 'TypeIIRefinedAllDepthTarget.lean'), 'w').write(
    DOC1 + OPENS + HELPERS + '\n' + OPENS2 +
    '\n/-- **The SAME refined depth-one tuple with the all-depth geometry and the recursive continuation.** -/\n'
    'def originalRefinedAllDepthContinuationTarget : Prop :=' + raw + RAW_TAIL +
    '\n\nend Poincare4D.ActualTypeIIRefinedAllDepth\n')
open(os.path.join(src, 'TypeIIRefinedAllDepthFullLiteralTarget.lean'), 'w').write(
    DOC2 + OPENS + OPENS2 +
    '\n/-- **The complete literal** of the refined all-depth continuation. -/\n'
    'def originalRefinedAllDepthContinuationFullLiteralTarget : Prop :=' + lit_cut + LIT_TAIL +
    '\n\nend Poincare4D.ActualTypeIIRefinedAllDepth\n')
print('ok')
