#!/usr/bin/env python3
"""Generator for the frozen raw targets of CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT (kept for provenance)."""
import os
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.dirname(HERE)
STEP=os.path.join(os.path.dirname(ROOT),'actual_type_ii_descendant_relevel_step','source','TypeIIRelevelStepTarget.lean')

def inv(J, TH, B, EP, expand, ind):
    """StageInv J TH B EP, either by name or expanded clause by clause; B is a lambda-free expression `B i`."""
    if not expand:
        return f"StageInv T D w e {J} {TH} {B[0]} {EP}"
    bi=B[1]
    s=ind
    return (f"(Continuous {TH} ∧\n"
      f"{s}  (∀ (i : Bool × Desc T D w {J}), ∀ p ∈ descPiece T D w (gapCentre e) {J} i, {TH} p = {bi('i')}) ∧\n"
      f"{s}  (∀ i : Bool × Desc T D w {J}, {bi('i')} ∈ cantorExitLevels) ∧\n"
      f"{s}  0 < {EP} ∧\n"
      f"{s}  (∀ i i' : Bool × Desc T D w {J}, i ≠ i' → 8 * {EP} ≤ |{bi('i')} - {bi(chr(105)+chr(39))}|) ∧\n"
      f"{s}  (∀ (i : Bool × Desc T D w {J}) (y : ℝ), |y - {bi('i')}| < 4 * {EP} →\n"
      f"{s}    ∀ v : List Bool, v.length < e.length + {J} + 3 → y ∉ closedGap v))")

def seq_tuple(TH0, B0, EP0, expand, ind):
    """The sequence / limit tuple, with theta 0 = TH0, b 0 = B0 (a function), eps 0 = EP0."""
    s=ind
    inv_j=inv('j','(θ j)',('(b j)', lambda i: f"b j {i}"),'(ε j)',expand,s+'    ')
    return (f"∃ (θ : ℕ → ℝ × ℝ → ℝ) (b : (j : ℕ) → Bool × Desc T D w j → ℝ) (ε r : ℕ → ℝ) (θInf : ℝ × ℝ → ℝ),\n"
      f"{s}  θ 0 = {TH0} ∧ b 0 = {B0} ∧ ε 0 = {EP0} ∧\n"
      f"{s}  (∀ j : ℕ, {inv_j}) ∧\n"
      f"{s}  (∀ j : ℕ, 0 < r j ∧ ε (j + 1) ≤ ε j / 2 ∧\n"
      f"{s}    (∀ i : Bool × Desc T D w (j + 1), |b (j + 1) i - b j (i.1, par T D w j i.2)| < ε j) ∧\n"
      f"{s}    (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →\n"
      f"{s}      thickening (r j) (descPiece T D w (gapCentre e) (j + 1) i) ⊆\n"
      f"{s}        interior (descPiece T D w (gapCentre e) j (i.1, par T D w j i.2))) ∧\n"
      f"{s}    (∀ p, (∀ i : Bool × Desc T D w j, p ∉ interior (descPiece T D w (gapCentre e) j i)) →\n"
      f"{s}      θ (j + 1) p = θ j p) ∧\n"
      f"{s}    (∀ p, (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →\n"
      f"{s}      p ∉ thickening (r j) (descPiece T D w (gapCentre e) (j + 1) i)) → θ (j + 1) p = θ j p) ∧\n"
      f"{s}    (∀ p, |θ (j + 1) p - θ j p| ≤ ε j)) ∧\n"
      f"{s}  Summable ε ∧ (∀ j : ℕ, ∑' n : ℕ, ε (n + j) ≤ 2 * ε j) ∧\n"
      f"{s}  Continuous θInf ∧ TendstoUniformly θ θInf Filter.atTop ∧\n"
      f"{s}  (∀ (j : ℕ) (p : ℝ × ℝ), |θInf p - θ j p| ≤ 2 * ε j) ∧\n"
      f"{s}  (∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) → θInf p = {TH0} p) ∧\n"
      f"{s}  (∀ (j : ℕ) (i : Bool × Desc T D w j), ∀ p ∈ descPiece T D w (gapCentre e) j i,\n"
      f"{s}    ∀ v : List Bool, v.length < e.length + j + 3 → θInf p ∉ closedGap v)")

HEADER_OPEN='''noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)
'''

t=open(STEP).read()
i=t.index('def relevelBaseTarget : Prop :=')+len('def relevelBaseTarget : Prop :=')
j=t.index('\n/-- **The literal original consumer**')
base=t[i:j].rstrip()
old_tail="""        ∃ ε₀ : ℝ, StageInv T D w e 0 θ₁ (fun i => a (i.1, eqDesc0 T D w i.2)) ε₀ ∧
          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e"""
assert base.count(old_tail)==1
B0='(fun i : Bool × Desc T D w 0 => a (i.1, eqDesc0 T D w i.2))'
tail_named=("        ∃ ε₀ : ℝ, StageInv T D w e 0 θ₁ (fun i => a (i.1, eqDesc0 T D w i.2)) ε₀ ∧\n"
  "          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e ∧\n          "+seq_tuple('θ₁',B0,'ε₀',False,'          '))
inv0=inv('0','θ₁',(B0, lambda i: f"a ({i}.1, eqDesc0 T D w {i}.2)"),'ε₀',True,'          ')
tail_full=("        ∃ ε₀ : ℝ,\n          "+inv0+" ∧\n"
  "          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e ∧\n          "+seq_tuple('θ₁',B0,'ε₀',True,'          '))
base_named=base.replace(old_tail,tail_named)
base_full=base.replace(old_tail,tail_full)
generic=("\n  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (θ₀ : ℝ × ℝ → ℝ)\n"
  "    (b₀ : Bool × Desc T D w 0 → ℝ) (ε₀ : ℝ), StageInv T D w e 0 θ₀ b₀ ε₀ →\n    "+seq_tuple('θ₀','b₀','ε₀',False,'    '))

DOC1='''import TypeIIRelevelStepTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: frozen raw targets (root 99af37c4c)

Codex root dispatched this successor (`integration 99af37c4c`, `CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT/TASK.md`):
the SAME original descendant sequence, its summable tail, and the continuous uniform height limit.

**`relevelLimitTarget`.** Start from any actual initial state `θ₀`, `b₀`, `ε₀` with `StageInv 0`. Then there are
`θ : ℕ → ℝ × ℝ → ℝ`, `b : (j : ℕ) → Bool × Desc T D w j → ℝ`, `ε, r : ℕ → ℝ` and `θInf` such that:
- `θ 0 = θ₀`, `b 0 = b₀` and `ε 0 = ε₀`;
- `StageInv j (θ j) (b j) (ε j)` holds for EVERY `j`;
- EVERY clause of the frozen `relevelStepTarget` holds for the same consecutive states and the SAME `r j`;
- `Summable ε`, and every tail `∑' n, ε (n + j) ≤ 2 ε j`;
- `θInf` is continuous, `TendstoUniformly θ θInf atTop`, and `|θInf − θ j| ≤ 2 ε j`;
- `θInf = θ₀` outside BOTH original hatch interiors;
- on every depth-`j` piece, `θInf` avoids every `closedGap v` of length `< e.length + j + 3`.

**`relevelLimitBaseTarget`.** This is the original base consumer. It is the ENTIRE `relevelBaseTarget`, every field
unchanged, from ONE invocation. In its SAME innermost `ε₀` existential, the sequence/limit tuple above is appended with
`θ 0 = θ₁`, `b 0 = a ∘ (id × eqDesc0)` and `ε 0 = ε₀`.

Not claimed:
- that `θInf` takes Cantor EXIT values, or global injectivity;
- `θ₁`'s flatness or clasp for `θInf`;
- diameter decay, and the shared-prefix identification;
- the hairs, the mapping cylinder, and Lemma 8.1;
- Casson standardness, DET and Poincaré.
-/

'''
DOC2='''import TypeIIRelevelStepTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: frozen complete literal contract

**`relevelLimitFullLiteralTarget`.** It is the ENTIRE `relevelBaseTarget` from ONE invocation, every old field unchanged.
In its SAME innermost `ε₀` existential:
- `StageInv 0 θ₁ (a ∘ (id × eqDesc0)) ε₀` is expanded clause by clause, followed by the budget;
- the sequence/limit tuple follows, with `StageInv j` expanded clause by clause at every depth;
- every transition clause uses the actual original `descPiece` / `par`;
- the convergence, tail, outside-hatch fixedness and finite-gap conclusions follow.

There is no `paramPiece`, binary rotated stage sequence or second invocation.
-/

'''
f1=DOC1+HEADER_OPEN+'''
/-- **The SAME original relevel sequence, its summable tail and its continuous uniform limit.** -/
def relevelLimitTarget : Prop :='''+generic+'''

/-- **The original base consumer**: ONE base tuple, with the sequence and limit appended in its SAME `ε₀`. -/
def relevelLimitBaseTarget : Prop :='''+base_named+'''

end Poincare4D.ActualTypeIIRelevelStep
'''
f2=DOC2+HEADER_OPEN+'''
/-- **The complete literal contract** of the sequence and limit, on ONE base tuple. -/
def relevelLimitFullLiteralTarget : Prop :='''+base_full+'''

end Poincare4D.ActualTypeIIRelevelStep
'''
open(os.path.join(ROOT,'source','TypeIIRelevelLimitTarget.lean'),'w').write(f1)
open(os.path.join(ROOT,'source','TypeIIRelevelLimitFullLiteralTarget.lean'),'w').write(f2)
print('ok', len(f1), len(f2))
