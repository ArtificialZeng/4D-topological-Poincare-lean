#!/usr/bin/env python3
"""Generator for the frozen raw targets of CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL (kept for provenance).

Raw: the ENTIRE accepted relevelBaseTarget body, copied verbatim, then the refined depth-one tail appended inside the
SAME `∃ ε₀`, after its margin clauses. Full literal: the base portion of the accepted relevelFullLiteralTarget (the
SAME base, with StageInv already expanded into its six fields), cut after the same margin clauses, then the tail
with every owned helper expanded as a literal local `let`.
"""
import os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
RS = os.path.join(os.path.dirname(ROOT), 'actual_type_ii_descendant_relevel_step', 'source')
MARGIN = '          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e'

raw_src = open(os.path.join(RS, 'TypeIIRelevelStepTarget.lean')).read()
i = raw_src.index('def relevelBaseTarget : Prop :=') + len('def relevelBaseTarget : Prop :=')
j = raw_src.index('\n\n', i)
base = raw_src[i:j]
assert base.endswith(MARGIN), base[-80:]

lit_src = open(os.path.join(RS, 'TypeIIRelevelFullLiteralTarget.lean')).read()
i2 = lit_src.index('def relevelFullLiteralTarget : Prop :=') + len('def relevelFullLiteralTarget : Prop :=')
j2 = lit_src.index(MARGIN + ' ∧\n', i2) + len(MARGIN)
lbase = lit_src[i2:j2]

t = '          '
TAIL_RAW = (" ∧\n"
 f"{t}-- the refined depth-one labels, their original pieces and open rooms\n"
 f"{t}(∀ q : Refined T D w, IsCompact (refinedK (gapCentre e) q)) ∧\n"
 f"{t}(∀ q q' : Refined T D w, q ≠ q' → Disjoint (refinedK (gapCentre e) q) (refinedK (gapCentre e) q')) ∧\n"
 f"{t}(∀ q : Refined T D w, IsOpen (refinedU (gapCentre e) q)) ∧\n"
 f"{t}(∀ q : Refined T D w, refinedK (gapCentre e) q ⊆ refinedU (gapCentre e) q) ∧\n"
 f"{t}(∀ q : Refined T D w, refinedU (gapCentre e) q ⊆\n"
 f"{t}  interior (descPiece T D w (gapCentre e) 0 (q.1.1.1, par T D w 0 q.1.1.2))) ∧\n"
 f"{t}(∀ i : Bool × Desc T D w 1, descPiece T D w (gapCentre e) 1 i =\n"
 f"{t}  ⋃ q : Refined T D w, ⋃ (_ : q.1.1 = i), refinedK (gapCentre e) q) ∧\n"
 f"{t}-- the actual scalar relevel in the SAME base tuple\n"
 f"{t}∃ (θ₂ : ℝ × ℝ → ℝ) (b₂ : Refined T D w → ℝ) (ε₂ r : ℝ),\n"
 f"{t}  Continuous θ₂ ∧ Function.Injective b₂ ∧\n"
 f"{t}  (∀ q : Refined T D w, b₂ q ∈ cantorExitLevels) ∧\n"
 f"{t}  (∀ q : Refined T D w, |b₂ q - a (q.1.1.1, eqDesc0 T D w (par T D w 0 q.1.1.2))| < ε₀) ∧\n"
 f"{t}  (∀ q : Refined T D w, ∀ x ∈ refinedK (gapCentre e) q, θ₂ x = b₂ q) ∧\n"
 f"{t}  0 < ε₂ ∧ ε₂ ≤ ε₀ / 2 ∧ 0 < r ∧\n"
 f"{t}  (∀ q q' : Refined T D w, q ≠ q' → 8 * ε₂ ≤ |b₂ q - b₂ q'|) ∧\n"
 f"{t}  (∀ (q : Refined T D w) (y : ℝ), |y - b₂ q| < 4 * ε₂ → ∀ v : List Bool, v.length < e.length + 4 → y ∉ closedGap v) ∧\n"
 f"{t}  (∀ q : Refined T D w, (refinedK (gapCentre e) q).Nonempty → thickening r (refinedK (gapCentre e) q) ⊆ refinedU (gapCentre e) q) ∧\n"
 f"{t}  (∀ x, (∀ q : Refined T D w, (refinedK (gapCentre e) q).Nonempty → x ∉ thickening r (refinedK (gapCentre e) q)) → θ₂ x = θ₁ x) ∧\n"
 f"{t}  (∀ x, (∀ i₀ : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i₀)) → θ₂ x = θ₁ x) ∧\n"
 f"{t}  (∀ x, |θ₂ x - θ₁ x| ≤ ε₀)")

ELIG = ("(B (par T D w 0 q.1.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9)")
TAIL_LIT = (" ∧\n"
 f"{t}(let s : Bool := T.sign D (T.children D w).1 (T.children D w).2\n"
 f"{t} let C : Bool → ℂ → ℂ := fun b z => if b then (starRingEnd ℂ) z else z\n"
 f"{t} let qh : Bool → ℂ → ℝ × ℝ := fun h =>\n"
 f"{t}   if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))\n"
 f"{t}   else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)\n"
 f"{t} let Uinv : Bool → ℂ → ℂ := fun h Z =>\n"
 f"{t}   ((angleH ((if h then cB else cA : ℝ) : Real.Angle) : Circle) : ℂ) ^ 2 * C s Z\n"
 f"{t} let B : Desc T D w 0 → ℝ := fun v₀ =>\n"
 f"{t}   ∑ ℓ : Fin (T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1),\n"
 f"{t}     if ℓ = (T.children (D + 1) v₀.val).2 then 0 else\n"
 f"{t}       238 / (2048 * |((T.children (D + 1) v₀.val).2.val : ℝ) - (ℓ.val : ℝ)| - 119)\n"
 f"{t} let Refined : Type := {{j : (Bool × Desc T D w 1) × Bool //\n"
 f"{t}   j.2 = false ∨ (B (par T D w 0 j.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9)}}\n"
 f"{t} let FD : Bool → Desc T D w 0 → Bool → Set (ℝ × ℝ) := fun h v₀ b =>\n"
 f"{t}   range (fun ξ : closedBall (0 : ℂ) 2 =>\n"
 f"{t}     qh h (Uinv h (childA (T.children (D + 1) v₀.val).2 +\n"
 f"{t}       childC (n := T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1) •\n"
 f"{t}         C (T.sign (D + 1) (T.children (D + 1) v₀.val).1 (T.children (D + 1) v₀.val).2 ^^ true)\n"
 f"{t}           ((if b then -lq else lq) + (wtr : ℂ) * ξ))))\n"
 f"{t} let K : Refined → Set (ℝ × ℝ) := fun q =>\n"
 f"{t}   if {ELIG} then\n"
 f"{t}     descPiece T D w (gapCentre e) 1 q.1.1 ∩ FD q.1.1.1 (par T D w 0 q.1.1.2) q.1.2\n"
 f"{t}   else descPiece T D w (gapCentre e) 1 q.1.1\n"
 f"{t} let U : Refined → Set (ℝ × ℝ) := fun q =>\n"
 f"{t}   if {ELIG} then interior (FD q.1.1.1 (par T D w 0 q.1.1.2) q.1.2)\n"
 f"{t}   else interior (descPiece T D w (gapCentre e) 0 (q.1.1.1, par T D w 0 q.1.1.2))\n"
 f"{t} (∀ q : Refined, IsCompact (K q)) ∧\n"
 f"{t} (∀ q q' : Refined, q ≠ q' → Disjoint (K q) (K q')) ∧\n"
 f"{t} (∀ q : Refined, IsOpen (U q)) ∧\n"
 f"{t} (∀ q : Refined, K q ⊆ U q) ∧\n"
 f"{t} (∀ q : Refined, U q ⊆ interior (descPiece T D w (gapCentre e) 0 (q.1.1.1, par T D w 0 q.1.1.2))) ∧\n"
 f"{t} (∀ i : Bool × Desc T D w 1, descPiece T D w (gapCentre e) 1 i = ⋃ q : Refined, ⋃ (_ : q.1.1 = i), K q) ∧\n"
 f"{t} ∃ (θ₂ : ℝ × ℝ → ℝ) (b₂ : Refined → ℝ) (ε₂ r : ℝ),\n"
 f"{t}   Continuous θ₂ ∧ Function.Injective b₂ ∧\n"
 f"{t}   (∀ q, b₂ q ∈ cantorExitLevels) ∧\n"
 f"{t}   (∀ q : Refined, |b₂ q - a (q.1.1.1, eqDesc0 T D w (par T D w 0 q.1.1.2))| < ε₀) ∧\n"
 f"{t}   (∀ q, ∀ x ∈ K q, θ₂ x = b₂ q) ∧\n"
 f"{t}   0 < ε₂ ∧ ε₂ ≤ ε₀ / 2 ∧ 0 < r ∧\n"
 f"{t}   (∀ q q', q ≠ q' → 8 * ε₂ ≤ |b₂ q - b₂ q'|) ∧\n"
 f"{t}   (∀ q y, |y - b₂ q| < 4 * ε₂ → ∀ v : List Bool, v.length < e.length + 4 → y ∉ closedGap v) ∧\n"
 f"{t}   (∀ q, (K q).Nonempty → thickening r (K q) ⊆ U q) ∧\n"
 f"{t}   (∀ x, (∀ q, (K q).Nonempty → x ∉ thickening r (K q)) → θ₂ x = θ₁ x) ∧\n"
 f"{t}   (∀ x, (∀ i₀ : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i₀)) → θ₂ x = θ₁ x) ∧\n"
 f"{t}   (∀ x, |θ₂ x - θ₁ x| ≤ ε₀))")

OPEN = '''noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedRelevel

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
'''
OPEN_BASE = '''open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)
'''
HELPERS = '''
/-- `eligible(v₀)`: the EXACT existing first-port split premise. -/
abbrev eligible {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (v₀ : Desc T D w 0) : Prop :=
  Poincare4D.ActualTypeIIRamifiedHatch.phaseBudget (T.children (D + 1) v₀.val).2 < 1 ∨ T.kinkCount (D + 1) w ≤ 9

/-- The refined depth-one labels: coarse label and branch tag, with `true` only for an eligible first port. -/
def Refined (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Type :=
  {j : (Bool × Desc T D w 1) × Bool // j.2 = false ∨ eligible (par T D w 0 j.1.2)}

/-- The exact first disk `G_b(B₂)` of the first port `v₀` in the hatch `h`. -/
def firstDisk {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (h : Bool) (v₀ : Desc T D w 0) (b : Bool) :
    Set (ℝ × ℝ) :=
  Set.range (fun ξ : Metric.closedBall (0 : ℂ) 2 =>
    Poincare4D.ActualTypeIIHatchMeridian.hatchMap h (Poincare4D.ActualTypeIIHatchMeridian.diskUinv
      (Poincare4D.ActualTypeIIHatchMeridian.parentSign T D w) (Poincare4D.ActualTypeIIHatchMeridian.hatchAngle h)
      (Poincare4D.ActualDesignOpenCharts.childA (T.children (D + 1) v₀.val).2 +
        Poincare4D.ActualDesignOpenCharts.childC (n := T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1) •
          Poincare4D.ActualTypeIIHatchMeridian.conjIf
            (T.sign (D + 1) (T.children (D + 1) v₀.val).1 (T.children (D + 1) v₀.val).2 ^^ true)
            ((if b then -Poincare4D.BingShrinking.Whitehead.lq else Poincare4D.BingShrinking.Whitehead.lq) +
              (Poincare4D.BingShrinking.Whitehead.wtr : ℂ) * ξ))))

/-- `K(q)`: the refined piece, or the whole original depth-one piece for an unsplit port. -/
def refinedK {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (L : ℝ) (q : Refined T D w) : Set (ℝ × ℝ) :=
  if eligible (par T D w 0 q.1.1.2) then descPiece T D w L 1 q.1.1 ∩ firstDisk q.1.1.1 (par T D w 0 q.1.1.2) q.1.2
  else descPiece T D w L 1 q.1.1

/-- `U(q)`: its open support room. -/
def refinedU {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (L : ℝ) (q : Refined T D w) : Set (ℝ × ℝ) :=
  if eligible (par T D w 0 q.1.1.2) then interior (firstDisk q.1.1.1 (par T D w 0 q.1.1.2) q.1.2)
  else interior (descPiece T D w L 0 (q.1.1.1, par T D w 0 q.1.1.2))
'''
DOC_COMMON = '''Codex root dispatched this successor (`integration cbee9e54a`, `CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL/TASK.md`).
The ENTIRE accepted `relevelBaseTarget` is kept verbatim: every input and output, ONE first-height tuple
`W, κ, θ₁, a, δ, J, Fdisk, E, ε₀`. Inside the SAME `∃ ε₀`, after its margin clauses, the refined depth-one branch is
appended.
- **Labels.** `Refined` is the coarse label `(h, u)` with a branch tag. The tag `true` is allowed only for an
  eligible first port: `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`, EXACTLY the existing premise. Every other
  port is an unsplit label carrying its whole original piece.
- **Geometry.** The actual pieces `K(q)` and open rooms `U(q)` satisfy:
  - every `K(q)` is compact, and distinct labels have disjoint pieces;
  - every `U(q)` is open, `K ⊆ U`, and `U` lies in the interior of the old parent piece;
  - each coarse original depth-one piece is exactly the union of its refined pieces.
- **The actual continuous second height `θ₂`.** It has:
  - injective Cantor exits `b₂`, each within `ε₀` of the parent value of the SAME `a`;
  - `θ₂ = b₂` on each piece, the `8 ε₂` separation and the gap margin at depth `e.length + 4`;
  - support in thickenings of the nonempty pieces, which lie inside the rooms;
  - `θ₂ = θ₁` off those thickenings and off the old depth-zero interiors, and `|θ₂ − θ₁| ≤ ε₀`.

Not claimed:
- any flatness of `θ₂`, all-depth indexing, a limit, survival, contraction or singletons;
- hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
-/
'''
DOC1 = ('import TypeIIRelevelStepTarget\nimport TypeIIRamifiedHatchTarget\n\n/-!\n'
  '# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: frozen raw target (root cbee9e54a)\n\n' + DOC_COMMON + '\n')
DOC2 = ('import TypeIIRelevelStepTarget\nimport TypeIIRamifiedHatchTarget\n\n/-!\n'
  '# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: frozen complete full literal (root cbee9e54a)\n\n'
  'The base portion is copied verbatim from the accepted `relevelFullLiteralTarget`, with `StageInv` expanded into its\n'
  'six fields. The refined tail expands every owned helper as a literal local `let`: `eligible` with `phaseBudget`,\n'
  '`Refined`, `firstDisk`, `refinedK`, `refinedU`, and the predecessors\' `hatchMap`, `diskUinv`, `parentSign`,\n'
  '`hatchAngle` and `conjIf`.\n\n' + DOC_COMMON + '\n')
src = os.path.join(ROOT, 'source')
open(os.path.join(src, 'TypeIIRefinedDepthOneRelevelTarget.lean'), 'w').write(
    DOC1 + OPEN + HELPERS + '\n' + OPEN_BASE +
    '\n/-- **The SAME base tuple with the refined depth-one labels and the actual scalar relevel.** -/\n'
    'def originalRefinedDepthOneRelevelTarget : Prop :=' + base + TAIL_RAW +
    '\n\nend Poincare4D.ActualTypeIIRefinedRelevel\n')
open(os.path.join(src, 'TypeIIRefinedDepthOneRelevelFullLiteralTarget.lean'), 'w').write(
    DOC2 + OPEN + OPEN_BASE +
    '\n/-- **The complete literal** of the refined depth-one relevel. -/\n'
    'def originalRefinedDepthOneRelevelFullLiteralTarget : Prop :=' + lbase + TAIL_LIT +
    '\n\nend Poincare4D.ActualTypeIIRefinedRelevel\n')
print('ok')
