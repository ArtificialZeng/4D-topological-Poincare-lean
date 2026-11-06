#!/usr/bin/env python3
"""Generator for the frozen raw targets of CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT (kept for provenance).

It copies the ENTIRE accepted limitGeometryTarget / limitGeometryFullLiteralTarget bodies verbatim, with one change
required by root's TASK: the outer input tolerance is renamed from `ε` to `η` (distinct from the inner sequence `ε`).
That input occurs exactly once, in `W < gapHalfWidth e + ε`. The ten spatial / EXIT outputs about the SAME `θInf` are
then appended at the end of the SAME innermost existential. In the raw target they use root's `let` abbreviations; in
the full literal every abbreviation is expanded by hand.
"""
import os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
PRED = os.path.join(os.path.dirname(ROOT), 'actual_type_ii_descendant_limit_geometry', 'source')
HEAD_OLD = '∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (ε : ℝ), 0 < ε →'
HEAD_NEW = '∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (η : ℝ), 0 < η →'
TOL_OLD = 'gapHalfWidth e < W ∧ W < gapHalfWidth e + ε ∧'
TOL_NEW = 'gapHalfWidth e < W ∧ W < gapHalfWidth e + η ∧'
LAST = "range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient))"


def body(fname, defname):
    t = open(os.path.join(PRED, fname)).read()
    i = t.index(f'def {defname} : Prop :=') + len(f'def {defname} : Prop :=')
    j = t.index('\nend Poincare4D.ActualTypeIILimitGeometry')
    b = t[i:j].rstrip()
    assert b.endswith(LAST)
    assert b.count(HEAD_OLD) == 1 and b.count(TOL_OLD) == 1
    b = b.replace(HEAD_OLD, HEAD_NEW).replace(TOL_OLD, TOL_NEW)
    # the input tolerance occurs nowhere else: every other `ε` is the inner sequence (or `ε₀`)
    head, rest = b.split(TOL_NEW)
    assert 'ε' not in head.replace(HEAD_NEW, '')
    pre_seq = rest.split('(ε r : ℕ → ℝ)')[0]
    assert all(pre_seq[k + 1] == '₀' for k in range(len(pre_seq)) if pre_seq[k] == 'ε'), 'unexpected ε before sequence'
    return b


s = '            '
RAW_TEN = (" ∧\n"
 f"{s}(let L := gapCentre e\n"
 f"{s} let point := fun p : ℝ × ℝ => stagePlacement T D w (heightLift θInf p)\n"
 f"{s} let spatial := fun x : Ambient => (x.1, x.2.2)\n"
 f"{s} let Piece := fun (j : ℕ) (i : Bool × Desc T D w j) => descPiece T D w L j i\n"
 f"{s} let Tube := fun (j : ℕ) (v : Desc T D w j) => tubeOf T (D + 1 + (j + 1)) v.val\n"
 f"{s} let Γ : Set (ℝ × ℝ) := ⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, Piece j i\n"
 f"{s} let DiskInf : Set Ambient := stagePlacement T D w '' (heightLift θInf '' truncDisk 2)\n"
 f"{s} (∀ p ∈ truncDisk 2, (point p).2.1 = θInf p ∧\n"
 f"{s}   spatial (point p) = sourceRead T D w L p ∧ θInf p ∈ Ioo (0 : ℝ) 1) ∧\n"
 f"{s} (∀ (j : ℕ) (v : Desc T D w j) (p : ℝ × ℝ), p ∈ truncDisk 2 →\n"
 f"{s}   (spatial (point p) ∈ Tube j v ↔ ∃ h : Bool, p ∈ Piece j (h, v))) ∧\n"
 f"{s} (∀ (j : ℕ) (v : Desc T D w j) (e' : List Bool), e'.length < e.length + j + 3 →\n"
 f"{s}   Disjoint DiskInf (stageBox T (D + 1 + j) v.val (gapCentre e') (gapHalfWidth e'))) ∧\n"
 f"{s} IsCompact Γ ∧ Γ ⊆ truncDisk 2 ∧\n"
 f"{s} (∀ p ∈ truncDisk 2, (p ∈ Γ ↔ ∀ j : ℕ, ∃ v : Desc T D w j, spatial (point p) ∈ Tube j v)) ∧\n"
 f"{s} (∀ p ∈ Γ, θInf p ∈ cantorExitLevels) ∧\n"
 f"{s} (∀ p ∈ Γ, ∃! i : (j : ℕ) → Bool × Desc T D w j,\n"
 f"{s}   (∀ j, p ∈ Piece j (i j)) ∧ (∀ j, i j = ((i (j + 1)).1, par T D w j (i (j + 1)).2))) ∧\n"
 f"{s} (∀ (j : ℕ) (i i' : Bool × Desc T D w j) (p p' : ℝ × ℝ),\n"
 f"{s}   p ∈ Piece j i → p' ∈ Piece j i' → i ≠ i' → 4 * ε j ≤ |θInf p - θInf p'|) ∧\n"
 f"{s} (∀ p ∈ Γ, ∀ p' ∈ Γ, θInf p = θInf p' ↔\n"
 f"{s}   ∀ j : ℕ, ∃ i : Bool × Desc T D w j, p ∈ Piece j i ∧ p' ∈ Piece j i))")

PT = "stagePlacement T D w (heightLift θInf p)"
SP = f"(({PT}).1, ({PT}).2.2)"
PC = "descPiece T D w (gapCentre e)"
GAMMA = f"(⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, {PC} j i)"
LIT_TEN = (" ∧\n"
 f"{s}(∀ p ∈ truncDisk 2, ({PT}).2.1 = θInf p ∧\n"
 f"{s}  {SP} = sourceRead T D w (gapCentre e) p ∧ θInf p ∈ Ioo (0 : ℝ) 1) ∧\n"
 f"{s}(∀ (j : ℕ) (v : Desc T D w j) (p : ℝ × ℝ), p ∈ truncDisk 2 →\n"
 f"{s}  ({SP} ∈ tubeOf T (D + 1 + (j + 1)) v.val ↔ ∃ h : Bool, p ∈ {PC} j (h, v))) ∧\n"
 f"{s}(∀ (j : ℕ) (v : Desc T D w j) (e' : List Bool), e'.length < e.length + j + 3 →\n"
 f"{s}  Disjoint (stagePlacement T D w '' (heightLift θInf '' truncDisk 2))\n"
 f"{s}    (stageBox T (D + 1 + j) v.val (gapCentre e') (gapHalfWidth e'))) ∧\n"
 f"{s}IsCompact {GAMMA} ∧ {GAMMA} ⊆ truncDisk 2 ∧\n"
 f"{s}(∀ p ∈ truncDisk 2, (p ∈ {GAMMA} ↔\n"
 f"{s}  ∀ j : ℕ, ∃ v : Desc T D w j, {SP} ∈ tubeOf T (D + 1 + (j + 1)) v.val)) ∧\n"
 f"{s}(∀ p ∈ {GAMMA}, θInf p ∈ cantorExitLevels) ∧\n"
 f"{s}(∀ p ∈ {GAMMA}, ∃! i : (j : ℕ) → Bool × Desc T D w j,\n"
 f"{s}  (∀ j, p ∈ {PC} j (i j)) ∧ (∀ j, i j = ((i (j + 1)).1, par T D w j (i (j + 1)).2))) ∧\n"
 f"{s}(∀ (j : ℕ) (i i' : Bool × Desc T D w j) (p p' : ℝ × ℝ),\n"
 f"{s}  p ∈ {PC} j i → p' ∈ {PC} j i' → i ≠ i' → 4 * ε j ≤ |θInf p - θInf p'|) ∧\n"
 f"{s}(∀ p ∈ {GAMMA}, ∀ p' ∈ {GAMMA}, θInf p = θInf p' ↔\n"
 f"{s}  ∀ j : ℕ, ∃ i : Bool × Desc T D w j, p ∈ {PC} j i ∧ p' ∈ {PC} j i)")

OPEN = '''noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISameLimitSpatialExit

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
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)
'''
COMMON_DOC = '''Codex root dispatched this successor (`integration 2d35fecdf`, `CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT/TASK.md`).
It concerns the physical descendant trace and the Cantor EXIT of the SAME limit disk.

The ENTIRE accepted limit-geometry body is copied verbatim by `dev/gen_targets.py`. No field is deleted or weakened.
The one change is root's required renaming of the outer input tolerance from `ε` to `η`, which occurs only in
`W < gapHalfWidth e + η`, so that it is distinct from the inner sequence `ε`. At the end of the SAME innermost
existential (`θ, b, ε, r, θInf`), ten outputs about that SAME `θInf` are appended:
1. the physical point read: height `θInf p`, spatial part `sourceRead`, and `θInf p ∈ (0, 1)`;
2. the all-depth spatial trace biconditional;
3. avoidance of every deep stage box with gap word length `< e.length + j + 3`;
4. compactness of the persistent set `Γ = ⋂ j, ⋃ i, descPiece j i`, and `Γ ⊆ truncDisk 2`;
5. exact persistence: `p ∈ Γ` iff the point lies in some descendant tube at every depth;
6. Cantor EXIT of `θInf` on `Γ`;
7. a unique coherent label sequence for every point of `Γ`;
8. the separation `4 ε j ≤ |θInf p − θInf p'|` for different depth-`j` labels;
9. the exact height-fiber law on `Γ`.

Not claimed:
- the radial-design shared-prefix identification;
- source-branch singleton or diameter control;
- the hairs, the mapping cylinder and Lemma 8.1;
- Casson standardness, DET and Poincaré.
-/
'''
DOC1 = '''import TypeIILimitGeometryTarget

/-!
# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: frozen raw target (root 2d35fecdf)

''' + COMMON_DOC + '''
'''
DOC2 = '''import TypeIILimitGeometryFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: frozen complete full literal (root 2d35fecdf)

This is the accepted `limitGeometryFullLiteralTarget` (every predecessor field, `StageInv` and transition clause
inlined), with the same input renaming. The ten new outputs are appended with every `let` abbreviation of the raw
target expanded by hand.

''' + COMMON_DOC + '''
'''
raw = body('TypeIILimitGeometryTarget.lean', 'limitGeometryTarget')
lit = body('TypeIILimitGeometryFullLiteralTarget.lean', 'limitGeometryFullLiteralTarget')
src = os.path.join(ROOT, 'source')
open(os.path.join(src, 'TypeIISpatialExitTarget.lean'), 'w').write(
    DOC1 + OPEN + '\n/-- **The SAME limit disk: physical descendant trace and Cantor EXIT.** -/\n'
    'def originalSameLimitSpatialTraceTarget : Prop :=' + raw + RAW_TEN + '\n\nend Poincare4D.ActualTypeIISameLimitSpatialExit\n')
open(os.path.join(src, 'TypeIISpatialExitFullLiteralTarget.lean'), 'w').write(
    DOC2 + OPEN + '\n/-- **The complete literal contract** of the same-limit spatial trace and EXIT. -/\n'
    'def originalSameLimitSpatialTraceFullLiteralTarget : Prop :=' + lit + LIT_TEN +
    '\n\nend Poincare4D.ActualTypeIISameLimitSpatialExit\n')
print('ok')
