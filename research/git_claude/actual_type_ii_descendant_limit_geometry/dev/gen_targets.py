#!/usr/bin/env python3
"""Generator for the frozen raw targets of CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY (kept for provenance).
It copies the ENTIRE accepted relevelLimitBaseTarget / relevelLimitFullLiteralTarget bodies verbatim and appends the
nine geometric outputs about the SAME thetaInf at the end of the SAME innermost existential."""
import os
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.dirname(HERE)
PRED=os.path.join(os.path.dirname(ROOT),'actual_type_ii_descendant_relevel_limit','source')
def body(fname, defname):
    t=open(os.path.join(PRED,fname)).read()
    i=t.index(f'def {defname} : Prop :=')+len(f'def {defname} : Prop :=')
    j=t.index('\nend Poincare4D.ActualTypeIIRelevelStep')
    b=t[i:j].rstrip()
    assert b.endswith('θInf p ∉ closedGap v)')
    return b
s='            '
NINE=(" ∧\n"
 f"{s}(∀ p : ℝ × ℝ, |θInf p - (gapCentre e + boxHeight W p)| ≤ κ + 2 * ε₀) ∧\n"
 f"{s}(∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) →\n"
 f"{s}  θInf p = gapCentre e + boxHeight W p) ∧\n"
 f"{s}(∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θInf (r, 0) ≠ θInf (r + 2 * Real.pi, 0)) ∧\n"
 f"{s}(∀ p ∈ truncEdge 2, θInf p = gapCentre e) ∧\n"
 f"{s}(∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θInf p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧\n"
 f"{s}heightLift θInf '' spanDomain ⊆ E.source ∧\n"
 f"{s}(∀ u : Real.Angle, stagePlacement T D w (heightLift θInf (innerCircleMap 2 u)) =\n"
 f"{s}  ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧\n"
 f"{s}Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θInf '' truncDisk 2)) ∧\n"
 f"{s}stagePlacement T D w '' (heightLift θInf '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =\n"
 f"{s}  range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient))")
OPEN='''noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIILimitGeometry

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
DOC1='''import TypeIIRelevelLimitTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY: frozen raw target (root 98701c2f4)

Codex root dispatched this successor (`integration 98701c2f4`, `CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY/TASK.md`).
It concerns the SAME original continuous limit: the actual clasp, the marked rim, the flat disk and the exact box cut.

**`limitGeometryTarget`** is the ENTIRE accepted `relevelLimitBaseTarget`, copied verbatim by `dev/gen_targets.py` with
no field deleted or weakened. At the end of the SAME innermost existential, which carries `θ, b, ε, r, θInf`, nine
assertions are appended about that SAME `θInf` and the SAME `W, κ, θ₁, a, δ, J, Fdisk, E, ε₀`. Write
`L = gapCentre e` and `w₀ = gapHalfWidth e`.
1. `|θInf − (L + boxHeight W)| ≤ κ + 2 ε₀`.
2. `θInf = L + boxHeight W` outside both original hatch interiors.
3. The clasp separation `θInf (r, 0) ≠ θInf (r + 2π, 0)` on `[−1/8, 1/8]`.
4. `θInf = L` on `truncEdge 2`.
5. The closed-gap biconditional on `truncDisk 2`.
6. `heightLift θInf '' spanDomain ⊆ E.source`, for the SAME `E`.
7. The pointwise marked rim `P (heightLift θInf (innerCircleMap 2 u)) = (Fdisk (u, 2), L)`, with the SAME `Fdisk`.
8. `IsFlatTwoCell (P '' (heightLift θInf '' truncDisk 2))`.
9. That SAME disk meets the SAME stage box exactly in the range of the rim of item 7.

Not claimed:
- that `θInf` takes Cantor EXIT values;
- global diameter decay, the shared prefix, and the hairs;
- the mapping cylinder;
- Casson standardness, DET and Poincaré.
-/

'''
DOC2='''import TypeIIRelevelLimitFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY: frozen complete literal contract

**`limitGeometryFullLiteralTarget`** is the accepted `relevelLimitFullLiteralTarget`, copied verbatim. Every
predecessor field, every `StageInv` and every transition clause is already inlined there. It is followed by the same
nine outputs about the SAME `θInf`.
-/

'''
f1=DOC1+OPEN+'''
/-- **The SAME original continuous limit: clasp, marked rim, flat disk and exact box cut.** -/
def limitGeometryTarget : Prop :='''+body('TypeIIRelevelLimitTarget.lean','relevelLimitBaseTarget')+NINE+'''

end Poincare4D.ActualTypeIILimitGeometry
'''
f2=DOC2+OPEN+'''
/-- **The complete literal contract** of the limit geometry. -/
def limitGeometryFullLiteralTarget : Prop :='''+body('TypeIIRelevelLimitFullLiteralTarget.lean','relevelLimitFullLiteralTarget')+NINE+'''

end Poincare4D.ActualTypeIILimitGeometry
'''
open(os.path.join(ROOT,'source','TypeIILimitGeometryTarget.lean'),'w').write(f1)
open(os.path.join(ROOT,'source','TypeIILimitGeometryFullLiteralTarget.lean'),'w').write(f2)
print('ok',len(f1),len(f2))
