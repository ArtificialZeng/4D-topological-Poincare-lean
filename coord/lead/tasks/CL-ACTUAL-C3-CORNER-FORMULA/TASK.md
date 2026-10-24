# CL-ACTUAL-C3-CORNER-FORMULA

Owner: existing Claude-Q session, /Users/zeng/Lean4D-worktrees/claude-q, agent/claude-q.
Exclusive NEW scope research/git_claude/actual_c3_corner_formula/.
Predecessor child-core native germs proof2c2d671b8/handoffa09ddf691 is author verified and immediately usable. Root owns actual_original_c3_transverse_assembly quotient disk native chart (freeze9f96c67bd, Main001 actually exit0); do not duplicate it.

## Consumer and issue

Freedman1982 pp385,388 C3 is the original core with its cylinder; Lemma4.2 requires an immersed surface. Child INTERIOR is now supplied, but the literal clipped SDR and piecewise polar boundary may have a corner at radial parameter r=1/8. We must compute this before falsely requesting global C∞ regularity of that exact parametrization. A corner in OUR literal model is not a defect in Freedman's theorem; rounding/isotopy may be the needed producer. Do not read the whole project or launch another model.

## Stage1: exact raw theorem, freeze and prove

Use the existing original `radialSource`, not a replacement parameter. Define a physical pair ONLY to name the following explicit formula:

```
cornerRadii (t,r) =
 ((1-t)/8+(1+t)*max (1/8-r) 0,
  (1-t)/8+(1+t)*max (r-1/8) 0)
```

Elaborate and freeze (notation-only changes logged):
```lean
∀ (T : LevelTree) (w : Vertex T 2),
  T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false →
  ∀ (t : I) (r : ℝ), 0<r → r<1/4 →
  ∃ p : GlobalSelfPlumbing.LocalPatch
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
    thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
      blockIn T 1 (T.children 1 w).1
        (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1)
          (T.children 1 w).2 p) ∧
    KinkyPlumbing.closedRealization
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (by norm_num : normalRadius ≤ portRadius) p =
      ((cornerRadii ((t:ℝ),r)).1 • ((crossingAngles false).1 : ℂ),
       (cornerRadii ((t:ℝ),r)).2 • ((crossingAngles false).2 : ℂ))
```
This must include r=1/8 and both sides, every original T,w with this sign, and the SAME original quotient track. No smoothness/coordinate/readout premise. First verify algebra and original positive arc convention; if this formula is wrong, report exact contradiction before changing substantive target.

## Stage2: diagnosis from the actual formula

After Stage1, prove in Lean one-sided derivatives (or a precise not-DifferentiableAt statement at r=1/8) for the displayed physical curve at t=1/8. Distinguish this from native non-differentiability of the original map: the latter additionally needs the SAME open native ambient chart/readout. If cheaply available, prove that bridge; otherwise report its exact missing type, do not overclaim. Do NOT infer absence of any smooth reparametrization, immersion or relative rounding merely from a corner of these parameters. Do not start a general smoothing library in this packet.

## Narrow reuse

Root /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/source/ThirdCoreRadialSource.lean and ThirdCoreRadialFormula.lean. Current formula covers r>1/8 and both signs. Positive sign false should permit original localTime membership on the whole 0<r<1/4 and direct polarMap via both max branches. Root explicit_periodic_tube_margin_trial source-mirror BoundaryPeriodicLocal.lean has positiveBaseHomeomorph/localCoordinates/polarMap. LocalPlumbingRetraction coefficient is min/max, C=2; source the actual homotopy and original_attach bridge, not only a fresh formula.

## Delivery

Actual435 freeze+commit, implementation, exact raw consumer, all-owned/private/generated std3 and transitive safety, source-bound final receipts, REPORT/HANDOFF with SHA and honest gap. No sorry/new axioms/unsafe. No push, global settings/account/provider changes or overlapping worker. Author compiled candidates usable immediately. If Stage1 closes, proceed Stage2 without waiting for ordinary review. Root will independently assess the next original consumer.
