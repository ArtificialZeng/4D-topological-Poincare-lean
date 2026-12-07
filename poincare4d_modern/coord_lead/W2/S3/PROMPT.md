# Task W2-S3 — close the Step 3 obligation

Read `coord_lead/RULES.md` first and follow it exactly.

## Target (exact)
File `Poincare4DModern/Accept/S3.lean`:

```
theorem Poincare4DModern.Accept.step3_closed : Poincare4DModern.Outer.BKKPR20Step3Obligation5D
```

Defined in the frozen file `Outer/BKKPR20_ActiveEndToEndBridge5D.lean` (lines 185–246): from Step 2 data `A` produce
updated data `A'` (after finger moves) such that for every choice of the diagonal intersection points there are an
index type `χ` of excess pairs and, at EVERY DET scale `δ_det`, a proper control function `r` on the middle level, a
`SmoothOuterCollarSystem`, two `AnnularSphereCollarDualSystem`s (small and big collars), control-diameter bounds,
controlled filling of every loop of the middle level by a disc, spin compatibility of the Whitney collars, and the
builder of `DoubleTubedCliffordNeckFamily` from disc and sphere data.

## Mathematics
BKKPR Ch. 20 Step 3 / Freedman–Quinn §7.7: finger moves make the complement of the spheres controlled-π₁-null
(geometric duals), excess intersection points are paired by framed Whitney circles with collars, the Clifford-torus
double tubing gives the transverse spheres the disc embedding theorem needs. Needs: the middle level is stably
parallelizable / spin (blockers N4, N6: `IsSmoothStablyParallelizable4D M_mid`), controlled null-homotopies of loops in
the middle level (it is a controlled-simply-connected 4-manifold because the cobordism is a proper h-cobordism over a
contractible base).

## State left by the previous wave (verify, do not trust)
- Compiled: `Outer/BKKPR20_Step3_UnconditionalStep3Bridge5D` (4.2k lines; the name overstates — read its hypotheses),
  `…FingerMoveDuals5D`, `…FingerMoveDualsPart2_5D`, `…HalfComplementLoopFilling5D`, `…UnconditionalGeomData5D`,
  `MiddleLevelLoopFilling5D`, the consumer `exists_annularGeomData_of_step2_collars_and_necks_4d`.
- NO compiled object: `…Step3_EuclideanNeckModel5D`, `…Step3_ImmersedPushoffAndArc5D`,
  `…Step3_MiddleLevelParallelizable5D` (edited 12-05 18:41), `…Step3_SmoothDoubleTubeNullhomotopy5D` (12-05 18:40).
- Audit #3 (`docs/CLAUDE_OPUS_AUDIT3_OUTER_AND_P1A_20261203.md`) found the earlier Step 3 typing false (∀ over all
  Step 2 data without `∃ A′`, a false neck clause, a missing spread hypothesis); the frozen obligation above is the
  repaired form with `∃ A'`. Check that the repairs are complete.
- No theorem concluding `BKKPR20Step3Obligation5D` exists yet.

## Write domain
`Poincare4DModern/Outer/BKKPR20_Step3_*.lean` and `Outer/MiddleLevel*.lean` (the four files without objects may be
repaired in place; others only additively, or new files), `Poincare4DModern/Accept/S3.lean`, `coord_lead/W2/S3/`.

## Order of work
1. Dependency chain from the obligation's hypotheses to each conjunct of its conclusion, each link PROVED / MISSING with
   declaration names; write it into the REPORT early.
2. Attack the typing once (is each conjunct true for the real middle level at every scale? in particular the loop
   filling clause for ALL continuous loops with the stated two-radius bound, and the neck builder's ∀-quantified
   inputs). If false as typed, RULES §7.
3. Get the four unbuilt files to compile; close the MISSING links, largest risk first.
4. Acceptance file; REPORT.
