# Task W2-S2 — close the Step 2 obligation

Read `coord_lead/RULES.md` first and follow it exactly.

## Target (exact)
File `Poincare4DModern/Accept/S2.lean`:

```
theorem Poincare4DModern.Accept.step2_closed : Poincare4DModern.Outer.BKKPR20Step2Obligation5D
```

Defined in the frozen file `Outer/BKKPR20_ActiveEndToEndBridge5D.lean` (structure `BKKPR20Step2Data5D` lines 98–153,
obligation lines 163–179): from `S : BoundedSpreadPure23Data5D …`, its `BoundedSpreadCobordismPackage5D`, `δ_in ≤ 1/8`
and the tracked bottom homotopy, for every orientation of the middle level `{w // S.F_self w.1 = 5/2}` produce
`Nonempty (BKKPR20Step2Data5D hU S.Wctrl orient)`: a regular 2/3-handle cobordism `R` with reindexing, slab control,
annular framed belt and attaching spheres realizing the tubes of `R`, finiteness and transversality of intersections,
and the geometric Kronecker condition `annularAlgInter orient (belt i) (att j) = if perm i = j then 1 else 0`.

## Mathematics
BKKPR Ch. 20 Step 2 / Freedman–Quinn §7.5–7.6: the controlled algebra (`controlled_unimodular_reduction`, proved in
`Outer/`) turns the intersection matrix of belt and attaching spheres into the identity up to a permutation; the
geometric realization is by handle slides of 3-handles over 3-handles (framed neck slides of attaching 2-spheres in the
middle level), done in locally finite, controlled batches.

## State left by the previous wave (verify, do not trust)
- Reported as the obligation closest to sealed (blocker N11). Files `Outer/BKKPR20_Step2_*`:
  `FramedNeckSlidePart1_4D` and `Part2_4D` compiled; `FramedNeckSlide4D.lean` (edited 12-05 18:05) and
  `FramedNeckSlidePart3_4D.lean` have NO compiled object; `ReindexCobordism5D` compiled.
- The plan recorded in `docs/CHECKPOINT_20261203.md`: compile Parts 1–3 (exporting `hi_r₀`, `hiBelt3`), prove
  multi-slide and strided-rounds pasting and the geometric identity `U₂SV₃ = δ`, then assemble
  `Nonempty (BKKPR20Step2Data5D …)`. No theorem concluding `BKKPR20Step2Obligation5D` or
  `Nonempty (BKKPR20Step2Data5D …)` exists yet.

## Write domain
`Poincare4DModern/Outer/BKKPR20_Step2_*.lean` (the two files without objects may be repaired in place; others only
additively, or new files), `Poincare4DModern/Accept/S2.lean`, `coord_lead/W2/S2/`.

## Order of work
1. Get the two unbuilt files to compile (or replace them by new files and say so).
2. Dependency chain from the hypotheses of the obligation to each field of `BKKPR20Step2Data5D`, each link
   PROVED / MISSING with declaration names; write it into the REPORT early.
3. Attack the typing once: can every field be realized for the real slid cobordism (in particular `hloTube_eq`,
   `hhiTube_eq` with the scaling constants, `bot_eq`, and the Kronecker condition with the SAME `R` after slides)?
   If something is false as typed, RULES §7.
4. Close the MISSING links; acceptance file; REPORT.
