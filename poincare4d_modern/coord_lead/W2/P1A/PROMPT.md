# Task W2-P1A — disc embedding, first pillar: from immersed discs with dual spheres to height-2 gropes (BKKPR Ch. 15–16, controlled)

Read `coord_lead/RULES.md` first and follow it exactly. Read `coord_lead/W2/INTERFACE_NOTES.md` at start and again every
time you finish a milestone: lane W2-P1B owns the interface between the pillars and may publish a repaired statement
`hP1A_v2` there; from that moment `hP1A_v2` is your target.

## Target (exact)
File `Poincare4DModern/Accept/P1A.lean`:

```
theorem Poincare4DModern.Accept.p1a_closed : <the type of the argument `hP1A`>
```

copied verbatim from `theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 (hP1A …) (hP1B …)` in the
frozen file `Core/TwoScaleProp16Interface4D.lean` (line 1362; the same type is the `hP1A` argument at lines 334–364 of
`Outer/BKKPR20_ActiveEndToEndBridge5D.lean`) — or `hP1A_v2` once published. In words: for every filling scale `η_fill`
there is a geometric scale `δ_geom` such that every two-scale genuine smooth DET input
`P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι` (immersed framed discs with algebraically dual spheres, locally
finite, controlled) has a Proposition 16.1 output `OG` together with pairwise separated control-small neighbourhoods
`N₀ k`, height-2 smooth model gropes `G_W k` on the discs `OG.b_W k` and transverse framed spheres `S_W k`, with the
listed disjointness and containment clauses.

## Mathematics
BKKPR Ch. 15 (Lemma 15.3: geometric duals from algebraic duals by Casson moves / tubing, controlled), Ch. 16
(Proposition 16.1: discs with geometric duals → capped surfaces → height-2 capped gropes with transverse spheres;
Proposition 16.2), in the controlled, locally finite setting of Freedman–Quinn Ch. 5. Everything smooth.

## State left by the previous wave (verify, do not trust)
- Compiled: stages 1–2 of five in `Core/BKKPR15_16*` and related (`TwoScaleProp16_1Output`, `Prop16_2Gropes4D`, …).
- NO compiled object: `Core/BKKPR15_16Stage3SphereAndArcs4D.lean`, `Core/BKKPR15_16Stage3TwoScaleMove4D.lean`,
  `Core/BKKPR15_16Stage4MeridianClosure4D.lean`, `Core/BKKPR17_18PushOffApply4D.lean`.
- Audit #3 (`docs/CLAUDE_OPUS_AUDIT3_OUTER_AND_P1A_20261203.md`): the global Stage 3 (even/odd iteration over the
  locally finite family) is missing; a scale bug at `δ_out` in `hP1A`; `Core/BKKPR26_ParallelDETContract4D.lean`
  (N3, A4′(i)); B6 (Whitehead-double linking ±2 needs a meridional untwist).
- No theorem concluding the `hP1A` type exists.

## Write domain
`Poincare4DModern/Core/BKKPR15_16*.lean`, `Core/Prop16*.lean`, `Core/TwoScaleProp16_1*.lean` (the files without objects
may be repaired in place; others only additively, or new files; never the two frozen interface files),
`Poincare4DModern/Accept/P1A.lean`, `coord_lead/W2/P1A/`.

## Order of work
1. Dependency chain from `TwoScaleGenuineSmoothCInfDETInput` to each clause of the `hP1A` conclusion, each link
   PROVED / MISSING with declaration names; write it into the REPORT early.
2. Get the unbuilt Stage 3/4 files to compile; close the global Stage 3 iteration; then the grope and transverse
   sphere clauses.
3. If you find a clause of `hP1A` false as typed, report it to `coord_lead/W2/INTERFACE_NOTES.md` immediately with the
   argument (RULES §7) so that lane W2-P1B repairs the interface; keep proving the clauses that are not in doubt.
4. Acceptance file; REPORT.
