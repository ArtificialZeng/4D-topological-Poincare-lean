# Task W2-P1B — disc embedding, second pillar: from height-2 gropes to flat framed discs, through the OpenAI tower theorem

Read `coord_lead/RULES.md` first and follow it exactly. You also OWN the interface between the two pillars (see §Interface).

## Target (exact)
File `Poincare4DModern/Accept/P1B.lean`:

```
theorem Poincare4DModern.Accept.p1b_closed : <the type of the argument `hP1B`>
```

where `<the type of the argument hP1B>` is copied verbatim from
`theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 (hP1A …) (hP1B …)` in the frozen file
`Core/TwoScaleProp16Interface4D.lean` (line 1362; the same type is the `hP1B` argument at lines 365–400 of
`Outer/BKKPR20_ActiveEndToEndBridge5D.lean`). In words: at every scale `ε`, for every two-scale DET input `P`, every
Proposition 16.1 output `OG`, and height-2 smooth model gropes `G_W k` with transverse framed spheres `S_W k` inside
pairwise separated neighbourhoods `N₀ k` of small control diameter, there is a
`FlatFramedDiskFamilyOutput r K ι P.boundary ε`.

When `Accept/P1A.lean` (lane W2-P1A) also exists, add `Poincare4DModern/Accept/DET.lean`:

```
theorem Poincare4DModern.Accept.det_closed : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETStatement
```

(use the namespaces as actually declared).

## Direction decided by the lead
Do NOT continue the BKKPR skyscraper route (Ch. 18 tower embedding, Ch. 27–28 design; blockers B3′, E1, Ch. 28 in
`docs/CLAUDE_OPUS_AUDIT2_PILLAR1B_20261203.md`). Replace it by the vendored, machine-checked theorem
`OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk : TowerDiskFilling`:
for an admissible `Tower` in `ℂ × ℂ` with levels `Tower.cappingPattern = [uncapped, uncapped, partiallyCapped,
partiallyCapped]` and any open `U` with `InwardBoundary x.attachingBoundary U` and `x.interiorSupport ⊆ U` there is an
ambient homeomorphism `d` of `ℂ × ℂ` with the tower's boundary germ whose disc `diskMap d` lies in `U`.
The previous wave started the bridge in `vendor/oai_smooth_sphere/OAIBridge/` (`EuclideanCompat` — object stale,
`LocalTowerDiskFilling` — never compiled, `NoncompactPasting` — compiled); its main statement is
`exists_locallyFinite_disjoint_flat_disks_of_towers` (charts `φ i : V i ≃ₜ W i ⊆ ℂ × ℂ` on disjoint, locally finite,
control-small open sets `V i`, an OAI tower in each chart ⇒ a locally finite disjoint family of flat framed discs).
Build log: `vendor/oai_smooth_sphere/logs/`. Build there with
`cd vendor/oai_smooth_sphere && PATH="$PWD/../../../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build OAIBridge.<Module>`.

So the mathematical content you must supply is exactly this:
(a) each neighbourhood of a height-2 capped grope `G_W k` (with its transverse sphere and room inside `N₀ k`) contains
    an open set `V k` with a homeomorphism (from the smooth model: a diffeomorphism) onto an open subset of `ℂ × ℂ`,
    and inside it an admissible OAI `Tower` with `cappingPattern`, whose attaching boundary is the framed boundary of the
    disc `OG.b_W k` and whose interior support stays in the inward domain. Study how OAI itself builds its towers
    (`DiskFillingCriterion.lean` — `exists_tower_family`, `CollaredTower`, `AmbientTowerDomain`;
    `WhitneyDisk/Reduction.lean` — `exists_whitney_neighborhoods` already has `omit [CompactSpace M]`;
    `TowerStage`, `ResolvedStage`, `ExtendStage`) and feed the most upstream OAI construction our data can satisfy —
    do not rebuild what OAI already proves. Decide, with reasons, whether the input should be the model grope
    neighbourhood (grope height raising and caps inside the model, BKKPR Ch. 17) or an ambient π₁-null domain inside
    `N₀ k` using the transverse spheres;
(b) the passage from the family of local flat discs to `FlatFramedDiskFamilyOutput` (boundary germs, framing, control
    diameter at scale `ε`, disjointness, avoidance of `K` and of the obstacles — read the structure's fields).

## Interface (you own it)
First job, before proving: attack the typing of BOTH `hP1A` and `hP1B` as they stand. The audits recorded defects
(N3, A4′(i): the `δ_out` re-base and the role of `S_W`; `docs/CLAUDE_OPUS_AUDIT3_OUTER_AND_P1A_20261203.md`,
`docs/CLAUDE_OPUS_AUDIT2_PILLAR1B_20261203.md`, `Core/BKKPR26_ParallelDETContract4D.lean`). If the pair is not provable
as typed, or the OAI route needs a different hand-over object than `SmoothModelHeight2Grope4D` + `S_W`, define the
repaired pair `hP1A_v2`, `hP1B_v2` as named `def … : Prop` in a NEW file
`Core/TwoScaleProp16InterfaceV2_4D.lean`, with a compiled proof
`hP1A_v2 → hP1B_v2 → TwoScaleGenuineSmoothCInfDETStatement`, and write the decision at once into
`coord_lead/W2/INTERFACE_NOTES.md` (lane W2-P1A reads it and re-targets). In that case your acceptance target becomes
`p1b_closed : hP1B_v2`. Do this within the first part of your session: the other lane depends on it.

## Write domain
`vendor/oai_smooth_sphere/OAIBridge/*.lean` (not `OAI/`), `Poincare4DModern/Core/OAI*.lean`,
`Poincare4DModern/Core/TwoScaleProp16InterfaceV2_4D.lean`, `Poincare4DModern/Core/BKKPR17_18*`/`BKKPR26_*`/`BKKPR27_28*`
only additively (new files preferred), `Poincare4DModern/Accept/P1B.lean`, `Poincare4DModern/Accept/DET.lean`,
`coord_lead/W2/P1B/`, `coord_lead/W2/INTERFACE_NOTES.md`.
Importing `OAI`/`OAIBridge` modules from `Poincare4DModern` needs the library on the search path; `lakefile.toml` is
frozen during the wave, so compile files that import both sides with the direct command
`LEAN_PATH=<main .lake/build/lib/lean>:<vendor .lake/build/lib/lean>:<stable435 packages' lib dirs> lean -o … -i …`
into `Poincare4DModern/Accept/.direct/` and record the exact command in the REPORT; propose the lakefile change for the
lead to apply when the fleet is idle.
