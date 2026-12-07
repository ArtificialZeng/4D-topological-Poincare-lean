# Frontier #3 v5 — canonical receiver (Codex #2, 2026-12-06)

**STATUS: OPEN / NOT ACCEPTED.** The target is now the authorized canonical
receiver `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon`,
not the old unrestricted v4 receiver. The canonical-lift obstruction
in the historical report is discharged at the *interface* level by the
additional supplied `SwarmCliffordModelLiftEq` witness. It does not
discharge the required geometric constructions.

The requested acceptance file
`Poincare4DModern/Accept/Swarm_P1A_Torus.lean` remains intentionally
absent. No unconditional theorem of the canonical receiver type has
been established. Do not count this report or the conditional
assembly theorem as closure of Frontier #3.

## 1. New kernel-checked progress

The first shell command verified all 19 hot SwarmTorus source/object
pairs, including V4Canon, AmbientCharts and Stage2Caps. Four new
SwarmTorus modules were added; all 23 source/object pairs are now
present and the new modules have clean single-target builds.

### Stage 2 genuine normal-offset signs and pairings

`BKKPR15_16Stage4_SwarmTorusStage2Signs4D.lean`

- `swarm_small_normal_pair_sign_localization`: a closed full-handle
  coincidence relation with transverse zero-normal points admits a
  positive normal threshold; below it every coincidence has the exact
  genuine integer transverse sign of an old zero-normal coincidence.
- `swarm_v4_simultaneous_cap_offset_signs`: simultaneous positive,
  per-label thresholds on the whole locally finite family, including
  the off-diagonal single-parent-cap case.

`BKKPR15_16Stage4_SwarmTorusStage2Pairing4D.lean`

- `swarm_distinct_disc_parallelOffset_signs_close` and
  `swarm_self_disc_parallelOffset_signs_close`: for any specified
  positive preimage tolerance τ, sufficiently small independent normal
  offsets have a literal sign-preserving bijection of ordered
  coincidence sets, with every transported pair at distance < τ from
  its original pair. The proofs use local transverse stability,
  mutually disjoint finite boxes, and compact exclusion of any extra
  coincidences. The self case also excludes the full-handle diagonal.
  The private compactness lemmas and adapted local-box proof derive
  from BKKPR17_18ParallelDiscSigns4D (source unchanged).
- `swarm_distinct_disc_parallelOffset_signs`: corollary without an
  explicit preimage tolerance.
- `SwarmFiniteOppositePairing.transport`: exact transfer of the
  finite, fixed-point-free, opposite-sign involution via a bijection.
- `swarm_v4_pair_offset_pairing`,
  `swarm_v4_simultaneous_offset_pairing`, and
  `swarm_v4_simultaneous_parallel_subcap_pairing`: transfer of those
  signed pairings to the **actual** parallel subcaps, simultaneously
  across the locally finite family. On central intersections the
  base reparametrization has the identity germ; normal reflection
  and width do not change the actual core sign. This handles distinct
  original caps, different offsets of the same original cap, and
  self-double-points at equal offsets.

### Stage 2 controlled filling transfer, not merely algebraic signs

`BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D.lean`

- `swarm_glue_disc_and_boundary_homotopy`: actual continuous radial
  gluing of an inner disc and an annular homotopy, with exact boundary
  agreement; adapted from the private proof in
  BKKPR20_Step34_CliffordDualsAndDET5D.
- `swarm_controlled_fill_stable_under_close_loops`: a filling in
  the complement of a closed obstacle, small at the 3-link chain
  scale, persists at the desired diameter under sufficiently small
  uniform loop perturbations. The original filling and homotopy
  lie in a single controlled compact neighborhood.
- `swarm_segment_slice_uniform`,
  `swarm_whitneySegLoop_slice_uniform` and
  `swarm_offset_filled_pairing_of_close_correspondence`: the
  quantitative close correspondence transfers the actual filling of
  every paired straight-segment Whitney loop, without assuming the
  new loops equal the old ones.
- `swarm_v4_pair_offset_filled`,
  `swarm_v4_simultaneous_offset_filled`, and
  `swarm_v4_simultaneous_parallel_subcap_filled`: actual finite
  signed involutions and controlled continuous Whitney-loop fillings
  in the complement of the original **closed** `Qv.Q.bodyObstacle_v4`
  for sufficiently small offsets and the actual parallel subcaps.
  Central affine segments remain in the central half-disc so the
  base reparametrization leaves their whole loops exactly unchanged.
  No uniform-in-all-labels positive infimum is used.
- `swarm_v4_twoRound_loopFill_budget`,
  `swarm_v4_twoRound_filled_cap_thresholds`: this applies at the
  canonical receiver's actual input
  `stage4TwoRoundEta_v4 η_fill` and output
  `stage4LoopFillRadius_A3 η_fill`.
  This closes the **signed pairing and old-body-complement filling
  transport** part of the Stage 2 cap obligation. The proof does
  NOT claim that the filling discs avoid future new grope bodies
  or provide already constructed smooth Stage 2 surgery charts.

### Fresh dual, actual normalization, and global closed obstacles

`BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D.lean`

- `Stage1PuncturedTubing.swarm_normalization` exposes the actual
  constructor-selected smooth disk normalization and its pointwise
  full product formula.
- `Stage1PuncturedTubing.swarm_normalized_patch_room` selects a
  positive patch-radius bound in those normalized coordinates,
  with strict puncture and unit-disc clearance and original-coordinate
  neighborhood control.
- `P1ASeparatedBaseFamilies_piece.swarm_private_hit_thin_germ`
  derives the exact constant normal thinning formula at the private
  retained hit, using the band's actual threshold.
- `swarm_reflected_hit_transverse_local`,
  `swarm_v4_exists_private_hit_germ`: from Qv and the required
  canonical lift, the actual regular contraction sphere has a
  `SwarmGermStraighteningData` witness in *any* open neighborhood
  of its private hit. The reflected-sphere coordinate transversality
  is transferred to the actual local hemisphere chart by the chain
  rule. The Whitney chart is regular only on the established open
  neighborhood, not assumed injective or regular everywhere.
- `swarm_final_gropes_lf`,
  `swarm_final_grope_closed_obstacles`: for selected actual stages
  and `Prop16_2GropePieceControl`, the family is locally finite by
  proper-radius proximity to the original Whitney family. Each
  body is closed, and `swarmFreshExterior` (old obstacle, every full
  outer collar, all top caps and all foreign bodies) is closed.
- `swarm_v4_freshDual_of_selected_germs`: complete construction of
  the literal `P1AStage4FreshDualData Qv.Q.toOG_twoRound G` from
  the selected tori, upper attachments, piece control, and the
  **explicit** remaining geometry `hGeom`. From the contraction
  germ it chooses the actual normalized positive patch radius,
  uses `exists_product_meridian_from_germ`, and invokes
  `P1AStage4FreshDualData.ofGeneralProductMeridians` to derive the
  singleton hit, unique preimage, transverse sign, higher-stage
  clearance, all exterior fields and joint carrier control.
  **This theorem is conditional on hGeom, not a proof of the
  canonical receiver.**

## 2. Exact remaining geometric obligations

1. **Stage 1 neck insertion.** The canonical parallel torus endpoint
   charts, their disjoint neighborhoods, and the retained separated
   bases are available. The Euclidean matched-neck lemma is gated.
   Still missing: construct the actual simultaneous controlled
   ambient guide/neck charts from *each* chosen Whitney puncture
   to the corresponding parallel torus puncture. Prove full
   `P1ATorusChartPieces_piece.hseam_glue`,
   `hbase_inter_torus`, `hseam_open`, cross-index body separation,
   collar clearance and control diameter. Endpoint charts alone
   cannot serve as attached tori; the full-handle local filling
   shortcut still has the formal applicability obstruction below.
2. **Stage 2 geometric surgery.** The new filled-pairing theorem
   removes the previously remaining algebraic-sign and controlled
   loop-fill transport obligations for the parallel subcaps.
   It remains to construct controlled smooth Whitney move / tubing /
   cap-separation data using the transferred loops and to realize
   actual `Stage2BasisAttachments` for both A and B branches at
   every selected first-stage torus. In particular, the new higher
   bodies must be pairwise disjoint and intersect lower bodies
   exactly along the prescribed framed seams, and every top cap
   must have the required finite double-point sets and open-cap/body
   clearance. The inherited old-body complement alone does not
   imply avoidance of the subsequently routed necks or new bodies.
   Finish `Prop16_2GropePieceControl` at the actual two-round scale.
3. **Fresh dual global closure.** The selected contraction sphere
   and its private germ are available, and the final assembly
   theorem identifies the remaining geometry precisely. Its
   `hGeom` needs:
   - a sufficiently small chosen thinning width ≤ the germ patch radius;
   - straightened annulus clearance from the final own body;
   - off-patch straightened contraction core clearance from the final
     own body;
   - clearance of every straightened contraction core from
     `swarmFreshExterior` (all new caps, foreign bodies, all full
     old collars and the original obstacle);
   - an open neighborhood with joint diameter bound for that core
     and the actual final grope carrier.
   Once these are proved for the actual chosen stages, the compiled
   assembly yields the literal fresh-dual certificate.

No contradiction to the canonical receiver has been proved. The
above are unproved existence/clearance assertions, not extra
axioms or a claim of impossibility.

## 3. Single-target builds, hashes and rooted gates

All four new modules built successfully using the required toolchain
with single-target Lake builds; the final FreshDualAssemble build also
checked the dependency chain (3824 Lake jobs, mostly replayed cached
artifacts). No `lake clean` or global build was performed. Final new
source files contain no explicit sorry/admit/custom axiom/anonymous
instance/unsafe/partial declarations, and the new files emitted
zero warnings. Old dependency warnings replayed by Lake were not
edited. An independent read-only SHA-256 comparison of **all 29
explicit frozen-file hash rows** in CHECKPOINT-20261205.md matched.
No SwarmWhitney, SwarmTrade, SwarmEscape, OAI_Swarm, Close, Accept,
sources, or frozen source file was edited in this run.

Source and compiled-artifact SHA-256 (the first four are new):

| Module | Source SHA-256 | .olean SHA-256 | .olean bytes |
|---|---|---|---|
| `SwarmTorusStage2Signs4D` | `a3c0eb3b1581a818480397be97e58b046e96bf51fbc0bd8e32842815f2dd9596` | `bc2efd5c23946d84da1d9a938d1990bece8eaf97b3a92e3002b5f21f7629ab82` | 521,088 |
| `SwarmTorusStage2Pairing4D` | `b990315c2555bf846459587cd189b7dad7a49509a5c5cba0dde85076b795d955` | `ee4bcdc42e502946bd2f2f629e54e93990543d93f8a97a4875f5ad6c18dd0203` | 2,315,256 |
| `SwarmTorusStage2FillTransfer4D` | `a412163600084223e9496ca86d2397460200b574943317a1289d58605b7c9f63` | `c8e5cd49aa1262f59aab6b870ea129b6742f8ddf189fd875929874dfd8da7bf2` | 1,951,224 |
| `SwarmTorusFreshDualAssemble4D` | `86aebc90dddc2abcdbef7d67a63b319eb6ac4d496d451b867983c07a941da70f` | `df6650c907002ef917e531c6783f0f52386f510f7c333ca92b68bfba66f96b77` | 2,548,120 |
| `SwarmTorusV4Canon4D` | `c6dbd79805d82d784c4f696f9200ee375c342bd04447b8b61f3e43e8dba4f425` | `61a67e7b3351f6a7b4253d049f9807d6cdd9855458efc7da74f4fb5f11fd2f8c` | 629,384 |
| `SwarmTorusAmbientCharts4D` | `5f1642260d6dcf8116c279e90ddeb3ff7bab2dccef2ba2044268b7b580ea0613` | `4336e63dce4674048f2fd7be2abd9c72a5ac8ebc0c8f081cc9cd4bdf4b5b7671` | 1,000,496 |
| `SwarmTorusStage2Caps4D` | `0cf06b3b9ce3526a4368bb67c2759567d41ec46fed65058b00a3f5246daff153` | `2d6f233534ba1c22f7dc1a2495870a62afad7493d4c740343d210349363d5d40` | 1,063,240 |

Each of the following gates was a fresh scratch recompilation with
`coord_lead/tools/gate_file.sh`, rooting the fully qualified theorem
in the corresponding source, overlay `.lake/build/lib/lean`, under
`/tmp/gate_swarm_p1a_torus/<root_thm>`. The full log for each is
`/tmp/gate_swarm_p1a_torus/<root_thm>.log`. All 8 rooted gates reached
exactly propext, Classical.choice, Quot.sound (order varies), with
sorryAx=false, unknown=0, unsafe_or_partial=0, exit=0.

### `swarm_distinct_disc_parallelOffset_signs_close`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Pairing4D.lean 12:17:56Z sha256=b990315c2555bf846459587cd189b7dad7a49509a5c5cba0dde85076b795d955
WALK root=Poincare4DModern.Core.swarm_distinct_disc_parallelOffset_signs_close visited=36594
WALK axioms=[Classical.choice, Quot.sound, propext]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:06Z
```

### `swarm_final_grope_closed_obstacles`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D.lean 12:17:56Z sha256=86aebc90dddc2abcdbef7d67a63b319eb6ac4d496d451b867983c07a941da70f
WALK root=Poincare4DModern.Core.swarm_final_grope_closed_obstacles visited=48225
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:07Z
```

### `swarm_self_disc_parallelOffset_signs_close`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Pairing4D.lean 12:17:56Z sha256=b990315c2555bf846459587cd189b7dad7a49509a5c5cba0dde85076b795d955
WALK root=Poincare4DModern.Core.swarm_self_disc_parallelOffset_signs_close visited=36599
WALK axioms=[Classical.choice, Quot.sound, propext]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:06Z
```

### `swarm_v4_exists_private_hit_germ`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D.lean 12:17:56Z sha256=86aebc90dddc2abcdbef7d67a63b319eb6ac4d496d451b867983c07a941da70f
WALK root=Poincare4DModern.Core.swarm_v4_exists_private_hit_germ visited=50320
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:07Z
```

### `swarm_v4_freshDual_of_selected_germs`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D.lean 12:17:56Z sha256=86aebc90dddc2abcdbef7d67a63b319eb6ac4d496d451b867983c07a941da70f
WALK root=Poincare4DModern.Core.swarm_v4_freshDual_of_selected_germs visited=53309
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:07Z
```

### `swarm_v4_simultaneous_cap_offset_signs`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Signs4D.lean 12:17:56Z sha256=a3c0eb3b1581a818480397be97e58b046e96bf51fbc0bd8e32842815f2dd9596
WALK root=Poincare4DModern.Core.swarm_v4_simultaneous_cap_offset_signs visited=49282
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:05Z
```

### `swarm_v4_simultaneous_parallel_subcap_pairing`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Pairing4D.lean 12:17:56Z sha256=b990315c2555bf846459587cd189b7dad7a49509a5c5cba0dde85076b795d955
WALK root=Poincare4DModern.Core.swarm_v4_simultaneous_parallel_subcap_pairing visited=49889
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:07Z
```

### `swarm_v4_twoRound_filled_cap_thresholds`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D.lean 12:17:56Z sha256=a412163600084223e9496ca86d2397460200b574943317a1289d58605b7c9f63
WALK root=Poincare4DModern.Core.swarm_v4_twoRound_filled_cap_thresholds visited=50011
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 12:18:07Z
```


The acceptance file remains absent by the user's no-cheating rule.
The requested acceptance-root gate therefore cannot truthfully be
run. The gates above certify only their named actual theorem roots.
The original report follows as historical evidence; statements
about missing transport or canonical-model identification there
are superseded by the corresponding v5 results above.

---

# Frontier #3 v4 — Swarm torus status (2026-12-06)

**STATUS: OPEN / NOT ACCEPTED.** The exact nonempty-index case of
`Poincare4DModern.Core.P1AStage4TorusAttachments_v4` is not proved.
No `Accept/Swarm_P1A_Torus.lean` has been created. The frozen
`hP1A_v3`, original seven torus prerequisite files, Whitney worker files,
and other pillars have not been edited.

## 1. Kernel-checked interface obstruction (not a counterexample to the frontier)

The current parallel-copy/regular-contraction route has a strictly
stronger input than the literal v4 receiver. In
`Core/BKKPR15_16Stage4_SwarmTorusParallelLift4D.lean`,
`SwarmCliffordModelLiftEq Qv` contains four assertions:
`body_thickening_eq`, `puncture_framing_eq`, `basisA_map_eq`,
and `basisB_map_eq`. In particular it requires

```lean
∀ (k : Qv.Q.S.κ) (p : StandardHandle),
  (Qv.Q.torusPuncture k).framing p =
    (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelPuncture.framing p)
```

The actual v4 packet relates its *abstract* `clifford_model k` to
the actual prepared surface and puncture. It does not identify that
model with the specific constructor `swarmLiftCliffordModel`.
The previous compiled `SwarmTorusInterfaceAudit4D` proves that
`swarmReparamPreparedV4` preserves **all literal certification fields**:
an interior smooth reparametrization of the puncture fixes its collar,
framing image, core image, open core image, body obstacle and all inherited
signed cap-loop certificates. It can change the puncture value at the
centre. `swarm_exists_noncanonical_puncture` therefore certifies a
counterexample to the universal pointwise identification, conditional
only on the existence of a packet with a Whitney label.

New file:
`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusAssemblyAudit4D.lean`.
It connects this audit **directly to the exact bridge type**:

```lean
theorem swarm_exists_v4_without_canonical_lift
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    ∃ Qw : P1APreparedStage3Output_v4 η P,
      ¬ Nonempty (SwarmCliffordModelLiftEq Qw)

theorem swarm_not_universal_canonical_lift
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    ¬ (∀ Qw : P1APreparedStage3Output_v4 η P,
      Nonempty (SwarmCliffordModelLiftEq Qw))
```

The proof uses the existing `swarm_exists_noncanonical_puncture`
witness `(Qw, l, p, hp)` and applies `hp` to
`h.puncture_framing_eq l p`. Thus this obstruction is formal, not
an inference from missing syntax or a tactic failure.

The new theorem `P1APreparedStage3Output_v4.swarm_basisB_canonical`
also proves the B-basis component directly from
`capB_matches_model_collar` at radius 1 and the two boundary-agreement
equalities. Thus this particular component of the lift witness is not a
gap. The exact noncanonical-puncture obstruction above remains; body
thickening and A-basis compatibility have not been derived.

**Consequences:** Neither `swarmLiftParTorus` nor
`exists_swarm_contraction_on_v4` can simply be invoked for arbitrary v4
packets; both take the additional `hLift : SwarmCliffordModelLiftEq Qv`.
The helper `swarmLiftCliffordModel_satisfies_liftEq` is conditional on
an exact constructor identification and does not remove that premise.

**Scope:** This is NOT a proof of `¬ P1AStage4TorusAttachments_v4`.
The target does not prescribe the closing-disc parametrization.
Reparametrization leaves the carrier unchanged. A genuinely
parametrization-invariant construction (or a weaker adequate image/collar
bridge proved from the existing fields) could bypass this particular
obstruction. A stronger receiver or selected canonical output would require
a separate authorized interface decision; merely having the producer
choose canonical data would not prove the existing universally quantified
receiver. No counterexample to the final target has been constructed.

## 2. First-stage and remaining proof obligations

| Obligation | Verified progress | Exact residual |
|---|---|---|
| Punctures, separated bases and thinning | `swarmV4_exists_separated_thinned_bases`; `swarm_private_hit_retained` | None for these choices alone. |
| First-stage torus charts | Euclidean model parallel charts, conditional manifold parallel lifts; actual closed-torus core equality, compactness, obstacle/collar clearance, foreign Whitney clearance and pairwise disjointness in `CoreControl4D` | A simultaneous family of actual ambient tube/torus charts for every puncture, with `hseam_glue`, `hbase_inter_torus`, `hseam_open`, and all cross-label separation and smallness. |
| Stage-2 basis attachments | `SmoothCap4D.swarmParSubCap`, its range/core/collar properties and original clearance transfer; central coincidence localization for sufficiently small normals (distinct and self); `CapLoops4D` derives avoidance of `bodyObstacle_v4` at original intersection points from the filling hypotheses | Transfer algebraic signs/pairing and controlled loop fillings to the selected parallel copies; actual controlled second-round tubing and smooth cap separation, producing every field of `Stage2BasisAttachments` (seams, pairwise branch bodies, open-cap clearance, finite top-cap double points) and `Prop16_2GropePieceControl`. |
| Fresh geometric dual | Local straightening, shrinking and `exists_product_meridian_from_germ` machinery; a conditional regular contraction sphere construction | Construct the actual input sphere/germ and global closed-obstacle/annulus clearance for the chosen new grope, then prove the literal `product_patch`, unique signed transverse hit, all higher-body and cap clearances, and joint diameter in `P1AStage4FreshDualData`. |

There is a second **formal applicability obstruction** to substituting
the existing full-handle local-fill shortcut:
`exists_all_local_torus_and_stage2` requires
`Set.InjOn (B.F ρ) (Set.range handleToEuc4)`.
`Preparation4D.swarm_not_full_inj_of_self_hit` proves the negation for
every thinning if the Whitney disc has a self double point.
`swarm_full_images_meet_of_hit` similarly exhibits intersecting full
images for distinct Whitney cores at any coincidence. v4 allows such
coincidences; it removes their preimages for retained-base separation,
not for full-handle injectivity. This does not refute the retained-base
construction or rule out individual local fills where independently
justified.

## 3. Exact empty-index case

New theorem `swarm_v4_torus_empty_index` in AssemblyAudit4D proves the
entire existential conclusion of the literal Stage 4 v4 receiver for a
`Qv` at `stage4TwoRoundEta_v4 η_fill` and `hEmpty : IsEmpty Qv.Q.S.κ`.
It uses the actual separated-family theorem and eliminates the empty
index for torus charts, attachments, piece control and fresh dual fields.
This is strictly a degenerate case; no emptiness of arbitrary packets
is asserted or used.

## 4. Verification

The new AssemblyAudit module was built with the requested single-target
Lake invocation. All four new theorem roots print exactly
`[propext, Classical.choice, Quot.sound]` and no file-local warnings.
The gate on `swarm_not_universal_canonical_lift` reports:

```text
WALK visited=49244
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0
```

The gate on the empty-index result likewise reports:

```text
WALK visited=53366
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0
```

The gate on `swarm_basisB_canonical` also passed (48,955 declarations
visited, exactly the permitted axioms, no sorryAx/unknown/unsafe/partial).

### TubeGlue4D (resumed artifact)

The large restart source did **not** initially compile: the first run
reported 26 error locations (including misplaced command-scoped options,
derivative chain-rule elaboration, linear-map simplifications, collar
coordinate identities and heartbeat exhaustion). Repaired the existing
authorized new SwarmTorus source without changing its mathematical
theorem statement (only marking unused existential bit names with
underscores). The final single-target build succeeded in 145 seconds:

```bash
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTubeGlue4D
```

The new cached artifact is 9,173,896 bytes (8.7 MiB). All seven printed
roots have exactly `[propext, Classical.choice, Quot.sound]`:

- `exists_gl2PosRadial_embed`
- `exists_c1_perturbation_injOn_bij`
- `exists_hadamard_rescaled_c1_close`
- `exists_radial_collar_match_4d`
- `exists_vertical_shear_straighten_core`
- `exists_local_vertical_straighten_germ`
- `exists_matched_tubeNeck4D_euc`

No warning was emitted for TubeGlue4D itself. The Euclidean end-germ
gluing theorem is now complete; it obtains an injective regular chart
on an open tube domain, matches both specified smooth collars with
adjusted scales/orientation bits and keeps the tube in a thin box away
from the axis. It does NOT construct a simultaneous family of embedded
guide arcs or compatible global manifold-thickening/cap data for an
arbitrary prepared packet.

The first scratch gates exposed an elaboration discrepancy in a nested
continuous-linear-map compactness bound even though Lake had built the
module. I made the codomain of `ContinuousOn.norm` explicit and bounded
the real-valued norm using `le_abs_self`, avoiding the ambiguous instance
elaboration. The final source passed **both** Lake and the independent
scratch gate, without any file-local warnings. Final gate evidence:

```text
root=Poincare4DModern.Core.exists_matched_tubeNeck4D_euc
WALK visited=43982
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0
```

Final TubeGlue source SHA-256:
`4a47e9eae409444fe579dd4f560cbac1070375602b3bf6bba639ef5c87485bd4`.

### Cache hygiene and files

All 16 SwarmTorus source modules now have corresponding up-to-date
`.olean` files, including the original 14 pre-restart compiled
prerequisites. The two newly compiled artifacts are:

| Module | Exact byte size |
|---|---:|
| SwarmTorusTubeGlue4D | 9,173,896 |
| SwarmTorusAssemblyAudit4D | 339,216 |

Both modified/new source files have zero explicit `sorry`, `admit`,
custom `axiom`, or anonymous instance declarations. The existing
prerequisites were kept hot; no `lake clean` or global build was used.
Lake replays pre-existing warnings from other dependencies (including
one in StraightenPatch4D); these are not new warnings and were not edited
under the ownership restriction.

Neither requested Accept theorem exists. The acceptance gate
on `Accept/Swarm_P1A_Torus.lean` cannot truthfully be run because the
file is intentionally absent. The gates here certify the partial
theorem roots only.


---

## 5. AGY #13 v2 Update — Unconditional Closure of Obligation 1 (Stage-1 Ambient Neck Insertion), Exact-Dual Integration & Embedded-Cap Regime Seal (2026-12-06)

**OVERALL FRONTIER #3 STATUS: OBLIGATION 1 CLOSED & KERNEL-GATED; OBLIGATION 2B (GENERAL NON-EMBEDDED TWO-ROUND SURGERY) REMAINS OPEN — `Poincare4DModern/Accept/Swarm_P1A_Torus.lean` INTENTIONALLY ABSENT.**

### 5.1 What Was Unconditionally Proved & Kernel-Gated (5 Modules, 12/12 Rooted Gates PASS)

AGY #13 v2 built, single-target compiled, verified collision-free across the entire `Poincare4DModern/Core/*.lean` tree, and rooted-kernel-gated **5 modular Lean 4.35.0 files** (**10,944 lines**, **703,557 source bytes**, **50,164,616 `.olean` bytes**):

1. **`BKKPR15_16Stage4_SwarmTorusNeckDisj4D.lean`** — Euclidean matched-neck tube with arbitrary compact/multi-target separation (`exists_matched_tubeNeck4D_disj`).
2. **`BKKPR15_16Stage4_SwarmTorusNeckGlue4D.lean`** — Manifold local pullback germs (`exists_local_pullback_germ_transverse`), disjoint 2D strip diffeomorphisms (`swarmNeckGlue_exists_disjoint_2d_strips_in_ball`), full 4D glued neck-to-parallel-torus chart family (`SwarmGluedNeckFamily` exposing `houter_torus_sub`, `exists_glued_neck_torus_chart_4d`), and sign-flip equivalence (`swarmLiftParTorus_flip_eq`). Prefixed the two helpers `swarmNeckGlue_torusChordMap_bijective_fderiv` and `swarmNeckGlue_exists_disjoint_2d_strips_in_ball` to eliminate public-name collisions with sibling `SwarmTorusClose3_01_NeckGlue` and `SwarmTorusTube4D_ArcRouting` (0 sibling importers of `SwarmTorusNeckGlue4D`).
3. **`BKKPR15_16Stage4_SwarmTorusStage1Prep4D.lean`** — Stage-1 puncture partition (`exists_swarmS1PuncturePlan`, `SwarmS1PuncturePlan.tubed_fiber_finite`), transverse Whitney-to-parallel-torus hit curve (`swarmS1_whitney_hits_parTorus_transverse`), strip guide chart (`swarmS1_guide_strip_chart`), outer-collar seam openness (`swarmS1_seam_open_of_outer_collar`), neck-union control diameter (`swarmS1_control_diameter_neck_union`), and retained separated base families with open regular kept-domain neighborhoods (`swarmS1KeptDom`, `swarmS1_separatedBaseFamilies_with_kept`).
4. **`BKKPR15_16Stage4_SwarmTorusStage1Necks4D.lean`** — **100% unconditional closure of Obligation 1 (BKKPR Prop. 16.2 Step 1, Stage-1 ambient neck insertion)** over generic `{η : ControlRadius}` with zero embeddedness assumption on `Qv.capSmooth`:
   - `exists_swarmTorusStage1NeckHandoff`: constructs a complete `SwarmTorusStage1NeckHandoff Qv hLift` (all `P1ATorusChartPieces_piece` fields including `hseam_glue`, `hbase_inter_torus`, `hseam_open`, cross-index body/torus separation, collar clearance, control diameter, and `.localFill`/`.parallelTorus` partition) with arbitrary positive offset caps `α_cap l` (`0 < α ≤ 1/200`), width caps `ρ_cap l` (`ρ_par ≤ α/8`), outer-band floors `a_min k < 1/2`, thinning caps `ρ_min_cap k`, avoidance of arbitrary closed `Z_neck` avoiding `⋃ l, W_l.core '' {‖x‖ < 1/2 ∧ W_l.core x ≠ Qv.Q.q l}` by all routed neck compacta and all kept `.localFill` **closed** puncture balls `{‖p.1 - u_j‖ ≤ δ_j}`, and full avoidance of all `Qv.capSmooth` framings by retained bases, `.localFill` closed puncture balls, and routed neck compacta.
   - `exists_swarmTorusStage1NeckHandoff_within_eps`: thin specialization matching the exact `|8 * α| < ε(l, A)` and `|-(8 * α)| < ε(l, B)` contract for arbitrary `ε > 0`.
5. **`BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean`** — Connects `SwarmTorusStage1Necks4D` directly into AGY #46's non-vacuous exact-dual two-round pipeline (`SwarmTorusRound2Prod_04_PureStage1Closer`, replacing AGY #33's `SwarmTwoRoundCoreUpdateData` which AGY #46 proved empty for every non-clean `S1`):
   - `swarm_torus_v4_canon_of_oblig2B_exact_only`: **eliminates `hStage1` completely** inside `swarm_round2Prod_torus_v4_canon_of_exact_twoRound` (leaving strictly Obligation 2B `SwarmTwoRoundBranchResolution` + satisfiable `SwarmRound2ExactCoreUpdateData`, zero pre-base budget).
   - `swarm_torus_v4_canon_of_oblig2B_routed_only`: **eliminates `hStage1` completely** inside `swarm_torus_v4_canon_of_pure_stage1_only` (leaving strictly `SwarmRound2RoutedStage2Spec` + satisfiable `SwarmRound2ExactCoreUpdateData`).
   - `swarm_torus_exactNeckAndSlab_union_closed_and_clear`: proves `⋃ k, swarmRound2ModelExactNeckAndSlab Qv k` is closed and misses every `W_l.core x ≠ Qv.Q.q l`.
   - `exists_swarmTorusStage1NeckHandoff_exactDual_clear`: **unconditional** Stage-1 handoff avoiding all canonical `η = 1/16` contraction necks, all canonical outer half-collar `w 1 = 0` slabs, and all foreign `Qv.capSmooth` framings (plus closed-ball `.localFill` torus clearance and arbitrary extra closed obstacle `Z_extra`).
   - `exists_swarmTorusStage1_firstSphereFactory`: constructs **BKKPR Prop. 16.2 Fig. 16.9** (simultaneous Stage-1 embedded tubing `S1` within arbitrary `ε > 0` plus exact contraction dual spheres `S : ∀ k, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)`) avoiding every Stage-1 torus and every foreign Stage-1 thickening, with **zero embeddedness assumption** on `Qv.capSmooth` (given only own open B-cap core clearance from own 4D `body.thickening`).
   - `swarm_torus_v4_canon_of_embedded_caps_uncond`: **unconditionally closes `P1AStage4TorusAttachments_v4_canon`** whenever the original transverse caps `Qv.capSmooth` have injective, pairwise-disjoint 4D framings whose open discs avoid their own 4D `body.thickening` — zero hypothesis on `S1`, `D`, `M_B`, or `hStage2`, and arbitrary transverse self-/cross-intersections among `Qv.Q.S.whitney`.

### 5.2 Artifact Inventory, SHA-256 Hashes & Hygiene

| Module | Lines | Source bytes | Source SHA-256 | `.olean` bytes | `.olean` SHA-256 |
|---|---:|---:|---|---:|---|
| `SwarmTorusNeckDisj4D` | 2,381 | 164,612 | `6836f98a6aa502c06924fc1aa99a53034ff6373d25d4f45a793abc0243e67172` | 8,157,112 | `f7d85ac75ddd3a751775a446ec3539131051378d31226b7c400c0a77932cc395` |
| `SwarmTorusNeckGlue4D` | 2,842 | 178,782 | `22a3da0b573ff8f1a00348cbcb61e946521667bbc4777ea4f04622b0dbb4f427` | 11,188,288 | `b5d769b53d35ef83588ac3702060a690cd9d63eed30760c1be337aa61b28dad9` |
| `SwarmTorusStage1Prep4D` | 1,833 | 110,723 | `7bb4b3aee8c68775f9c7041eaad2bc49ea405e6fd486e933e4b9eed599394f27` | 5,765,696 | `55fd4cf64f7fee7b33b359f769765f0865966484b2689b06576d04d4a8a1a59f` |
| `SwarmTorusStage1Necks4D` | 2,584 | 169,005 | `f919b7c8b2066c163536ccc9af6e7e37627eb5aac71f80d55133d871433a88a0` | 16,879,000 | `ecafaba625d63d869e5cc4079b99e91a934cf9b038158d931750bf16644b119c` |
| `SwarmTorusStage2Integration4D` | 1,304 | 80,435 | `d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16` | 8,174,520 | `b82e2ac816b43dbb00fe6f75aaeb1ddc5de1b6843783d6ad2b20ad2fae4c9f42` |
| **Total** | **10,944** | **703,557** | — | **50,164,616** | — |

- **Hygiene regex** (`\b(sorry|admit|axiom|unsafe|partial)\b|^\s*instance\b`): **0 forbidden code tokens** across all 5 modules (4 modules completely clean even in comments; `Stage1Prep4D` line 9 matches the docstring phrase ``0-`sorry` `` only).
- **File-local compiler warnings**: **0** across all 5 modules (only pre-existing Mathlib module-system replay warnings from unchanged upstream dependencies).
- **Single-target builds only** (no `lake clean`, no global `lake build`): `Stage1Necks4D` stack rebuilt `[3835..3837/3837]` (`NeckGlue4D` 215s, `Stage1Prep4D` 14s, `Stage1Necks4D` 38s); `Stage2Integration4D` built `[3851/3851]` in 10s.
- **Tracked file integrity**: `git diff --name-only` was empty prior to appending this report section; zero sibling/frozen/`sources/` files touched.
- **Repo-wide symbol-collision check**: 0 public declaration name collisions across all `Poincare4DModern/Core/*.lean`.
- **All `#print axioms`** across all 5 modules print strictly `[propext, Classical.choice, Quot.sound]`.

### 5.3 Verbatim Rooted `gate_file.sh` Logs (12/12 PASS)

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusNeckDisj4D.lean 15:03:12Z sha256=6836f98a6aa502c06924fc1aa99a53034ff6373d25d4f45a793abc0243e67172
WALK root=Poincare4DModern.Core.exists_matched_tubeNeck4D_disj visited=43928
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 15:04:34Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusNeckGlue4D.lean 18:33:52Z sha256=22a3da0b573ff8f1a00348cbcb61e946521667bbc4777ea4f04622b0dbb4f427
WALK root=Poincare4DModern.Core.exists_glued_neck_torus_chart_4d visited=44705
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:37:09Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage1Prep4D.lean 18:33:52Z sha256=7bb4b3aee8c68775f9c7041eaad2bc49ea405e6fd486e933e4b9eed599394f27
WALK root=Poincare4DModern.Core.swarmS1_whitney_hits_parTorus_transverse visited=50015
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:34:17Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage1Prep4D.lean 18:37:09Z sha256=7bb4b3aee8c68775f9c7041eaad2bc49ea405e6fd486e933e4b9eed599394f27
WALK root=Poincare4DModern.Core.swarmS1_separatedBaseFamilies_with_kept visited=49619
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:37:34Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage1Necks4D.lean 18:33:52Z sha256=f919b7c8b2066c163536ccc9af6e7e37627eb5aac71f80d55133d871433a88a0
WALK root=Poincare4DModern.Core.exists_swarmTorusStage1NeckHandoff visited=54430
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:34:48Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage1Necks4D.lean 18:37:09Z sha256=f919b7c8b2066c163536ccc9af6e7e37627eb5aac71f80d55133d871433a88a0
WALK root=Poincare4DModern.Core.exists_swarmTorusStage1NeckHandoff_within_eps visited=54432
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:38:03Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean 18:37:09Z sha256=d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16
WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_oblig2B_exact_only visited=57654
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:37:31Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean 18:38:03Z sha256=d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16
WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_oblig2B_routed_only visited=57905
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:38:23Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean 18:38:03Z sha256=d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16
WALK root=Poincare4DModern.Core.swarm_torus_exactNeckAndSlab_union_closed_and_clear visited=49366
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:38:20Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean 18:38:03Z sha256=d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16
WALK root=Poincare4DModern.Core.exists_swarmTorusStage1NeckHandoff_exactDual_clear visited=54614
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:38:22Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean 18:38:23Z sha256=d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16
WALK root=Poincare4DModern.Core.exists_swarmTorusStage1_firstSphereFactory visited=56906
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:38:45Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean 18:38:23Z sha256=d6bdf379397dfa00e8980efccaee6d7d35f71711e6e24f617d17f7fca1855b16
WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_embedded_caps_uncond visited=57462
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 18:38:45Z
```

### 5.4 Exact Honest Residual for Unconditional `Poincare4DModern/Accept/Swarm_P1A_Torus.lean`

- **Closed unconditionally**:
  - **Obligation 1** (`hStage1`, BKKPR Prop. 16.2 Step 1): `exists_swarmTorusStage1NeckHandoff`, `exists_swarmTorusStage1NeckHandoff_within_eps`, `exists_swarmTorusStage1NeckHandoff_exactDual_clear`.
  - **Obligation 3** (`hGeom` fresh dual global closure & non-vacuous exact-neck / `w 1 = 0` slab contraction spheres): closed by AGY #18 / #26 / #33 / #46.
  - **Clean-Whitney regime**: closed unconditionally (`swarm_round2Prod_torus_v4_canon_of_cleanWhitney`).
  - **Embedded/disjoint original-cap regime** (arbitrary immersed Whitney discs `W_k`): closed unconditionally (`swarm_torus_v4_canon_of_embedded_caps_uncond`).
  - **BKKPR Prop. 16.2 Fig. 16.9 first sphere factory** (general immersed `Qv.capSmooth`, given own open B-cap core / own body-thickening clearance): `exists_swarmTorusStage1_firstSphereFactory`.
- **Single remaining open obligation — Obligation 2B (`hStage2_exact` / `hOblig2B`, BKKPR Prop. 16.2 Steps 2–4, pp. 234–236)**:
  1. **Step 2 (Round-1 controlled Geometric Casson Lemma, BKKPR Fig. 16.10)**: smoothly approximate and frame the continuous Whitney-loop filling discs `D : C(ClosedD2, M)` (supplied in `Z_fill ⊆ M \ bodyObstacle_v4` by `swarm_twoRound_combined_filled_and_fresh_tori`), tube their intersections with Stage-1 bodies `S1.T k` into the first sphere factory `S k`, perform finger moves off `∂D`, and apply immersed Whitney moves to separate the original caps `{C_l}` from the Stage-1 parallel subcaps `{C'_n}` by regular homotopy rel boundary. (Note also: `P1APreparedStage3Output_v4` states `EmbeddedCappedSurface4D.capA/B_int_disjoint_core` against 2D `body.coreSurface`; if an interior cap core touches the 4D `body.thickening` away from `coreSurface`, initial cap-core push-off out of `body.thickening` is also needed before intersecting with `swarmLiftParTorus`.)
  2. **Step 3 (Cap push-down & fresh parallel-torus tubing, BKKPR Fig. 16.12)**: push every remaining self-/cross-intersection of the updated `{C'_n}` down across `∂C'_m ⊂ S1.T k` into pairs of opposite-sign transverse intersections on `S1.T k`, route disjoint smooth 4D guide-box charts (`SwarmRound2CapPunctureRoute`) along `S1.T k` down the Stage-1 necks back to `Qv.Q.q k`, and feed them into AGY #46's compiled `swarm_round2Prod_branchResolution_of_routedCaps` using fresh parallel Clifford tori allocated by `hFresh` and parallel copies `{C''_p}` of the updated `{C_l}` as top caps.
  3. **Step 4 (Round-2 controlled Geometric Casson Lemma, BKKPR Fig. 16.13)**: construct the second sphere factory `{S'_k}` dual to the height-2 bodies and run a second round of controlled Geometric Casson separation between the Stage-2 top caps `{C''_p}` and the Round-2 B-caps `{M_B k}` (preserving `{1/2 ≤ ‖p.1‖}`) to inhabit `SwarmRound2ExactCoreUpdateData S2_r1`.

Per the zero-cheating requirement, `Poincare4DModern/Accept/Swarm_P1A_Torus.lean` was **not** created. Plugging a proof of `hStage2_exact` into `swarm_torus_v4_canon_of_oblig2B_exact_only` (or `hOblig2B` into `swarm_torus_v4_canon_of_oblig2B_routed_only`) immediately seals `P1AStage4TorusAttachments_v4_canon`.
