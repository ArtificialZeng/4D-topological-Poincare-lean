# Frontier #4 v2 — verified continuation checkpoint (2026-12-06)

**Status: PARTIAL / NOT CLOSED.** See the final server-restart continuation checkpoint below (21 fresh objects; 61 audited declarations and an exact native-exit obstruction). The complete balanced asymmetric contraction
chain now compiles cleanly. The finite preparation, push-down, parallel
contraction, odd-shell scheduling, proper normal thinning and final packaging
modules are compiled as well. The unconditional
`Poincare4DModern.Accept.swarm_p1b_sep_closed` has **not** been proved. No
acceptance file, placeholder theorem, or replacement axiom was created.

## Verified direct-overlay objects

The following sources all have fresh, regular compiled objects under
`Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`:

| Module (prefix `OAI_SwarmSep_`) | Key result |
|---|---|
| `V2Interface4D` | Repaired v2 target and core-to-full-frame separation bridge |
| `ShellBatch4D` | All six enlarged-neighborhood axioms; finite shell fibers; disjoint even bands |
| `AsymTools4D` | Offset sign/triple stability and exact multi-puncture gluing |
| `BendBalance4D` | Exact bent-cap construction |
| `HandleBalance4D` | `contractPuncturedTorusA_balanced` |
| `AsymBalance4D` | `asymmetricContractSurfaceStageA_balanced`, `asymmetricContractSurfaceStageB_balanced` |
| `Assemble4D` | Finite neighbor windows, cross-label boundary clearance, and `sepBalancedCaps_of_local_surgery` |
| `FinitePrep4D` | `sepFiniteV3_jointPreparation`: actual joint triple-free preparation across arbitrary finite tagged V3 batches |
| `FinitePush4D` | `sepFinite_batchedCorePush`: actual finite core separation by relative diffeomorphisms |
| `ParallelContract4D` | `sepFinite_parallelBalancedContractA`: simultaneous balanced contraction of already disjoint stage-and-cap packages, with disjoint smoothing neighborhoods |
| `OddBatch4D` | `sepOddCarrier_roundOneOpen`: disjoint controlled open sets for the entire odd-shell round after cross-odd clearance |
| `ProperThin4D` | `SmoothCap4D.sep_thinProperIntoOpen`: converts clean interior cores plus a proper outer collar to clean full open-base frames; preserves the entire core map |
| `ProperAssembly4D` | `sepBalancedCaps_of_coreSurgery`: packages clean interior cores with proper collars, local core separation and sign data into the unchanged v2 structure |
| `Audit4D` | Transitive axiom audit of the compiled separation components |

All newly built/rebuilt modules passed the direct builder with **exit 0 and
zero warnings on the final build**. The final audit printed exactly
`[propext, Classical.choice, Quot.sound]` for all 21 audited declarations,
including both balanced asymmetric surface contractions and
`sepBalancedCaps_of_coreSurgery`. Source scan over the 14 owned
`OAI_SwarmSep_*.lean` files found zero `sorry`, `admit`, custom axiom
declarations, or anonymous instance declarations. All 14 objects are newer
than their corresponding sources. The inherited V2Interface, ShellBatch,
AsymTools and BendBalance objects were fresh on entry; their principal
results are covered by the transitive audit.

The build route was exclusively single-target
`zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/<module>.lean`.
No global Lake build or clean was performed; no frozen files or other
workers' files were edited.

## Contraction build repair

The resume note preceded the split of the original AsymBalance draft into
BendBalance, HandleBalance and AsymBalance. BendBalance was already compiled.
The HandleBalance build was spending many minutes in Lean's expression
abstraction during the explicit inverse laws for a proof-bearing four-block
equivalence. Replaced this with abstract bijectivity of the same forward
map, using uniqueness of the hole labels and the genuine inverse chart
identities. Made the analogous disjoint-sum repair in AsymBalance.
Also fixed determinant composition, continuity composition, subtype casts,
sign arithmetic, and the last linter warning. The mathematical theorem
statements were unchanged.

## Exact remaining proof obligation

The end-stage consumer is now `sepBalancedCaps_of_coreSurgery`. For each
actual original top-cap boundary, the missing geometry must produce a
smooth cap whose:

1. **interior core** is in `sepSurgeryOpen Q k` (the assigned shell band
   minus the exterior obstacle, every original body and every dual frame);
2. **outer open-base collar** lies in that same open set, with the
   prescribed full attaching map unchanged;
3. cores are pairwise disjoint on overlapping shell windows, and each
   cap has transverse, finite, triple-free double points with algebraic
   sign sum zero.

The helper proves clean full-frame clearance and all v2 packaging fields
from these inputs; no further infinite-family or normal-thickening
obligation is left at that stage.

The **unproved** step is the body-relative geometric surgery that produces
these cores and proper collars from the original top caps and the supplied
`HeightTwoTransverseCopyProperty`. In particular:

- `sepFinite_batchedCorePush` (and its frozen finite push-down engine)
  removes mutual core intersections but does not prevent new contacts with
  the old upper-stage/root bodies at the arc exits.
- `HeightTwoTransverseCopyProperty` supplies finite parallel bodies and
  disjoint meridional guide frames, with copy caps contained in original
  cap carriers. It does not itself assert that the resulting cap packages
  across copies are pairwise disjoint.
- The existing `bkkpr_lemma18_2_disjoint_parallel_copies` consumes
  `ParallelGropeCopiesData4D`, whose fields already include the requisite
  disjoint contracted caps and cross-body clearance. It cannot be applied
  to the factory alone. `sepFinite_parallelBalancedContractA` supplies
  the balanced smooth output with disjoint supports once the corresponding
  disjoint geometric input packages are actually constructed.
- Round 0 therefore still needs the simultaneous protected exit and
  transverse-copy tubing construction, including disjoint contracted
  targets and the preservation of odd/odd clearance. Then
  `sepOddCarrier_roundOneOpen` provides actual disjoint controlled
  neighborhoods for parallel Round 1. Round 1 uses the same finite
  body-relative surgery within those neighborhoods.

These are substantive geometric obligations, not merely Lean assembly or
build errors. The v2 theorem is not certified true or false by the partial
results. Do not export the acceptance declaration until these obligations
are discharged.

## Resume

Start directly from the fresh objects and `OAI_SwarmSep_ProperAssembly4D`.
Retain the exact v2 interface. The next proof should establish the finite
body-relative exit/tubing/parallel-copy producer described above, then use
the compiled odd-shell scheduling and core-surgery assembly helpers.

Reproduce the current audit with:

```sh
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmSep_Audit4D.lean
```

## Server-restart continuation — final checkpoint, 2026-12-06 17:06

**Status: PARTIAL / NOT CLOSED.** The two objects named in the resume note
were present, regular, and fresh on entry:

- `OAI_SwarmSep_FiniteBodySurgery4D.olean`: 1,129,688 bytes, 16:41:26.
- `OAI_SwarmSep_Round14D.olean`: 669,824 bytes, 16:42:44.

They were imported directly, without rebuilding either. Their declarations
now have a reproducible transitive axiom audit. The resumed work added four
mathematical modules and one audit module. There are now **21 fresh regular
owned separation objects** in the direct overlay and **61 audited
declarations** (21 Wave 1, 17 finite-body surgery, 4 Round 1, 19 resumed).
Every audited declaration prints exactly
`[propext, Classical.choice, Quot.sound]` (allowing line wrapping).
The final builds of all five added modules returned exit 0 with zero
warnings. A source scan found no proof placeholders, custom axioms, or
anonymous instance declarations. The unchanged V2 interface and the
previously compiled objects were not edited. No global Lake operation was
performed.

### New compiled results

| Module (prefix `OAI_SwarmSep_`) | Principal new results |
|---|---|
| `NormalExit4D` | `sepHeight2_normalBoundary_mem_body`, `sepHeight2_nativeNormalExit_hits_body`, `sepHeight2_no_nativeNormalExit_in_exterior`, `sepV3_no_nativeNormalExit_in_surgeryOpen`, `sepHeight2_protectedParams_infinite` |
| `FactoryClearance4D` | `sepHeight2_childA_caps_subset_original`, `sepHeight2_childA_openCaps_disjoint_originalBody`, `sepV3_rootTorus_disjoint_dual`, `sepV3_factory_caps_and_guides_clear`, `sepV3_factory_openCaps_in_surgeryOpen` |
| `Round04D` | Exact adjacent-odd-band overlap; original distinct-odd separation; finite even-round label sets and disjointness outside them; cross-odd clearance from even windows; `sepOdd_roundOneOpen_after_evenOnly`, `sepEvenOutput_isClosed` |
| `PartitionThin4D` | `sepFamily_thinAcrossPartition`, `sepV3_thinEvenOdd_of_coreClear` |
| `ResumeAudit4D` | 61 distinct transitive `#print axioms` queries |

### Protected exit: a genuine obstruction to the proposed native move

The resumed proof went beyond the old zero-sheet endpoint obstruction.
For an arbitrary replacement cap with the exact original attaching map,
**every** point with base radius 1 and normal radius at most 1 maps into
the original thickened body. If a connected set of native framing
coordinates runs from base radius below 1 to base radius above 1 while
remaining in the closed normal fibers, the intermediate value theorem
forces it to meet this protected attaching set. This is independent
of the guiding arc, the size of the normal fiber, and the length or
direction of the arc. The statement is compiled on the actual
`sepSurgeryOpen Q k`, using the complete handoff Q.

Furthermore the bad target parameter set used by
`exists_pushDown_across_fixedCaps` is infinite whenever its protected
set contains the original body: it contains the whole unit circle.
The proof of infinitude is from a continuous coordinate projection of
the preconnected circle onto `[-1,1]`.
Thus the native relative push-down's finite-bad-parameter premise,
as well as its endpoint premise, cannot be instantiated with the old
body protected. Taking smaller arcs, more finite batches, or a larger
radial shell does not fix those premises.

### Factory: what the full Q really supplies

The newly checked proof explicitly uses the entire
`P1BGeometricHandoffV3` rather than discarding its information:

- The diagonal dual patch maps into strict puncture-free root base
  coordinates (`Q.patchBase_strict` and `Q.product_patch`).
  Injectivity of the root base and its exact intersection with each
  torus piece show that this patch avoids every root torus.
  `Q.dual_outside_patch_clear` handles the rest; foreign body
  clearance handles all other duals.
- In the actual transverse-copy factory, the common-mother subset
  relations therefore imply that every guide frame misses every dual
  frame. All copy caps miss every dual frame by the original-cap
  carrier relation and `Q.dual_caps_clear`.
- All copy *open caps* avoid every original body. In the actual Ncopy
  subset of N₀, the control and collar facts moreover put the copy
  open caps in `sepSurgeryOpen Q k`, i.e. the shell band minus
  `OG.obstacleWExt`, all original bodies and all dual frames.
- But the full meridional guide frames and their attaching ranges
  remain in the old root torus, hence in the old body. This is
  not an absence of a dual-clearance lemma: the positive clearance
  and negative old-body facts coexist in the actual produced packet.
  A contracted cap with the same guide boundary retains that seam.
  Direct tubing with that seam as an interior seam of a recipient
  cap contradicts its required open-body clearance, even if the
  contracted targets are first made pairwise disjoint.
  The compiled `sepHeight2_no_retained_factorySeam` and
  `sepHeight2_no_exterior_contraction_room` make precisely this
  distinction.

The actual factory does not give the disjoint cross-copy caps needed
to instantiate `ParallelGropeCopiesData4D`. The already-compiled
parallel balanced contraction still requires disjoint stage-and-cap
packages, and the existing push-down theorem removes crossing points
at the expense of traversing the body of the fixed target. The
`bkkpr_lemma18_2_disjoint_parallel_copies` theorem takes disjointness
of contracted caps and cross-body clearance as input, not as a
producer from these factory fields.

### Even/odd scheduling: a simplified checked handoff

The original small neighborhoods belonging to two **distinct odd
shells are already disjoint**, since intersecting original
neighborhoods must have shell indices differing by at most 1 and
distinct odd indices differ by at least 2. Thus a Round 0 geometry
which moves only even cores and clears them from the original odd
cores needs no additional move on the odd cores to create
cross-odd clearance. The entire adjacent enlarged odd-band overlap
is exactly the shared even band. Nonadjacent odd bands are disjoint.
All labels meeting each even band lie in a finite round window;
outside labels cannot meet the band.

After even/odd core clearance, proper open-body clearance automatically
gives cross-parity core-plus-attaching-range clearance.
`sepV3_thinEvenOdd_of_coreClear` upgrades it to full-frame clearance
without changing cores, their global zero-sheet maps, or the exact
outer attaching collars; it does not require odd caps in the same
cluster to be separated yet. Closed total even output follows from
local finiteness and compactness. For unmodified odd cap inputs, or
prepared odd packets thinned with unchanged cores and the same control,
`sepOdd_roundOneOpen_after_evenOnly` supplies the pairwise disjoint
controlled odd-round neighborhoods off the full even output, all bodies,
all duals and the exterior obstacle. Thus the extra cross-odd
scheduling issue can be removed from the geometric producer by leaving
odd cores fixed in Round 0.

### Remaining exact gap and integrity decision

The requested protected native exit and direct factory-seam tubing
do not meet the v2 specification. A different *exterior* geometric
construction must produce the replacement proper caps, e.g. genuinely
exterior tubing targets with no retained old-body seam, not merely
normal thinning or contraction of the native factory guides. It must
also handle all resulting finite transverse self-intersections and
balance and provide the actual disjoint contracted target packages.
Only then can the finite even-only surgery, odd round, and
`sepBalancedCaps_of_coreSurgery` finish the exact frontier. The
compiled obstruction statements are about the indicated native route,
**not** a refutation of the universal v2 proposition. No unconditional
truth or falsity of that proposition is asserted here.

Accordingly **`Accept/Swarm_P1B_Sep.lean` was deliberately not
created**. Exporting a conditional wrapper as the acceptance theorem
would violate the exact target and the requested proof policy.

Reproduce the complete resumed audit (all 61 declarations) with:

```sh
zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmSep_ResumeAudit4D.lean
```
