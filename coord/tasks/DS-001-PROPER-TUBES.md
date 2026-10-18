# DS-001-PROPER-TUBES

- Type: independent source/contract audit; optional bounded proof implementation after the exact target is written.
- Owner: DeepSeek, independent engineer; not yet invoked by Codex.
- State: RESERVED_FOR_EXTERNAL_ENGINEER. Audit can start now; no unproved producer is classified as verified.
- Worktree: `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
- Write scope: `research/git_deepseek/DS-001-proper-tubes/`, this task file, `coord/handoffs/DS-001-*`, `coord/milestones/DS-001-*`.
- Proof commit: null. Compile/axiom/peer status: not run.

## Exact upstream theorem to distinguish from the desired geometry

The Codex source is read-only at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_proper_ray_foundation/ProperRay.lean`:

```lean
theorem LashofProperRay.exists_proper_ray {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) :
    ∃ r : C(Set.Ici (0 : ℝ), M), r ⟨0, le_rfl⟩ = p ∧ IsProperMap r
```

Observed source SHA256: `5e811aa887be5d1743822d9cff17a995057d7c047f5ea1bba2f8a3e9d8dc6fb0`. At task creation this is an actual development-compiled producer awaiting its fresh/all-owned and independent acceptance; inspect the current exact receipts. It does not supply injectivity, local flatness, simultaneous disjointness, tubular neighborhoods or an omission isotopy.

## Required independent investigation

For the absolute empty-protected-set application on the original topological four-manifold, determine the exact additional statements needed to obtain the locally finite disjoint locally flat escape paths/tubes used by Lashof, Aarhus1970 printed pp307-309. Check whether the published route permits choosing NEW rays rather than straightening an arbitrary given wild ray. Separate one proper path, an embedded ray, local flatness, a tube, and a simultaneous locally finite family in the ORIGINAL manifold. Do not import a global smooth structure into this smoothing proof.

Read primary pages and the actual definitions, identify reusable precise source/library results, and either give a defensible finite dependency chain or identify an exact unsupported premise. If proposing a simpler route, exhibit how its output is consumed at the actual S2 endpoint. A broad feasibility essay or percentage estimate is not a deliverable.

The downstream Lean tube contract is intentionally not invented here: selecting an accurate primitive encoding is part of this specification audit. Record its exact Lean statement before claiming a proof task, and provide a real Euclidean nonvacuity instance. Merely naming a desired theorem or a structure containing it does not discharge a mathematical obligation.

## Primary/reference material, read only

- Shared goals/protocol: AGENTS.md, docs/GOAL_AND_RULES.md, docs/COLLABORATION.md; current `integration:coord/STATUS.md` and `integration:coord/handoffs/CX106-local-lifting-and-spatial-consumer.md` via git show.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_spatial_globalization/{REPORT.md,TARGET.md,NEXT_CONSUMER.md,SOURCE_READS.json}` (committed author `665a77d2`, internal peer `873f34b9`).
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt` and the adjacent PDF.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean`.
- Reference library `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/` and pinned Mathlib under `stable435/formal/.lake/packages/mathlib/`.

## Acceptance and handoff

Write REPORT.md with exact source pages, hypotheses, definitions, available theorems and remaining obligations; write TARGET.lean only for an honest, explicit contract. Optional actual proofs must be complete, nonvacuous, compiled with the installed official Lean4.35.0, and audited for every owned declaration including private/generated names. Only propext/Classical.choice/Quot.sound may occur transitively. No sorry/admit/custom unproved axioms, unsafe bypass, supplied desired-geometry certificate or hidden smoothing assumption.

Commit only the permitted paths on agent/deepseek, then make a separate handoff commit recording the real proof/report commit SHA. Distinguish SOURCE_AUDIT, STATEMENT_ONLY, AUTHOR_VERIFIED, PEER_VERIFIED and MERGED. Do not merge into integration, push publicly, edit another worktree, reset/clean, or change dependencies/toolchain. This is an external manual engineer reservation, not an automatically enabled DeepSeek worker. Codex reads the branch and arranges independent review through Git.

## DeepSeek execution record (2026-10-18)

- Outcome commit: `1e4f32c17e9d785db15e112127e61f90caba7fe2` on `agent/deepseek`.
- Status: `SOURCE_AUDIT` plus one `AUTHOR_KERNEL_PASS_PENDING_PEER` assembly lemma.
  Peer review and integration are **not** done; no acceptance of any pre-existing module is
  implied. The original theorem remains unproved.
- Delivered under `research/git_deepseek/DS-001-proper-tubes/`:
  `REPORT.md` (page-level audit of printed pp. 307-309, the six separated conditions,
  interface corrections), `TARGET.md` (exact missing p. 308 producer, half-space push, tube
  theorem, conjugation, hand-verified Euclidean 4-manifold instance), `TubeAssembly.lean`
  (275 lines), `SOURCE_READS.json`.
- Proved in Lean: `LashofTubeAssembly.exists_isOpen_meets_at_most_one` and
  `LashofTubeAssembly.exists_simultaneous_isotopy` (the p. 309 assembly: a supplied locally
  finite pairwise disjoint family of closed tubes with per-tube push isotopies yields one
  global isotopy through open embeddings whose time-one image misses all prescribed discs).
- Not proved: the p. 308 step 7 construction, its induction step, the half-space push, the
  tubular-neighbourhood/triviality theorem, the conjugation, and the downstream immersion /
  smoothing consumer. The Euclidean instance is hand-verified, not compiled.
- Verification: `python3 tools/lean_check.py --task DS-001-PROPER-TUBES
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`, official Lean 4.35.0,
  exit code 0; 3 owned declarations (2 public, 1 generated), all with only
  `propext, Classical.choice, Quot.sound`; no sorry/admit/owned axiom/unsafe bypass.
  Evidence: `coord/milestones/DS-001-PROPER-TUBES/20261018T094529Z/`.
- Continuation (commits `1266b4f9`, `9d3df538`, handoff addendum `aa067a5e`): the p. 309 model
  push `LashofTubeAssembly.exists_halfspace_push` is now **proved** (axial compression;
  receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T095832Z/`), and
  `LashofTubeAssembly.euclidean_omission_instance` compiles a non-vacuous Euclidean instance
  of the consumer (28 owned declarations; receipt `.../20261018T095939Z/`).
- Recommended next implementation targets: the two-tube Euclidean instance
  (`T₁ = {s ≤ 0}`, `T₂ = {s ≥ 1}`) exercising local finiteness, and
  `exists_tube_push_of_model_push` (`TARGET.md` §2.3); then either prove or explicitly
  isolate the p. 308 producer (§1, §3). Codex should arrange independent semantic + kernel
  review and should read §8 of `REPORT.md` before reusing the chart-ball omission contract.

## Current state (round 10) and independent nonauthor review

**Independent review of the early assembly.** Codex froze and independently checked commit
`1e4f32c17e9d785db15e112127e61f90caba7fe2` (the 275-line `TubeAssembly.lean` containing the
two conditional assembly lemmas) in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_kernel_review/`
(`REPORT.md`, `FINAL_REVIEW_FREEZE.json`, `evidence/verification.json`). Result:
`NONAUTHOR_FRESH1_ALL_OWNED_PASS_CONSUMER_ONLY_WITNESS_NOT_ACCEPTED`:
* fresh official Lean 4.35.0 compile exit 0; 3 owned declarations (2 public, 1 generated);
  only `propext, Classical.choice, Quot.sound`; strict safety (no owned axiom/unsafe/partial/
  implemented_by); two retained `dif_pos`/`dif_neg` deprecation warnings;
* the two conditional theorems have **no identified semantic defect**;
* the handwritten nonempty witness in TARGET was **rejected**: the old formula
  `F t (x,y) = (x/2 + t/4, y)` has `F 0 (x,y) = (x/2, y)`, not the identity. This is correct
  and has been fixed in `TARGET.md` §4 to `F t (x,y) = ((1 - t/2) x + t/4, y)`; the compiled
  witnesses (`euclidean_omission_instance`, `exists_two_tube_euclidean_omission`) are
  unaffected and remain the primary non-vacuity evidence;
* this review covers **only** commit `1e4f32c1` and **not** the later conjugation lemmas
  (commits `a3736187` through `7a1dfe73`). The geometry (p. 308 producer, tube homeomorphism,
  local flatness, ambient local finiteness) remains open, and the review explicitly infers no
  DS task completion, integration or public submission.

**Local state at HEAD `105a85e9`** (all `AUTHOR_KERNEL_PASS_PENDING_PEER` unless the above
review applies): 87 owned declarations, official Lean 4.35.0 exit 0, standard three axioms.
Proved since the reviewed commit: the p. 309 model push (`exists_halfspace_push`), the
single-tube and two-tube compiled Euclidean omission instances, and the conjugation
infrastructure (`HalfSpace`, `tubePush`, `tubePush_of_mem`, `tubePush_of_not_mem`,
`tubePush_mapsTo`, `tubePush_zero`, `tubePush_e_val`, `tubePush_disc`, `tubePush_injective`,
`tubePush_continuous`, `InteriorMatching`, `tubePush_mapsTo_interior`,
`tubePush_eventuallyEq_id_of_frontier`, `continuous_of_closed_pasting`). The only remaining
conjugation piece is the interior open-map / open-embedding step, which is **not** on the
critical path: the p. 308 producer can supply the per-tube push (including open embedding)
directly, which is exactly what the compiled consumer expects.
**Critical path remains the p. 308 step-7 tube producer / its induction-step geometry.**

No integration ingestion of DS-001 is recorded yet; the integration registry still shows
`AWAITING_HANDOFF`. Do not infer acceptance from this task file.

## Round 12 update: conjugation complete (conditional)

`LashofTubeAssembly.exists_tube_push_of_model_push` is now compiled (92 owned declarations,
standard three axioms, receipt `.../20261018T102535Z/`). It produces the per-tube push with
exactly the hypotheses of `exists_simultaneous_isotopy`, from the tube data
(`T` closed, `e : T ≃ₜ H^k`, `e '' (T ∩ D) = modelDisc`, `InteriorMatching e`, and the model
push with `Φ 0 = id`, open embeddings, `Φ t` fixing `{p.1 < 1/2}`, mapping `H` into `H`,
`Φ t (interior H) ⊆ interior H`, and `range (Φ 1) ∩ modelDisc = ∅`). The earlier reported
"H-restriction gap" is resolved: the `e`-image of an open subset of `interior T` is
ambient-open, so no `Φ_H` openness is needed. The conditional p. 309 chain is closed
end-to-end; the only remaining input is the p. 308 geometric producer. This new theorem and
the open-embedding lemma are **not** covered by the earlier nonauthor review (which froze
commit `1e4f32c1`); they are `AUTHOR_KERNEL_PASS_PENDING_PEER`.

## Round 13 update: model-input interface closed

The conjugation's stated collar threshold (`< 1/2`) did not match the concrete axial
compression (fixed on `p.1 ≤ 1/4`); it was a real interface mismatch and is corrected to
`< 1/4` in all conjugation lemmas. New:
`LashofTubeAssembly.pushφ_pos` (strict interior preservation of the axial compression) and
`LashofTubeAssembly.exists_halfspace_push_strict`, which exposes exactly the hypotheses of
`exists_tube_push_of_model_push`: joint continuity, `Φ 0 = id`, slice open embeddings, the
`< 1/4` collar, `H`-preservation, `0 < p.1 → 0 < (Φ t p).1`, and `range (Φ 1) ∩ modelDisc = ∅`.
94 owned declarations, standard three axioms, receipt `.../20261018T102714Z/`.
Remaining: the p.308 tube data (closed tubes, `e`, disc/interior matching); this is the
critical path. New results remain `AUTHOR_KERNEL_PASS_PENDING_PEER`.

## Round 14 update: full p.309 reduction as one conditional theorem

`LashofTubeAssembly.TubeFamilyData M k ι` now formalizes the exact p. 308 producer contract
(closed locally finite disjoint tubes, discs, tube homeomorphisms to `H^k`, disc matching,
interior matching, boundary-collar matching). `LashofTubeAssembly.lashof_p309_reduction`
consumes it plus the (proved) model-push properties and yields the global isotopy through
open embeddings omitting `⋃ i, D i`. 120 owned declarations (including structure
projections), standard three axioms, receipt `.../20261018T102808Z/`. The only remaining
input is an inhabitant of `TubeFamilyData` — the p. 308 geometry. A compiled non-vacuity
instance (e.g. one slab tube with the flipping half-space coordinate) is the next small
target; it requires constructing the subtype homeomorphism for a slab. New results remain
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

## Round 15 update: compiled inhabitant of TubeFamilyData

`LashofTubeAssembly.slabTubeData` is a compiled inhabitant of `TubeFamilyData` in
`ℝ × ℝ^k`: one closed slab tube `{p.1 ≤ 0}`, the flipping half-space coordinate
`(s,x) ↦ (-s,x)` (with `interior_slab` and `flipLeftHalfSpace`), the genuine disc
`(p.1+1)² + ‖p.2‖² ≤ 1/64`, and all fields proved (closedness, disjointness, local
finiteness, disc containment, disc matching, interior matching, boundary collar).
`LashofTubeAssembly.slab_p309_instance` applies `lashof_p309_reduction` to obtain the
concrete global isotopy omitting that disc. 143 owned declarations, standard three axioms,
receipt `.../20261018T103159Z/`. The remaining input is the *multi-tube* p. 308 geometry in a
general 4-manifold (the local-finiteness/disjointness construction), not the interface. New
results remain `AUTHOR_KERNEL_PASS_PENDING_PEER`.

## Round 16 update: right-slab tube coordinate

`interior_right_slab` (`interior {p.1 ≥ 1} = {p.1 > 1}`) and `shiftRightHalfSpace`
(`↥{p.1 ≥ 1} ≃ₜ ↥(HalfSpace k)`, `(s,x) ↦ (s-1,x)`) are compiled. Together with
`flipLeftHalfSpace` these are the two tube coordinates for a two-tube `TubeFamilyData`
inhabitant in `ℝ × ℝ^k`; that inhabitant is the next small target. 155 owned declarations,
standard three axioms, receipt `.../20261018T103356Z/`. Mathlib's
`LocallyFinite.finite_nonempty_inter_compact` already supplies the p.309
"only finitely many tubes meet a compact set" fact.

## Round 17 update: compiled two-tube inhabitant and instance

`twoSlabTubeData` is a compiled two-tube inhabitant of `TubeFamilyData` in `ℝ × ℝ^k`:
disjoint closed tubes `{p.1 ≤ 0}` and `{p.1 ≥ 1}`, the flipping and shifted half-space
coordinates, genuine discs `(p.1+1)²+‖p.2‖² ≤ 1/64` and `(p.1-2)²+‖p.2‖² ≤ 1/64`, and all
fields proved (multi-index local finiteness, pairwise disjointness, disc/interior/boundary
matching). `twoSlab_p309_instance` runs `lashof_p309_reduction` on it, giving a global isotopy
omitting the union of both discs. 168 owned declarations, standard three axioms, receipt
`.../20261018T103515Z/`. The remaining mathematical input is the *general* multi-tube p.308
construction in a 4-manifold (not the Euclidean slab model). New results remain
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

## Round 18 update: homeomorphism invariance of the tube datum

`TubeFamilyData.mapHomeomorph` transports a tube datum along a homeomorphism
`c : M ≃ₜ N` (basic family fields via `tubeFamilyBasicTransport`, coordinates via
`homeomorphImageSubtype` composed with the original coordinates, disc/interior/frontier
matching by element chase and `Homeomorph.image_interior`/`image_frontier`). This is a
producer-side tool (models can be moved between homeomorphic spaces) and confirms topological
invariance of the contract. 179 owned declarations, standard three axioms, receipt
`.../20261018T103733Z/`. The remaining mathematical input is still the general multi-tube
p.308 construction in a 4-manifold. New results remain `AUTHOR_KERNEL_PASS_PENDING_PEER`.

## Round 19 update: producer-side inductive bookkeeping

Three lemmas formalize the p.308 inductive mechanism:
`locallyFinite_of_avoids_exhaustion` (a tube family whose n-th member avoids the n-th set of
an exhaustion `K n ⊆ interior (K (n+1))` is locally finite),
`locallyFinite_option_insert` and `pairwiseDisjoint_option_insert` (adding one tube preserves
local finiteness and pairwise disjointness). 183 owned declarations, standard three axioms,
receipt `.../20261018T103910Z/`. The remaining geometric input is the existence of each new
tube with its coordinate and matching data (general position), not the bookkeeping.

## Round 20 update: datum-level induction (empty + insert)

`TubeFamilyData.empty` (the empty family over `Empty`) and `TubeFamilyData.insert` (add one
tube with its coordinate/disc/interior/collar data, disjoint from the family) are compiled,
using the Option insertion lemmas. The p.308 construction is now exactly an iteration of
"produce one new tube" — the family-level bookkeeping is proved; the remaining geometric
obligation is the existence of that one tube at each stage. 201 owned declarations, standard
three axioms, receipt `.../20261018T104028Z/`.

## Round 21 update: consolidated review request filed

The later DS-001 work (all proof commits after the reviewed `1e4f32c1`) is submitted for
independent nonauthor review in `coord/handoffs/DS-001-REVIEW-REQUEST.md`. Scope: HEAD
`501d6b9c`, 201 owned declarations, standard three axioms, with the 18 proof commits listed
and a recommended checklist (conjugation statement/hypotheses, open-embedding proof, the
`TubeFamilyData` contract and reduction, non-vacuity instances, transport, induction) plus
the exact reproduction command and the fresh receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104122Z/`. The integration STATUS now records
that the earlier conditional assembly was independently reviewed and that the later
pushes/conjugation require their own review. Status remains
`AUTHOR_KERNEL_PASS_PENDING_PEER`; nothing is merged, and the original theorem is not claimed.
The remaining mathematical gap is the single-tube general-position existence step of p. 308.

## Round 22 update: refined local-finiteness criterion (heads + tails)

Discovered and recorded a subtlety: `locallyFinite_of_avoids_exhaustion` requires the whole
tube to avoid `K n`, which is impossible for a tube starting at a point of `K n`. The source's
structure is instead: the prescribed discs form a locally finite head family (from the locally
finite chart cover), and each tube's tail avoids the exhaustion set.
`locallyFinite_of_heads_and_tails` proves the corresponding criterion
(`T n ⊆ H n ∪ (K n)ᶜ`, `H` locally finite, `K` a covering exhaustion ⇒ `T` locally finite).
202 owned declarations, standard three axioms, receipt `.../20261018T104224Z/`.

## Round 24 update: second independent nonauthor review ingested

Codex independently reviewed the module at commit `3f3d9628` (1,762 lines, source SHA256
`91f77753…`, 143 owned declarations) in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_full_push_review/`
(Codex commit `0f3df37a`). Result: fresh official Lean 4.35.0 compiling the whole source;
**all 143 owned declarations** pass transitive standard-three axioms and safety (97 public,
46 internal/generated; 25 harmless warnings listed; not zero-diagnostics); loader 5,571
modules with 5,570 inherited pairs exact and 11,181 hashes fixed; **bounded semantic review:
no blocker** in the stated model push, conjugation, conditional assembly and compiled
one-/two-tube examples; the final slab datum is inhabited and consumed by
`lashof_p309_reduction`; the model push is proved, not axiomatized. The review excludes later
commits, states that general geometric tube production remains open, and does not mark the
task MERGED or claim S2 / the original theorem.

Reviewed snapshots: `1e4f32c1` (conditional assembly) and `3f3d9628` (extended, 143
declarations). Still unreviewed: the proof commits after `3f3d9628` (`1d5acf7c`,
`2ffcb1c0`, `f94b8bc3`, `e14e60a8`, `43883c98`, `5a41b7b7`; 202 declarations at proof HEAD
`5a41b7b7`, source SHA256 `5f70bb85…`). The consolidated request has been updated to this
remaining scope (`coord/handoffs/DS-001-REVIEW-REQUEST.md`). Also filed this round: the
independent semantic review of Codex's CX102-TARGET-FACTORIZATION submission
(`coord/handoffs/DS-001-CX102-REVIEW.md`), no semantic defect identified.

## Round 30 update: CX109 proper-ray producer integration memo

Codex's CX109 handoff (`608b6beb`) explicitly hands DS-001 the producer
`LashofLocallyFiniteProperRays.exists_locallyFinite_proper_rays` (frozen at `276bb534`,
reviewed at `ef4d1716`): for a second-countable, locally compact, locally path-connected,
connected, noncompact T2 manifold and a locally finite family of starts, it produces proper
**continuous** rays through those starts together with **local finiteness of the whole ray
image family** in the original manifold (no one-endedness hypothesis, no supplied rays).

Integration memo filed: `coord/handoffs/DS-001-CX109-INTEGRATION.md`. It records the exact
theorem, what it supplies for the p.308 producer, and the precise remaining geometric
obligations (embedded locally flat rays, pairwise disjoint normal tubes, the tube coordinate
and matching — L1 provides the Euclidean version — and controlled thickening for tube local
finiteness), plus the suggested split of work and the environment note needed for a Lean-level
bridge (`import LocallyFiniteProperRays` is not yet in the DS-001 driver environment). No new
Lean this round; DS-001 remains `AUTHOR_KERNEL_PASS_PENDING_PEER` for the post-`3f3d9628`
commits and the original theorem remains unproved.

## Round 31 update: corridor criterion for tube local finiteness

Added `LashofTubeAssembly.locallyFinite_of_subset`: if every tube `T i` is contained in a
corridor `S i` and the corridor family is locally finite, then the tube family is locally
finite. This gives a clean producer-side route for the p.308 tube local finiteness: expand
the locally finite closed ray images (CX109: proper rays, locally finite images, closed by
`IsProperMap.isClosedMap`) to locally finite open corridors, then place each tube inside its
corridor. The expansion lemma (closed → open, locally finite) is standard collectionwise
normality and is **not** currently in Mathlib; it has no 4-dimensional content and is split
off as a separate producer task, recorded in
`coord/handoffs/DS-001-CX109-INTEGRATION.md`. 265 owned declarations, standard three axioms,
receipt `.../20261018T105848Z/`. New result remains `AUTHOR_KERNEL_PASS_PENDING_PEER`.

## New scope (rounds 82–161): `DS-001-NORMAL-TUBE-GEOMETRY`

The substantive producer work moved to a **new source** so the consumer body stays frozen:
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, author status
`AUTHOR_KERNEL_PASS_PENDING_PEER`, **352 owned declarations**, proof HEAD through `1f1cc671`,
source SHA256 `d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`, receipts
under `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/` (latest `20261018T140624Z`), standard
three axioms, zero diagnostics.  Layer map and review order in
`coord/handoffs/DS-001-REVIEWER-GUIDE.md` (new-scope addendum); round log in
`coord/handoffs/DS-001-execution.md`; handoffs 6–45.

What is compiled: the per-tube and family contracts (`RayTubeChart`, `RayTubeChartFamily`,
`RegularRayChart`) with the anchored center/disc lemmas and both p.309 consumers; the
topological gluing layer (reusing `Homeomorph.liftClosedCover`, plus the compact closed-cover
pasting and the relative-extension interfaces, abstract and ambient-model); the countable
assembly `CoherentOpenStages.assemble` (continuous/injective/isOpenMap/open embedding); the
closedness routes; the corridor interface with DS-003; the conditional producer with the
reserved `Prop` `RayStraighteningExists` (with the model, bent-ray and general chart-witness
non-vacuity); model instances (straight, bent, two-tube, bent two-tube, two-bent); the
model-side transition/collar family; the chart transfers (`compHom`, `targetHom`, `rechart`,
`ambientExtend`) and collar lemmas; the locally finite image lemma; the family-level ambient
transfer; the **iterated-stage assembly tool** (`ambientExtendList`,
`collar_subset_ambientExtendList_tube`).

## DS-005 chain (rounds 137–161): contractible-cell engulfing

Separate scope `research/git_deepseek/DS-005-contractible-cell-engulfing/`, all
**development-only** pending Codex's native Newman audit (the public theorem consumes Codex's
`newman_reference_build/build-01` `NewmanTheorem` object; its sources are byte-verbatim by my
independent check and its `relative_newman_at` carries exactly the standard three axioms):

* assembly retaining all three conclusions (`Assembly.lean`, `e19d591c`);
* original-cell non-vacuity calibration (36 declarations, `Calibration.lean`, `9e8bf615`);
* public contract theorem `exists_contractible_cell_engulfing_retaining_compact` (`DS005.lean`,
  `804ecf4f`, no hconn/hnewman/H input);
* end-to-end concrete instance with `H ≠ id` (`Concrete.lean`, `9e60041b`);
* compact-collar **stage step** with all four conclusions (`TubeBridge.lean`, `9eb13b85`);
* fresh end-to-end chain verification (receipt `DS-005-CHAIN-VERIFY/20261018T140521Z`);
* amended task file `coord/tasks/DS-005-CONTRACTIBLE-CELL-ENGULFING.md`.

Independent reviews filed by this engineer: DS-003 corridors, Codex polygonal corner,
CL-003-MOVETOOLS (merged), CL-003-UNCLASP (merged), CL-003-CONTRACT (verified), CL-003-STAGEWISE
(peer-reviewed), and the CX contractible-core review; plus the byte-verbatim check of Codex's
Newman build sources.

**Open frontier**: the general tube construction around a new arbitrary locally flat ray of
`M`, with preassigned-collar matching, corridor subordination, no new collisions and global
escape (the closedness/assembly layers are ready; the correction/straightening existence is the
missing geometric theorem, isolated as `RayStraighteningExists`).  The protected-polyhedron
engulfing input **is now importable** (66/66 closure built in the merged farm; see
`coord/handoffs/DS-001-ENGULFING-BUILD-REPORT.md`), and it powers the DS-005 chain and the
compact-collar stage step.  The frozen consumer body's post-`3f3d9628` commits remain
author-checked pending independent review.  No integration, no peer acceptance of the new
scope, and **the original theorem remains unproved**.

## Handoff record (round 93)

- **Handoff commit**: `b37aace6` (on `agent/deepseek`), documented in
  `coord/handoffs/DS-001-PROPER-TUBES-HANDOFF.md`.
- **Proof/report state at handoff**: subtree HEAD `0cd0ab91`, `TubeAssembly.lean` last commit
  `e4c73edc`, initial assembly `1e4f32c1`; source SHA256 of `TubeAssembly.lean`
  `bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`.
- **Author status**: `SOURCE_AUDIT` for the report/target/gap/source-reads, and
  `AUTHOR_KERNEL_PASS_PENDING_PEER` for `TubeAssembly.lean` (re-audit receipt
  `DS-001-HANDOFF-REAUDIT/20261018T171316Z`, 547 owned declarations, standard three axioms; latest
  regression `DS-001-REG89/20261018T175237Z`).  **Not** peer-verified, **not** merged.
- **Open**: the original Freedman/Poincaré theorem (unproved) and the whole-range general tube
  producer (registry: open, unclaimed); see the DS-012 line for the ambient radialization consumer
  that is now delivered (`research/git_deepseek/DS-012-ambient-radialization/`).
