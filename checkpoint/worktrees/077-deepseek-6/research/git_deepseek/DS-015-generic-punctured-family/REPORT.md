# DS-015 — genuine arbitrary-index punctured chart family

Status: `AUTHOR_KERNEL_AND_PROVENANCE_LOCK_PASS_PENDING_PEER` (author gates only;
**not** reviewed, **not** integrated, **not** MERGED).  The theorem receipt and the
prospective provenance-lock receipt are separate author artifacts; neither is peer
acceptance.

Scope directory: `research/git_deepseek/DS-015-generic-punctured-family/`
Branch/worktree: `agent/deepseek-6` in `/Users/zeng/Lean4D-worktrees/deepseek-6`.
Source: `sources/GenericPuncturedRayFamily.lean`
SHA-256 `3180feed35c5ea59f544bf982fc74293fcdd502fc004890ad8d8466432c90ec6`.

## Exact theorem scope

For **arbitrary** `ι : Type*`, `q : ι → P` with `P = ({0}ᶜ : Set E4)`,
`E4 = EuclideanSpace ℝ (Fin 4)`, assuming

1. `∀ ε > 0, {i | ε ≤ ‖q i‖}.Finite`, and
2. `∀ i ≠ j, ∀ a > 0, q i ≠ a • q j`,

the module constructs, without countability, enumeration, supplied charts/corridors,
desired centers, or a circular local-finiteness hypothesis:

* `exists_regular_ray_family : ∃ R : ι → RegularRayChart P 3`,
  `(R i).center = q i`, `range (R i).F ⊆ {x | ‖x‖ < 3‖q i‖}`, pairwise disjoint whole
  ranges, and `LocallyFinite (fun i => range (R i).F)`;
* `exists_anchored_family : ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ι`,
  `A.p = q`, `A.U i ⊆ {x | ‖x‖ < 3‖q i‖}`, pairwise disjoint `A.U i`, and
  `LocallyFinite A.U`;
* `exists_anchored_family_nat`: the same producer at `ι = ℕ` for the original consumer
  (an instantiation, no extra hypothesis);
* `exists_controlled_corridors`, `locallyFinite_stems`, `center_mem_stem`,
  `isClosed_stem`, `disjoint_stems` as the reusable punctured-stem layer;
* nonvacuity: `empty_index_nonvacuous` (empty index), `fin_two_nonvacuous` and
  `fin_two_anchored_nonvacuous` (the two distinct coordinate directions `e0`, `e1`,
  with `twoPoint_separated`).

No `sorry`/`admit`/`sorryAx`, no custom axiom, no `unsafe`/`partial`/`implemented_by`,
no weakened output, no changed centers: `A.p := q` definitionally and every `R i`
center is proved equal to `q i`.

## Argument

The index is used pointwise only.  For `x ∈ P`, the neighborhood
`{y | ‖x‖/2 < ‖y‖}` can meet `stem (q i)` only when `‖q i‖ ≥ ‖x‖/4`; hypothesis 1 at
`ε = ‖x‖/4` bounds the candidate indices by a finite set, so the stems are locally
finite for arbitrary `ι`.  Stems are closed in the punctured space (the deleted zero is
the only ambient closure point), and hypothesis 2 separates them pointwise.  The accepted
`DS003CorridorsReview.exists_locallyFinite_disjoint_open_thickenings` then produces open
corridors with `closure (O i) ⊆ {‖x‖ < 3‖q i‖}`, pairwise disjoint closures, and local
finiteness.  The accepted
`PureEndCorridor.exists_regular_in_radial_corridor` produces one actual
`RegularRayChart` inside each corridor.  Ranges are contained in their corridors, so
whole-range disjointness and local finiteness transfer, and the radial bound follows
from `O i ⊆ closure (O i)`.  The literal anchored family is assembled directly from the
chart fields with `p := q` and proved center normalization; no new geometric input is
assumed.

## Attribution

The Nat-indexed stem/corridor/chart derivation is Codex's, and this module is a fresh
arbitrary-index re-derivation/recompilation, not a claim of inventing the Nat proof:

* `punctured_radial_stem_family/sources/PuncturedRadialStemFamily.lean`,
  SHA-256 `a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9`,
  author commit `89cc0a37998e96aceb0e9308c29edaf160a1a5b7`;
* `punctured_regular_ray_family/sources/PuncturedRegularRayFamily.lean`,
  SHA-256 `07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f`,
  author commit `2cd172367e393581bce5b6269c93685315153815`.

Neither pending Nat-family module is imported; the only non-Mathlib proof imports are
the accepted `PureEndCorridor` and `DS003CorridorsReview` (with their inherited literal
structures).

## Verification evidence (`evidence/`)

The immutable author receipt is `evidence/verification.json`, SHA-256
`8a99b66a338a948503c88544c596125da74d9950e4ca9db69225d249eda20155` (author evidence,
not independent acceptance).  It records:

* frozen source hash above; compiled twice into **empty** own target prefixes
  `formal_02/objects` and `formal_03/objects`;
* `LEAN_PATH` behind them contains only the frozen accepted prefixes
  `pure_end_corridor_peer/formal_02/objects` and `.../formal_01/old_objects`
  (read-only; no live development or pending Nat prefix);
* both runs exit 0 with **0 warnings**, byte-identical olean SHA-256
  `cf6f21cb91486179578941095c6413d8ae315297b36fbdd84235681727bf5fef`;
* official Lean 4.35.0, executable SHA-256
  `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`;
* actual loader inspected: 5597 modules, all resolved under the two accepted prefixes or
  the new scope target prefix; every loaded `.olean` path hashed in
  `actual-loader.json`;
* all **31** stored/indexed declarations owned by the new module (including the private
  `chartHomeomorph_of_eq_center` and generated `._proof_*`/`.eq_1` names, plus the
  import-generated `PureEndCorridor.radialStem.eq_1`) audited: no axiom/unsafe/partial/
  `implementedBy`, transitive axioms exactly a subset of
  `{propext, Classical.choice, Quot.sound}` (`axioms.txt`, `verification.json`).

That receipt hashes the actual loaded `.olean` files and the five named input objects,
but by itself it does **not** contain a prospective before/after pin of the complete
inherited **source/main/native family**.  A current-only re-hash of those files would be
only an after-the-fact postcheck, not before-run evidence.

## Prospective provenance lock (`formal_04/`, separate author receipt)

To close exactly that contract gap for the same frozen source, one additional
empty-prefix run was performed, and only for provenance.  It did not re-derive the
theorem, did not change the source, and did not touch `formal_01`, `formal_02`, or
`formal_03`.  The fresh target object is again
`cf6f21cb91486179578941095c6413d8ae315297b36fbdd84235681727bf5fef`, identical to
formal_02/03.

Coverage of the **complete actually selected** inherited closure, identified from the
exact accepted PureEnd/DS003 source-object ledgers:

* **5594** inherited pairs from
  `pure_end_corridor_peer/formal_02/inherited-source-object-pairs.json` (the accepted
  PureEndCorridor peer ledger);
* **1** accepted fresh `PureEndCorridor` pair from the same peer gate;
* **1** exact `Mathlib.Topology.EMetricSpace.Paracompact` source/object/native-family
  pair from `centered_fresh_reference_gate/fresh_gate_02/inherited-source-object-pairs.json`
  (the frozen bank that the accepted PureEndCorridor peer gate itself pins).  This is
  the only loaded module outside the 5595-module PureEndCorridor closure;
* **1** fresh `GenericPuncturedRayFamily` target.

Thus `5594 + 1 + 1 + 1 = 5597` loaded modules, with **no uncovered module**.
`DS003CorridorsReview` is already an exact entry in the accepted PureEnd ledger:
source SHA-256 `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`
(the accepted DS-003 source) and object SHA-256
`144b27729359f3198838284b8191cc46bfed433f5ba41295406d65c79cac8e13` (the accepted
old-prefix object).  The five named input objects still match the values in
`evidence/verification.json`.

Before the single formal_04 compile, **39,156 controlled paths** were pinned: 5,596
inherited source files, 5,596 inherited `.olean` objects, and 33,535 native-family files
(`.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ir.sig`, `.ilean`; suffix counts
in `formal_04/coverage.json`), plus the accepted ledger/receipt files, the prior evidence,
and the official compiler.  The compile and native all-owned/actual-loader audit then
ran with `LEAN_PATH = formal_04/objects : accepted-new : accepted-old`.  All controls
were re-hashed after the audit: `hashes-before.json` **equals** `hashes-after.json`
(SHA-256 `57f9a2d91f4b3d7b374eed96ddf759d5071e00a349d0d02cc47cfefdf7fc476e`), with
zero object-hash mismatches and zero loader/prior-evidence mismatches.  The formal_04
audit again finds **31** owned declarations, standard-three transitive axioms only, and
strict safe flags.

`formal_04/verification.json` (SHA-256
`043d71b05b92c357e32ecf9373388066a15766caa06e03c132a65f0f88174147`) is the
provenance-lock receipt.  Its full manifests are retained locally at the paths and
hashes recorded in that receipt: `hashes-before.json` / `hashes-after.json`,
`inherited-source-object-pairs.json`, `actual-source-object-pairs.json`,
`native-family-bindings.json`, and `source-object-lock.json`.  The compact
`source-object-lock.json` (all 5,596 inherited source/object hashes) is intended to be
committed; the multi-megabyte raw manifests are retained in the worktree and bound by
the receipt's SHA-256 values.

The gate script `verify_provenance_lock.py` is preserved byte-for-byte with the SHA-256
it pinned during the run (`b61da1674e6b9bc5ead92670ea30af863cb296a7a3a46ecfe4319082c9a2e4a8`).
It completed the compile and audit, then raised a serialization-only `NameError` while
writing the receipt; `finalize_provenance_lock.py` parsed the preserved audit log and
wrote the remaining receipt files **without invoking Lean, recompiling, or re-running
the audit**.  The failure text is preserved in `formal_04/finalize-failure.txt`; this is
a tooling defect after successful evidence collection, not a mathematical or kernel
failure.

This formal_04 receipt is an **author** prospective lock for this one run.  It does not
retroactively convert formal_02/03 into prospective evidence; those remain bound by the
original receipt and its stated limitation.  It is not independent peer acceptance, and
it establishes nothing about a live development prefix or either pending Nat-family
module.

Reproduce the author gates from this directory:

```
python3 verify.py                       # original receipt; refuses nonempty formal_02/03
python3 verify_provenance_lock.py --preflight   # read-only coverage validation
python3 verify_provenance_lock.py       # the one formal_04 compile + audit
python3 finalize_provenance_lock.py     # finalize the preserved formal_04 artifacts
```

`environment.json` records the scope-owned dependency environment.  `formal_01` is a
preserved earlier attempt (`43f2b38f...` object) and is not cited as accepted evidence;
`formal_02`, `formal_03`, and `formal_04` all produce the same `cf6f21cb...` object.

## Open obligations / boundary

* Independent peer review and root integration are outstanding; this is not acceptance.
* No integration wiring/consumer build, no S2 claim, no radialization or homeomorphism of
  original centers, no original-puncture transport, no prescribed whole-hole
  compatibility.
* `human_expert_semantic_confirmation` is not recorded; `full_original_theorem_proved` is
  false.
