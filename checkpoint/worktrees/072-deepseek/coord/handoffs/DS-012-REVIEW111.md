# DS-012-REVIEW111 — independent semantic & statement review

**Target.** `research/git_deepseek/DS-012-ambient-radialization/Chain.lean`, commit `ff7f3cf6`
("DS-012: THE FULL ORIGINAL-CENTER CHAIN COMPILED"; the prompt's `f7f3cf6` — the repo hash is
`ff7f3cf6`). HEAD `d2d61dc9` contains the identical file (`git diff ff7f3cf6 HEAD -- <dir>` is
empty). Source sha256 `402a2b1be10c952614e1db7faa08d2d4361bae0a6cfcfea8b6a7dfafd538143a`, 82 lines.

**Companions read at HEAD.** `ChainPart.lean` (sha256 `4f54b760…`, 53 lines), `WholeOriginalFamily.lean`
(sha256 `2b26b51d…`, 48 lines), plus `Composition.lean`, `LFBackward.lean`, `AmbientRadial.lean` and the
cited external sources.

**Overall verdict: SOUND.** No semantic or statement defect found; the theorem is kernel-checked,
non-circular and non-vacuous. Four non-blocking notes (provenance, under-specified witnesses, scope of
`hbad`, external trust statuses) are in §7.

---

## 1. Audit (receipt and fresh re-run)

Receipt `coord/milestones/DS-012-CHAIN-ALL/20261018T183712Z/` (from `tools/lean_check.py`):

* status `AUTHOR_KERNEL_PASS_PENDING_PEER`, `axiom_audit_exit: 0`, `peer_review_complete: false`,
  `full_original_theorem_proved: false`, `loaded_module_count: 6389`.
* owned declarations: **3** (module `Chain`), `all_owned_count: 3`, each with exactly the allowed
  axioms:

```
DECL Chain DSCenterChain.original_centers_to_charts false false [propext, Classical.choice, Quot.sound]
DECL Chain DSCenterChain.isOpenEmbedding_subtype_chart false false [propext, Classical.choice, Quot.sound]
DECL Chain DSCenterChain.isOpenEmbedding_subtype_val false false [propext, Classical.choice, Quot.sound]
```

* `Chain.olean` sha256 `77f271e81dd659e2a648cd6743af23657819f4292bc1bd82873b717395593666`;
  `all_owned_count` is 3 and the audit rejects `isAxiom`/`isUnsafe`/`isPartial`/`implemented_by` decls.
* The receipt's `source_commit_at_start/end` is `d2e6d6f2`, where `Chain.lean` was not yet committed
  (it was untracked at audit time and committed in `ff7f3cf6`). The binding is the source **sha256**,
  which equals the HEAD file's.

Fresh re-run of the requested command
(`python3 tools/lean_check.py --task DS-012-REVIEW111 --environment coord/handoffs/DS-012-chain-environment.json research/git_deepseek/DS-012-ambient-radialization/Chain.lean`),
evidence `coord/milestones/DS-012-REVIEW111/20261018T183819Z/`:

* identical **3** declarations and identical axioms, exit 0, empty diagnostics;
* source sha256 re-checked as `402a2b1b…`;
* **byte-identical `Chain.olean`: `77f271e81dd659e2a648cd6743af23657819f4292bc1bd82873b717395593666`.**

I furthermore rebuilt `ChainPart.lean` and `AmbientRadial.lean` from HEAD in the same environment and
rebuilt `Chain.lean` against those freshly built oleans; the resulting `Chain.olean` is still
`77f271e8…`. So the theorem is reproducible from the current sources, not only from the cache (see N1).

---

## 2. Exact compiled statement

`#print DSCenterChain.original_centers_to_charts` (type part, verbatim; the pretty-printer elides the
types of `H_M, q, H, T` because they are inferable):

```lean
theorem DSCenterChain.original_centers_to_charts.{u_1, u_2} : ∀ {M : Type u_1} [inst : MetricSpace M]
  [ChartedSpace DSTubeModel.E4 M] [ContractibleSpace M] [T2Space M] {u : DSTubeModel.E4 → M}
  (hu : Topology.IsOpenEmbedding u) {ι : Type u_2} [Countable ι] (f : ι → M),
  Function.Injective f →
    (LocallyFinite fun i => {f i}) →
      {i | f i ∉ DSCenterChain.cell}.Finite →
        ∃ H_M q,
          (∀ (i : ι), u ↑(q i) = H_M (f i)) ∧
            (∀ (i : ι), ‖↑(q i)‖ < DSTubeModel.bound) ∧
              Function.Injective q ∧
                (LocallyFinite fun i => {q i}) ∧
                  ∃ H T,
                    (∀ (i : ι), (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
                      (LocallyFinite fun i => (T i).tube) ∧ ∀ (i j : ι), i ≠ j → Disjoint (T i).tube (T j).tube
```

With the existential types written out (they are the source's, lines 34/39/40–41: `H_M : M ≃ₜ M`,
`q : ι → DSTubeModel.P0`, `H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0`,
`T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart ({u 0}ᶜ : Set M) 3`):

```lean
∀ {M} [MetricSpace M] [ChartedSpace DSTubeModel.E4 M] [ContractibleSpace M] [T2Space M]
  {u : DSTubeModel.E4 → M} (hu : Topology.IsOpenEmbedding u) {ι} [Countable ι] (f : ι → M),
  Function.Injective f → LocallyFinite (fun i => {f i}) → {i | f i ∉ cell}.Finite →
  ∃ H_M : M ≃ₜ M, ∃ q : ι → DSTubeModel.P0,
    (∀ i, u ↑(q i) = H_M (f i)) ∧ (∀ i, ‖↑(q i)‖ < DSTubeModel.bound) ∧
    Function.Injective q ∧ LocallyFinite (fun i => {q i}) ∧
    ∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0,
      ∃ T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart ({u 0}ᶜ : Set M) 3,
        (∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
        LocallyFinite (fun i => (T i).tube) ∧ ∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube
```

`cell` unfolds to `u '' (Metric.ball 0 DSTubeModel.bound ∩ ({0}ᶜ : Set E4))` and
`DSTubeModel.bound = 5/16` (both checked by `#print` from the loaded oleans against
`ChainPart.lean:16–17` / `AmbientRadial.lean`).

---

## 3. Hypotheses — SOUND

| requirement | verdict |
|---|---|
| no supplied `H_M`, `q`, `H`, `T` | **SOUND.** All four are existentially produced (Chain.lean:34, 39, 40–41). The only supplied geometric datum is the open chart `u : E4 → M` (`hu`), which names the puncture `u 0` and is needed to transport charts to `M`; it is not the desired answer. |
| no circular local-finiteness hypothesis | **SOUND.** `hLF` is only `LocallyFinite (fun i => {f i})` on the *given* original centers. The local finiteness of `q` (`hLFq`, Chain.lean:56–75) and of the tubes (`hlfT`) are **derived**. |
| only `[Countable ι]` | **SOUND.** No `Fintype`, `DecidableEq`, or finiteness of `ι`. |
| `hbad` finite only | **SOUND.** Exactly `{i \| f i ∉ cell}.Finite` (Chain.lean:33), the compression theorem's hypothesis at `E = cell`; no pointwise membership is assumed. |
| `cell` avoids the puncture | **SOUND.** `cell = u '' (ball 0 5/16 ∩ {0}ᶜ)` excludes `0` in the preimage, and `u` is injective, so `u 0 ∉ cell`; `coordsOfCell` extracts the `{0}ᶜ` component, so `q i ∈ P0` (ChainPart.lean:34–39). `isOpen_cell` uses only `hu.isOpenMap` plus `Metric.isOpen_ball` and `isOpen_compl_singleton` (no extra hypotheses beyond `hu`); `cell_nonempty` uses only `bound_pos` and `e0_ne_zero`. |
| coordinates tied to `H_M (f i)` | **SOUND.** `hval : ∀ i, u ↑(q i) = H_M (f i)` is an exact equality (Chain.lean:49, from `coordsOfCell_val`, ChainPart.lean:49–51); `hball` and `hinj` are derived from it and from `H_M`/`f` injectivity (Chain.lean:50–55). |
| no hidden movers | **SOUND.** `H_M` comes from `exists_original_center_compression`; nothing about its support or the good-center fixing is assumed or needed. |

---

## 4. Conclusion strength — SOUND

* **Whole tubes, not truncated.** `RegularRayChart.tube r = Set.range (fun x : ↥(HalfSpace 3) => r.F x.1)`
  with `HalfSpace 3 = {p : ℝ × E3 | 0 ≤ p.1}` (structure at
  `research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean:555,570`). Thus the tube is
  the image of the **entire** closed half-space under the open embedding `F` of all of `ℝ × ℝ³`; there is
  no radial or transverse truncation. Properness of the half-space restriction is a field of the
  structure (`properHalf`), so each `T i` really is a proper ray chart, and its centre is
  `F (1,0)` (`center`, line 606), which lies in the tube.
* **Local finiteness of the tube family is genuine.** `WholeOriginalFamily.lean:40` obtains it from
  `hLF'` (the producer's local finiteness of the *full* chart ranges) by `LocallyFinite.subset`
  (`hsub : tube ⊆ range F`), and `PunctureClosedMargin.transport_family_geometry`
  (`PunctureClosedMargin.lean:144–167`, peer-reviewed) transfers it through the closed-margin embedding
  `punctureMap u hu`. It is not assumed.
* **Disjointness of whole tubes.** `(∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube)` — the whole tubes,
  not sub-tubes; obtained from the producer's disjoint full ranges (`WholeOriginalFamily.lean:41–43`) and
  preserved by the injective `punctureMap` (PunctureClosedMargin.lean:162–167).
* **Centre formula is exact.** `transportRegularRayChart_center` is `rfl`
  (PunctureClosedMargin.lean:125–128), so
  `(T i).center = punctureMap u hu ((R i).center) = punctureMap u hu (H (q i))`
  (`WholeOriginalFamily.lean:31–35`); this is literal equality in the subtype `{u 0}ᶜ`, not a retraction.
* Local finiteness and disjointness are stated in the open subspace `{u 0}ᶜ` (open because `M` is T2,
  hence T1); hence they also hold for the image family in `M`, so this is not a weakening.

---

## 5. Dependency use — SOUND (verified from the proof terms, not only imports)

`#print` of the proof terms confirms the following calls are actually in the term:

* `OriginalCenterCompression.exists_original_center_compression f hf hLF cell (isOpen_cell hu)
  (cell_nonempty hu) hbad` — `Chain.lean:45–47`; source
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_center_compression/OriginalCenterCompression.lean:13–24`.
  It supplies `H_M : M ≃ₜ M` with `∀ i, H_M (f i) ∈ cell` (and, unused here, compact support and
  fixing of good centres).
* `DSCompose.whole_original_family hu q hinj hLFq (fun i => …)` — `Chain.lean:76–79`; statement
  `WholeOriginalFamily.lean:12–23`. Its own proof calls:
  * `DSCompose.end_to_end_unit_ball` — `WholeOriginalFamily.lean:24`, statement
    `Composition.lean:34–54`, which itself calls
    `GenericPuncturedRayFamily.exists_regular_ray_family` — `Composition.lean:49` (DS-015's producer,
    source `…/DS-015-generic-punctured-family/sources/GenericPuncturedRayFamily.lean:151`), and
    `DSTubeModel.exists_ambient_radialization_core` (DS-012 route, `AmbientRadial.lean`);
  * `PunctureClosedMargin.transport_family_geometry u hu 1 R hR hLFtube hdisjtube` —
    `WholeOriginalFamily.lean:44–45`; statement and proof
    `…/puncture_closed_margin_transport_peer/sources/PunctureClosedMargin.lean:144–167`
    (independent peer status: `INDEPENDENT_SEMANTIC_AND_FRESH_ALL_OWNED_REVIEW_PASS`). The transported
    charts are built at `WholeOriginalFamily.lean:29–30` with
    `PunctureClosedMargin.transportRegularRayChart` (PunctureClosedMargin.lean:110–123).
* `LocallyFinite.image_homeomorph'` and `LocallyFinite.preimage_openEmbedding` — `Chain.lean:58–59`,
  from `workers/LFBackward.lean:21–26` / `:8–19` (declarations in the DS-012-WORKERS receipt).

So all three claimed dependencies are genuinely used, and the DS-012 route (`AmbientRadial`) plus
DS-015's producer are used by the called producer rather than assumed.

---

## 6. Gaps, choice, vacuity — SOUND

* **`cell`'s openness proof** needs nothing outside the hypotheses: `hu.isOpenMap` (from
  `IsOpenEmbedding`), `Metric.isOpen_ball`, and `isOpen_compl_singleton` (instance for `E4`).
* **`Classical.choose` is used soundly.** `coordsOfCell` (ChainPart.lean:34–39) chooses a witness from
  `y ∈ u '' S`; `Classical.choose_spec` gives both `choose ∈ S` and `u choose = y`, and `S` contains the
  `{0}ᶜ` component, so the result is a genuine `P0` element. Choice produces data under an existential;
  the theorem's conclusion is itself an existential, so this is sound (it is one source of the
  `Classical.choice` axiom, the other dependencies being classical as well).
* **No `sorry`/`admit`/custom axiom** in the reviewed DS-012 files (scan); `collectAxioms` of the theorem is
  exactly `[propext, Classical.choice, Quot.sound]`, which also rules out `sorryAx` anywhere in the
  transitive proof term.
* **The theorem is not vacuous.** Take `M = E4`, `u = id` (open embedding), any finite injective `f`
  with values in the punctured ball `‖·‖ < 5/16`; then `hLF` holds (finite family), `hbad = ∅`, and all
  hypotheses are met; the conclusion supplies a real `T` family of whole proper ray charts. The theorem
  is also a single ambient `H_M` for all indices.
* **No circularity or mis-statement found** connecting `cell`, `q`, `H`, `T`: `q` is defined from
  `H_M (f i)`, `H` and `T` from `q`, and the stated centre formula is the one the producer returns.

---

## 7. Non-blocking notes

**N1 — dependency-cache provenance (hygiene, not semantics).** The scoped driver loads the DS-012
dependencies from `.lake/collaboration/DS-012-deps/objects`; it does not rebuild them, and the receipt
itself records `dependency_cache_hash_lock: "Not provided by this scoped driver"`. Two files in that
cache do not match the object hashes of their own saved receipts:
`ChainPart.olean` is `726fed06…` (a fresh build from HEAD `ChainPart.lean`, sha `4f54b760…`, gives
`0cc8a3e1…` = the DS-012-CHAIN1 receipt), and `AmbientRadial.olean` is `c404f587…` (a fresh build from
HEAD `AmbientRadial.lean`, sha `7170fb02…`, gives `9c1e004d…` = the DS-012-CERT receipt). Neither
`726fed06` nor `c404f587` appears in any receipt saved in this worktree's `coord/milestones`. This is immaterial for the reviewed statement:
`#print`/`#check` of every declaration Chain uses from those modules (`cell`, `coordsOfCell`,
`coordsOfCell_val`, `coordsOfCell_mem_ball`, `isOpen_cell`, `cell_nonempty`,
`exists_ambient_radialization_core`, `generic_hypotheses`, `image_range_bound`, `bound`, `boundSet`,
`posRay`) matches the HEAD sources exactly, and rebuilding `Chain.lean` against the freshly built
dependencies still yields the receipt's `Chain.olean` `77f271e8…`. The other cached dependencies do match
their receipts: `Composition` `a141927f…`, `WholeOriginalFamily` `5618e685…`, `LFBackward` `d4effeac…`,
`PunctureClosedMargin` `436f5acb…`, DS-015 `GenericPuncturedRayFamily` `cf6f21cb…`, DS-010
`FinitePointCell` `55a4f758…`.

**N2 — the statement under-specifies the witnesses.** `∃ H_M : M ≃ₜ M` (line 34) does not record the
compact support / good-centre fixing that the compression theorem provides, and
`∃ H : DSTubeModel.P0 ≃ₜ DSTubeModel.P0` (line 39) does not record the radialization clauses (fix the
bound exterior, keep centres inside the bound, disjoint rays, finite superlevels) that the witness from
`exists_ambient_radialization_core` actually has. These clauses are not needed for the stated tube
conclusions, and the proof does obtain witnesses with them, so this is a weaker (not false) statement.
If a downstream consumer needs `H`'s radialization properties, the theorem must be strengthened.

**N3 — `hbad` scope.** `hbad : {i | f i ∉ cell}.Finite` is exactly the compression interface at
`E = cell` and is non-circular. It is automatic when `M` is compact (or `ι` finite) but is a genuine
restriction in the non-compact case: all but finitely many original centres must already lie in the
fixed punctured chart ball. The theorem is a conditional chain lemma, not an unconditional DS-012
statement; the receipt itself sets `full_original_theorem_proved: false`.

**N4 — external trust statuses.** The chain is kernel-clean, but its truth rests on peer artifacts with
unequal status: `PunctureClosedMargin` is an independent non-author PASS; `OriginalCenterCompression` is
author-verified only (`nonauthor_peer_of_this_new4_claimed: false`); DS-015's
`GenericPuncturedRayFamily` is `AUTHOR_KERNEL_PASS_PENDING_PEER` (`peer_review_complete: false`, and its
`ROOT_INTAKE.json` records `proof_accepted: false` after a step-limit, with the intake note that the
source was independently reviewed in a Codex DS-015 peer); DS-010 `FinitePointCell` is
`AUTHOR_KERNEL_PASS_PENDING_PEER` (the compression postcheck cites root DS-010 L1 commit `963e6ce`).
The Lashof `RegularRayChart` *definitions* are loaded from `pure_end_corridor_peer/formal_01/old_objects`;
the printed `RegularRayChart`/`HalfSpace`/`tube`/`center` definitions match
`AnchoredTubeGeometry.lean:555,570,606`. None of this contradicts the theorem; it delimits what "SOUND"
can mean here (kernel-sound relative to those statements).

---

*Scope statement.* This review inspected the semantics and the statement only; it did not modify,
commit, or rebuild any tracked source. Audit outputs are under
`coord/milestones/DS-012-REVIEW111/20261018T183819Z/`.
