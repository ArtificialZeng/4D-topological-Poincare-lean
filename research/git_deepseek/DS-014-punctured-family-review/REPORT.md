# DS-014 independent punctured-family review

Status: **INDEPENDENT PASS — scoped DS-014 review only**.
Reviewer: DeepSeek proof engineer `<deepseek@local.invalid>`.
Worktree: `/Users/zeng/Lean4D-worktrees/deepseek-5`.
Branch: `agent/deepseek-5`. Base HEAD at review start: `6379e11bad379aaa362789551fdcc637d3d0a1b7`.
Root integration, global family assembly, original-hole transport and the full
Poincare theorem are **not** claimed here.

## 1. Exact reviewed inputs and authorship

Both modules were authored by **Codex**; this review copied their bytes unchanged
for independent compilation and claims no authorship of the proofs.

| Module | Author | Source commit | Source SHA-256 | Lines | Author FINAL receipt |
|---|---|---|---|---|---|
| `PuncturedRadialStemFamily.lean` | Codex | `89cc0a37998e96aceb0e9308c29edaf160a1a5b7` | `a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9` | 172 | `b783975edc81d13bc80e77dcc2bf3eca4af00e2dc462ea7bd95b39a6dd16ea05` |
| `PuncturedRegularRayFamily.lean` | Codex | `2cd172367e393581bce5b6269c93685315153815` | `07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f` | 87 | `3db7e2c64eef5b72168e38290a5a3b6d1e38a4027ff3b2542b1251027fc009dd` |

The copies under `sources/` are byte-identical to the frozen author files at
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_radial_stem_family/sources/PuncturedRadialStemFamily.lean`
and
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_regular_ray_family/sources/PuncturedRegularRayFamily.lean`.
No source, author input, other worktree, shared registry, model setting or agent
was changed by this review.

## 2. Closure-round identity check (no new compile)

`evidence/identity-check.json` (SHA-256 `0f51e1dadfa6613fce2c3e29f7ae7a40dd79ebb975ee167f996c1ba77f24fdaf`)
records the final bounded identity pass. It invoked **no Lean compiler** and did
**not** rerun the gate. It reconciled:

- both source files against the contract hashes, line counts and the author
  frozen copies above;
- both run001 fresh object/ilean pairs against `compile-runs.json` and
  `provenance-closure.json`;
- the recorded compile logs (both 0 bytes), `all-owned-run.json` and
  `all-owned-summary.json`;
- `actual-loader.json` (5598 modules, both targets resolving to this scope's
  fresh objects), `stem-loader.json` (4861 modules), `gate-status.json`, the
  read-only before/after manifests and the empty 277-reference overlap;
- the official compiler: `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`,
  Lean 4.35.0 arm64-apple-darwin, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (hash/version inspection only).

No exact artifact changed during this closure round. The two fresh compiles were
executed in **run001** of this review; **run002 and this closure round executed no
compile**.

### Native-manifest digest: both observations preserved

The native-family manifest contains 33533 unique `{path, sha256}` rows. Encoding
those rows exactly as JSON objects,

```
sha256(json.dumps(rows, sort_keys=True, separators=(',', ':')))
```

yields

```
15ccee3b89a8959a2add87a6205fefa3449bae698cdff3300263f16d4f2087c8
```

which is exactly the recorded digest in
`evidence/native-family-manifest.json` and `evidence/provenance-closure.json`.
An earlier recomputation that encoded each row as the array `[path, sha256]`
produced a different serialization digest,
`5dc97f25824968439ab483349f59ee8cfe2ed67ff84e8148b8bf1516e0cc115c`.
That was a serialization difference, **not** evidence drift. The mapping-row
digest and the frozen bindings are the accepted control; this is not an
unresolved provenance issue.

## 3. Fresh kernel/provenance gate (run001, not rerun)

`gate.py` (SHA-256 `c9818d23e7482c54139c2ffac0e36a726a2a055c9c378c1b9a81e07b74c5a1c1`)
compiled the complete modules stem-first into an empty scope-owned prefix, with
only the two accepted read-only peer prefixes behind it and no author target
prefix on `LEAN_PATH`.

| Check | Recorded result |
|---|---|
| Fresh compile 1: stem | exit 0, 0 warnings, empty log; object `220f4ecf315b215669c74f7943498aea79cb1148c09711dd948645bcf224a7a5`, ilean `396736765c37acd3eb6dfdc40a4c9c3485fbe800346d77ec33e895dd53790725`; matches author object |
| Fresh compile 2: ray | exit 0, 0 warnings, empty log; object `1cbc3d25bd542fcfa2e552dd089458a9d33be314793d00fe619e45aaae5db965`, ilean `2104efc7c0e9974a32958cc95888c895bf4a2a1b2c816da15116ca5ca701497e`; matches author object |
| Source diagnostics | zero for both (also no `sorryAx` / sorry diagnostic) |
| Owned declarations | 21 stem + 6 ray = **27**, stored = indexed for both |
| Name-level counts | stem: 7 private, 11 internal-detail, 10 public; ray: 1 private, 1 internal-detail, 5 public (categories overlap; all 27 names audited) |
| Safety flags | no axiom/unsafe/partial declarations; all strict safe |
| Transitive axioms | every declaration exactly within `propext`, `Classical.choice`, `Quot.sound` |
| Actual loader | **5598** modules; stem-only intermediate loader 4861; both targets load from this scope's fresh prefix |
| Native family | **33533** unique files, all 33533 verified against frozen bindings, 0 unbound |
| 277-reference safety-exception overlap | reference set 277, actual loader 5598, overlap **empty** |
| Read-only prefixes | before = after; `formal_02/objects` digest `34a2b20589597a8f0d47bef7340bf461fd4f67fb6bcfea0e159d49c6e5232720` (2 files), `formal_01/old_objects` digest `ae1d3afcd13a3d8efbd5ecd349019cee84fecdd4218ea75b6879b9b81b589379` (37182 files) |
| Gate status | `INDEPENDENT_KERNEL_PROVENANCE_GATE_PASS` |

The gate did not use `tools/lean_check.py`, because that tool writes under
`coord/milestones` and `.lake` outside this task's write scope. Its audit logic
was replicated in `gate.py`; no `lean_check.py` PASS label is claimed. The gate
also records `new_reference_builds: 0`, `author_target_prefixes_on_lean_path:
false`, `review_commit_claimed: false` and `root_integration_claimed: false`.

## 4. Semantic verdict

**PASS**, for the exact quantified statements in the two modules and the task
contract. The obligation-by-obligation argument is in `SEMANTIC_REVIEW.md`.
In summary:

- `stem q = (0,2] • q` is closed **in P0 = R4 \ {0}** because it is the
  P0-trace of a compact ambient segment whose only missing point is the deleted
  zero; `locallyFinite_stems` uses the positive-norm superlevel hypothesis, and
  `disjoint_stems` uses the positive-ray separation hypothesis.
- `exists_controlled_corridors` applies the accepted DS003 L1 theorem to the
  actual stems and open norm balls of radius `3‖q_n‖`; it produces open corridors
  containing the whole stems, with disjoint closures, local finiteness, and
  closure inside the stated bound. No corridor is supplied as an input.
- The ray module constructs the actual `RegularRayChart P0 3` family with the
  original centers; the **whole** chart range `range (r n).F` lies in the
  corridor, has the bound, has pairwise disjoint ranges, is locally finite, and
  is nonempty. `assemble` obtains the chart from
  `PureEndCorridor.exists_regular_in_radial_corridor` for each produced corridor,
  not from a desired-chart certificate.
- `exists_anchored_family` fills the literal unchanged
  `LashofTubeAssembly.AnchoredFlatChartFamily P 3 ℕ`; the full-domain local
  finiteness is passed to `toAnchoredFlatChartFamily`, and the returned `A.p`
  fields are the original `q n`.
- The explicit infinite calibration is the actual
  `q_n = (a, a², 0, 0)`, `a = 1/(n+1)`, with all charts centered there and
  nonempty; it is not an empty fixture.
- There is no arbitrary-index claim (the producers are `ℕ`-indexed), no supplied
  ideal chart/corridor/original-hole/S2 transport, and no ambiguity between
  local finiteness in P0 and in all of R4.

Accepted prerequisites were confirmed on the accepted integration history:
DS003 L1 `d5dd0eb88af8f6919b122ad35028ce7003b3a15e` (alias
`DS003CorridorsReview`, source SHA `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`,
object SHA `144b27729359f3198838284b8191cc46bfed433f5ba41295406d65c79cac8e13`)
and PureEndCorridor L1 `b8fb3f3fbc2e1e1448144fcf01682737bda731b0` (source SHA
`b6bd84f670bc55a20d95c6f40f1a538177b73fa02c3106d6391e6c02b2dc15c6`,
object SHA `46db24116d4964f7f7697938a41665b77ed6438165f8b19541e814b9a1259c6d`).
The source and object hashes of both prerequisites are also recorded in
`evidence/provenance-closure.json`.

## 5. Scope boundary

This PASS establishes only the two reviewed module interfaces: closed/disjoint/
locally finite punctured radial stems, actual bounded open corridors from DS003,
the conditional actual regular-ray and anchored-family producers, and the
explicit infinite calibration. It does **not** establish a global original-center
family, ambient radialization, transport of an original manifold or hole, a
whole prescribed-hole family, S2, or the Freedman topological 4D Poincare
theorem. It is not a self-integration or root acceptance. Root decides
integration after its own check.

## 6. Evidence map

| Artifact | SHA-256 | Retention |
|---|---|---|
| `sources/PuncturedRadialStemFamily.lean` | `a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9` | committed |
| `sources/PuncturedRegularRayFamily.lean` | `07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f` | committed |
| `gate.py` | `c9818d23e7482c54139c2ffac0e36a726a2a055c9c378c1b9a81e07b74c5a1c1` | committed |
| `evidence/AllOwned.lean` | `a5d3d7449f8c7ae328a18faff5f150c21e964719b27a463f02eaa078363e007b` | committed |
| `evidence/gate-status.json` | see `LOCAL_EVIDENCE_INDEX.json` | committed |
| `evidence/compile-runs.json` | see `LOCAL_EVIDENCE_INDEX.json` | committed |
| `evidence/all-owned-summary.json` | see `LOCAL_EVIDENCE_INDEX.json` | committed |
| `evidence/identity-check.json` | `0f51e1dadfa6613fce2c3e29f7ae7a40dd79ebb975ee167f996c1ba77f24fdaf` | committed |
| `evidence/native-family-manifest.json` | `d3761392b96d204c5fbb56c94af529bee7203645ee451c429e14cbb4fc94d1c2` | local-only, indexed |
| `evidence/provenance-closure.json` | `82919536f18d6eff4be5901e832de3115c54c620a084581c0c441ef2a2e01e33` | local-only, indexed |
| `evidence/actual-loader.json` | `94ae652bd88f23e8e8b8b7e7b65a7499d809ee3b67dbe4406adcec7882443f57` | local-only, indexed |
| `fresh/logs/all-owned-audit.log` | `5e61e9b6d76fd3b37f3247d0d98bb35a0449ef2232eb67c5fa7c5189ec0a96ac` | local-only, indexed |
| `fresh/objects/*` | in `evidence/provenance-closure.json` | local-only, indexed |

`LOCAL_EVIDENCE_INDEX.json` gives exact absolute paths, byte sizes and SHA-256
for every large locally retained ledger, log and fresh object. The committed
receipts are small JSON/Markdown/Lean/Python files; the multi-megabyte native and
provenance ledgers remain in this worktree and are bound by hash.

## 7. Reproduction

The run001 reproduction command was `python3 gate.py` from this scope, with the
official compiler above. It recompiles both modules into an empty prefix,
rebuilds the loader/owned/native/read-only evidence, and rewrites
`evidence/gate-status.json`; it was intentionally **not** rerun for this
closure. The exact compile argv is recorded in `evidence/compile-runs.json`.
`READ_ONLY` peer prefixes are recorded in `evidence/provenance-closure.json`.

Review commit: recorded in `HANDOFF.md` after the scoped review commit; root
integration is pending.
