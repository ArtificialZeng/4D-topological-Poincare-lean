# CL-003-DESIGNAMBIENT — build record and handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `dea823ef`. Proof commits `19af4a5c`
(module 1) and `063f21a3` (modules 2 and 3).

## Sources and commands

| File | Lines | sha256 | Commit |
|---|---|---|---|
| `DesignCoreBoundary.lean` | 216 | `016bff70185bc52f90d1fd6220c50a542eae438b5e92d8e89bf46ce3ba320cc5` | `19af4a5c` |
| `DesignProperQuotient.lean` | 107 | `b078de964a414618e6716d49de93b29cb37a20ba4f1c8cd3f3b8170a19c1a0d6` | `063f21a3` |
| `DesignAmbientEquivalence.lean` | 184 | `1bc078c74ce12bbdfeae1e830c56ff77c73006fe7c1e2587643a36452b0ae76d` | `063f21a3` |

- Author compiles: `leancheck.sh` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`), exit 0, zero errors, zero warnings: `compile-proper-run-01.txt`,
  `compile-ambient-run-01.txt`; module 1 in `design-core-boundary-build/`.
- Independent audit from the compiled objects: exit 0, no `sorryAx` (`axcheck-run-01.txt`). Every terminal uses
  only `propext`, `Classical.choice`, `Quot.sound`.

## Results

- Module 1 (`19af4a5c`): `lemma81_root_disk`, `nearHomeomorphismRel_core_frontier`, `supportedIn_core`, with
  `stage_one_subset_interior` proved from the actual nesting and charts.
- Module 2 material (`063f21a3`): `isClosedMap_of_modulus` (generic closedness criterion);
  `isClosedMap_collapseMap` (explicit single-set collapse); `isClosedMap_whQuotMap`.
- Module 3 (`063f21a3`): `exists_homeomorph_glue_rel` (generic gluing on the closed piece `K`, continuous inverse
  from `glue_homeomorph`, `h = π` off `K` and on `A`).
- **Unconditional for the actual single Whitehead continuum**: `Whitehead.exists_homeomorph_whQuot`, for every
  `ε > 0` a homeomorphism `h : Ambient ≃ₜ WhQuot`, `ε`-close to `whQuotMap`, with `h = whQuotMap` off
  `wStage 0 = solidTorus 2` and on `relPlane`; and `Whitehead.nearHomeomorphism_whQuotMap`.
- **Ramified design, conditional**: `DesignTree.exists_ambient_homeomorph_of_isClosedMap (hclosed : IsClosedMap
  (D.designQuotMap e he))`, the packet's exact output under that explicit hypothesis.

## Module 2 for the design: invalid as specified, with a validated fix

- Finding (also in `ACK.md`): `designQuotMap` is built from `Classical.choose` witnesses whose recorded properties
  (1-Lipschitz, surjective, fibre law) do not imply closedness. Example: `ℕ` with the discrete metric onto
  `{0} ∪ {1/n}` is 1-Lipschitz and bijective but not closed. So `IsClosedMap` of the SAME map cannot be proved from
  the current definitions.
- Fix: `PROPOSED-DesignQuotient-lowerbound.diff`, 57 changed lines in `DesignQuotient.lean` only. It adds the
  conjunct `∀ x y r, r ≤ dist x y → (∀ C ∈ l, r ≤ infDist x C) → r ≤ dist (π x) (π y)` to `exists_finiteCollapse`,
  and the matching one to `exists_depthCollapse` and `depthMap_spec`, all proved by the same induction. It also adds
  `torus_zero_eq` and `designQuotMap_lowerBound : min 1 (min (dist x y) (infDist x (D.stage e 0))) ≤
  dist (π x) (π y)`. The construction and the names are unchanged. Corrected wording, per root: the statements of
  `exists_finiteCollapse`, `exists_depthCollapse` and `depthMap_spec` gain one conjunct, and the chosen witnesses
  `depthY`, `depthMap`, hence `designQuotMap`, change definitionally. All other statements are unchanged.
- Validation (`patch-test-run-01.txt`, scratch only, nothing applied):
  - the patched file compiles with exit 0;
  - `DesignCompactCore`, `DesignCoreBoundary`, `DesignProperQuotient` and `DesignAmbientEquivalence` recompile
    UNCHANGED against it, each with exit 0 and no errors or warnings;
  - `PROPOSED-end-to-end.lean.txt` then proves `isClosedMap_designQuotMap`, `exists_ambient_homeomorph` (the packet's
    exact output, unconditional) and `nearHomeomorphism_designQuotMap`, with exit 0 and standard three axioms.
- Decision: resolved by the user's explicit authorization, recorded below; the diff is applied in `6a29c34a`.

## Not claimed

Identification with an arbitrary Casson handle; the remaining parts of Theorem 8.1; DET; the main theorem.

## Update — patch applied under the user's authorization (proof commit `6a29c34a`)

Authorization, given by the user in the Claude Desktop chat on 2026-10-19, verbatim:

> I authorize applying design-ambient-build/PROPOSED-DesignQuotient-lowerbound.diff to DesignQuotient.lean now,
> recompiling the chain, and adding the unconditional design theorems; record this authorization in the handoff.

What was done:

- `git apply` of `PROPOSED-DesignQuotient-lowerbound.diff`. The result matched the scratch-validated file byte for
  byte (sha256 `025c0338…`). One docstring bullet was then added, a comment-only change. The definitional term of
  `designQuotMap` from `a9d37700` is superseded. The three collapse lemmas gain one conjunct (provenance
  correction below); every other statement is unchanged.
- New theorems:
  - `DesignTree.isClosedMap_designQuotMap` in `DesignProperQuotient.lean`;
  - `DesignTree.exists_ambient_homeomorph`, the packet's exact output, now unconditional;
  - `DesignTree.nearHomeomorphism_designQuotMap`;
  - `nearHomeomorphism_designQuotMap_uniformTree_model`, model nonvacuity with the identity chart.
- Chain recompiled in dependency order: `DesignQuotient`, `DesignCompactCore`, `DesignCoreBoundary`,
  `DesignProperQuotient`, `DesignAmbientEquivalence`. Each has exit 0 and zero errors or warnings
  (`compile-chain-run-02.txt`). Independent audit from the compiled objects (`axcheck-run-02.txt`): exit 0, no
  `sorryAx`, and all 12 terminals use exactly `propext`, `Classical.choice`, `Quot.sound`.

| File | Lines | sha256 |
|---|---|---|
| `DesignQuotient.lean` | 262 | `0a94b3558d2590b13e3f517740f61e1bc7293cc09aab5c7b340f12c06703bc19` |
| `DesignProperQuotient.lean` | 134 | `f03ed33abc441b11bc06cbca951dc07691a889b3bea200d18d17f748b68c362f` |
| `DesignAmbientEquivalence.lean` | 209 | `6ac65c8d335cad3f79c07beb55bfb5eeb8337af44a778b9d1b3240fa1ba63d76` |

Scope: CL-003-DESIGNAMBIENT is now complete for the modeled ramified design, for every metric `X` and root chart
`e` with `solidTorus 2 ⊆ e.source`. Identification with an arbitrary Casson handle, the remaining components of
Theorem 8.1, DET and the main theorem are NOT claimed.

## Provenance correction and root's decision (integration `01ae2ccc`, `coord/dispatch/claude-design-ambient/LOWER_BOUND_DECISION.md`)

- Root independently authorized the same scoped repair, so the patch carries both the user's authorization in chat
  and root's dispatch decision. Root asserts no mathematical acceptance by that decision.
- Corrected description: `exists_finiteCollapse`, `exists_depthCollapse` and `depthMap_spec` acquire stronger
  conclusions, and their chosen witness definitions change. They are not literally unchanged, and the earlier
  wording "every existing statement unchanged", in `ACK.md` and in the first version of this file, was wrong on that
  point. Unchanged are the geometric fibres, the metric product construction, and the statements of
  `designQuotMap_eq_iff`, `continuous_designQuotMap`, `surjective_designQuotMap`,
  `definingSequenceData_designQuotMap`, `shrinkableRel_designQuotMap`, `exists_designQuotient_ambient` and all
  downstream terminals.
- Compatibility projections are not needed. A search of every worktree finds the three lemmas used only inside
  `DesignQuotient.lean`, plus a docstring in `DesignCoreBoundary.lean`, which was corrected in `703fb060`.
- Receipts: the receipts in `design-quotient-build/` stay tied to `a9d37700` and its old definitional term. The
  committed-source receipts for this repair are `compile-chain-run-02.txt` and `axcheck-run-02.txt` (`6a29c34a`), and
  `compile-chain-run-03.txt` and `axcheck-run-03.txt` (`703fb060`, comment-only change). The scratch test
  `patch-test-run-01.txt` is evidence only. `DesignCoreBoundary.lean` sha256 is now
  `3b7b5204adeee4d5511184a423fcfc20a38da4cde31024fbc06148955ddc0e5a`.
- Requested: one assembled milestone semantic review of the closed model chain.
- Next candidate, per root: only the subtree/stage identity consumer, after root registers its exact
  descendant-index specification. The Step 2 proposal `8973c9a0` is not expanded meanwhile.
