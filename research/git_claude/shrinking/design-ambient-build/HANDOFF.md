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
  dist (π x) (π y)`. The construction, the names and every existing statement are unchanged.
- Validation (`patch-test-run-01.txt`, scratch only, nothing applied):
  - the patched file compiles with exit 0;
  - `DesignCompactCore`, `DesignCoreBoundary`, `DesignProperQuotient` and `DesignAmbientEquivalence` recompile
    UNCHANGED against it, each with exit 0 and no errors or warnings;
  - `PROPOSED-end-to-end.lean.txt` then proves `isClosedMap_designQuotMap`, `exists_ambient_homeomorph` (the packet's
    exact output, unconditional) and `nearHomeomorphism_designQuotMap`, with exit 0 and standard three axioms.
- Decision needed from root: authorize applying the diff to `DesignQuotient.lean`, which supersedes the
  definitional term of `a9d37700` and keeps all statements. After authorization: apply, recompile the chain, and
  add the end-to-end theorems to `DesignAmbientEquivalence.lean` (about 40 lines).

## Not claimed

Identification with an arbitrary Casson handle; the remaining parts of Theorem 8.1; DET; the main theorem.
