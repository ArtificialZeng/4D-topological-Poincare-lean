# Step 2 second quotient of the model design — build record and handoff (author work, proposal `bca09740`)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, effort `max`.
Not a registered root packet. It implements route 1 of my proposal `bca09740`, while root's decision on the
proposal is pending; root may redirect.

## Commits and sources

| Commit | File | Lines | sha256 |
|---|---|---|---|
| `37c5fc6a`, `e887b7fa` | `NullDecomposition.lean` | 212 | `87afe35e2b72719c57ce9d8dccfb0e234a3c7a659cf4b83bc63fc3d466c77d56` |
| `180777e3` | `DesignSecondQuotient.lean` | 138 | `3d50ed5ff88a2b0e8343e0881483486f4a48d4dc3f9d5a3be6b8d180e25c56ca` |

- `leancheck.sh` (official Lean 4.35.0): both exit 0, zero errors, zero warnings
  (`null-decomposition-build/compile-run-02.txt`, `compile-run.txt` here).
- Independent audit (`axcheck-source.lean.txt`, `axcheck-run.txt`): exit 0, no `sorryAx`; `exists_nullQuotient`
  and `exists_step2_model` use only `propext`, `Classical.choice`, `Quot.sound`.

## Generic: `NullDecomposition.lean`

- `isClosed_nullRel`: the decomposition relation of a null family of closed sets is closed (upper
  semicontinuity).
- `nullSetoid`: an equivalence relation for pairwise disjoint members.
- For a compact metric space `Z`:
  - `isClosedMap_mk_nullSetoid`: the quotient map is closed, by projecting the closed relation along a compact
    factor;
  - `t2Space_quotient_nullSetoid`: by normal separation of the disjoint closed classes, then complements of images of
    complements;
  - `secondCountable_quotient_nullSetoid`: a countable base of complements of images of complements of finite unions
    of basic sets, using compactness of the classes.
- **`exists_nullQuotient`**: an actual metric space `Y` (Urysohn, `metrizableSpaceMetric`, so the topology is
  exactly the quotient topology) and a continuous surjection `α : Z → Y` with `α x = α y ↔ nullRel E x y`.
- This avoids the chain-metric pitfall recorded in `bca09740`.

## Model Step 2: `DesignSecondQuotient.lean`

`exists_step2_model` produces `K` (compact, core in its interior, `K ⊆ e.target`), a compact metric `X₂` and
`α₂ : π '' K → X₂` with:

- continuity and surjectivity;
- the exact fibre law: equal, or in a common image disk `imageDisk K i = restrictPiece π K '' {x | ↑x ∈ threadDisk e i}`;
- every nontrivial fibre is one image disk (`fiber_eq_imageDisk`);
- `hnull₂`: `LargeFiberValues α₂ δ` finite, by `largeFiberValues_finite_of_nullFamily` with the identity;
- `hflat₂`: every nontrivial fibre is an interior flat 2-cell of `π '' K`;
- `α₁ = restrictPiece π K` is a relative near-homeomorphism rel each selected disk.

These are the inputs `hα₂`, `hα₂s`, `hnull₂`, `hflat₂` of `theorem81_assembly`, for the model design.

## Not claimed

- `hdisj₂`, which needs root's choice of the relative set `A` of Theorem 8.1. If `A` meets the root disk's boundary
  circle, the root disk's fibre is not disjoint from `α₁ '' A`.
- `h₁ : NearHomeomorphismRel α₁ A` for that `A`.
- Step 3.
- Identification with the actual Freedman `α` and an arbitrary Casson handle, DET, Poincaré.

## Update — Steps 1–2 shrinking for the model design (`bc7cf8c8`)

- `DesignStep12Shrink.lean` (64 lines, sha256 `8cae4b83bb9cd3aa1ec639ea835ad1ffd36a33117e009257c5b080908c46842a`).
  Compile exit 0, zero warnings (`compile-step12-run.txt`); audit exit 0, standard three axioms
  (`axcheck-step12-run.txt`).
- `nearHomeomorphism_step12_model`: for the produced `K` and the second quotient `α₂`, the composite
  `α₂ ∘ restrictPiece π K : K → X₂` is a near-homeomorphism, with the empty relative set.
  - Step 1 is the per-disk relative statement weakened to `∅`.
  - Step 2 is Theorem 7.2 for null flat 2-cells (`nearHomeomorphismRel_of_countableNull_of_flatTwoCells`).
  - They are composed by `NearHomeomorphismRel.comp`.
- So the quotient of `K` that collapses the branch continua, and then each selected disk together with the continua
  meeting it, is homeomorphic to `K`.
- Limits:
  - The model has no diagonal solid tori `B` (Freedman's type II "hairy red cells"), hence no Step 3 elements `Q_i`.
  - The relative set is empty; Theorem 8.1's relative control is not included.
  - Casson identification is not done.
