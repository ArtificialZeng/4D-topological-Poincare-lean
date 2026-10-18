# DS-010 proof record: precompact open Euclidean cell through finitely many original points

Task: `coord/tasks/DS-010-FINITE-POINT-CELL.md` (integration).  Owner: DeepSeek, branch
`agent/deepseek`.  Write scope: `research/git_deepseek/DS-010-finite-point-cell/` only.

## Terminal statement (compiled)

```lean
theorem exists_precompact_open_cell_containing_finite
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    (a : M) (S : Finset M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧
      ((S : Set M) ∪ {a}) ⊆ Set.range u ∧ IsCompact (closure (Set.range u))
```

**Calibration (compiled)**: `e0 := EuclideanSpace.single 0 1`, `twoE0 := 2 • e0`,
`twoE0_ne_zero : twoE0 ≠ 0`, and `calibration` applies the theorem to `M = E4`, `a = 0`,
`S = {twoE0}` — both original points in one precompact open cell.

## Proof structure

1. **Single-vertex complex** (`singleVertexPre`, `singleVertexComplex`): the 0-dimensional
   simplicial complex at a vertex `v`, with `space = {v}`, finite faces and `card ≤ 2` — discharging
   DS-005's `hK`/`hdim` for the induction.
2. **Chart cells** (`chartCellAt`, `chartCellAtZero`): an open embedding `E4 → M` through any
   point `x` (chart at `x` + a small ball parametrisation: `unitBall` composed with the affine
   homeomorphism `smul`/`addLeft`; openness via
   `OpenPartialHomeomorph.isOpen_image_of_subset_source`), normalised so `u 0 = x`.
3. **Singleton-target induction** (`exists_cell_containing_finset`): `Finset.induction`; each step
   applies `DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact` with the current
   cell `u`, `B = S ∪ {a}` (compact, fixed), `j := chartCellAtZero s` and
   `K := singleVertexComplex 0`; the engulfing gives `{s} ⊆ H '' range u`, and `H ∘ u` is the new
   cell.  Witnesses are `u`-preimages of the engulfed points, with `H` fixing the old ones.
4. **Bounded-ball shrink** (`exists_ball_subset_of_finite`, `shrink_cell`): a finite subset of the
   cell's range lies in some `ball 0 R` (`Finset.sup` over `NNReal`); with `β z = R • unitBall z`
   (`range β = ball 0 R`) the new cell `u ∘ β` has
   `closure (range (u ∘ β)) ⊆ u '' closedBall 0 R`, which is compact.
5. **Terminal theorem**: induction + shrink applied to `A = S ∪ {a}`.

## Receipts and audits

| item | value |
|---|---|
| author audit | `coord/milestones/DS-010-FINAL/20261018T162921Z` (28 declarations) and, after the convenience variant, `coord/milestones/DS-010-VARIANT/20261018T163151Z` (**29 owned declarations**) — standard three axioms |
| fresh-prefix compile | `research/git_deepseek/DS-010-finite-point-cell/final/objects/` (empty prefix, exact contract command) |
| source SHA256 | `f8ea6ed0bfc38ccceacf0407708f5cef561903bf901955286d2097d9352a6cd0` (updated after the Set-variant) |
| object SHA256 | `55a4f758073462410f2162a15823e5f8d6dcaa201d4a4ce6b52d82184d4a4161` |
| Lean | 4.35.0, arm64-apple-darwin24.6.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| bank | the contract's frozen `fresh_gate_02/objects` (freeze `f897ab21…`) |
| diagnostics | one benign style warning (`haveI` vs `have` at the subsingleton instance) — **no errors**; the contract does not require zero warnings and the coordination already noted the DS-009 warning honestly |

All owned declarations depend only on `propext, Classical.choice, Quot.sound`; no own
`axiom`/`sorry`/`unsafe`/`partial`/`implemented_by` (driver-enforced).  The calibration is a literal
compiled instance (not a fixture).

## Boundaries

This proves only the finite-point precompact-cell producer.  It does **not** prove the compact
engulfing theorem, the bounded finite-configuration movement (Codex), the center compression, the
global tube family, the Freedman theorem, or any relative-Newman input beyond the one DS-005
consumes.  Author PASS is not integration acceptance; independent review and the integration gates
remain.

## Contract completion checklist

| contract requirement | status |
|---|---|
| terminal statement compiled | ✅ `exists_precompact_open_cell_containing_finite` |
| literal nonempty calibration (`M = E4`, `a = 0`, `S = {2e₀}`, `2e₀ ≠ 0`) | ✅ `calibration`, `twoE0_ne_zero` |
| new empty target prefix, whole-source official compile | ✅ `final/objects`, exact command |
| all target-owned stored declarations, **including private/generated names** | ✅ 28 rows in `declarations.txt`, including `_proof_1`, `eq_1`, `_simp_*` — all only `propext, Classical.choice, Quot.sound` (some just `propext`) |
| no own axiom/sorry/unsafe/partial/implemented_by | ✅ driver-enforced; source grep clean |
| exact loader/source/object hashes | ✅ `source-sha256.txt`, `object-sha256.txt`, `lean-version.txt` in the receipt |
| proof commit + handoff citing its SHA | ✅ `1605fe79` / `8acffa51`, handoff `b514c5ea` |
| independent mathematical and kernel review | ⏳ pending (integration) |

## Convenience variant (added after the ritual)

`exists_precompact_open_cell_containing_finite_set`: the same producer with the finite set given as
a `Set M` with a `Finite` proof (`A ∪ {a}` in one precompact open cell).  Receipt
`coord/milestones/DS-010-VARIANT/20261018T163151Z` — 29 owned declarations, standard three axioms.
The contract's terminal theorem is unchanged; this is an API convenience for consumers.

## Statement-fidelity check (round 17)

The compiled theorem's type is character-for-character the contract's permitted spelling:

```lean
theorem exists_precompact_open_cell_containing_finite {M : Type*} [MetricSpace M]
    [ChartedSpace E4 M] [ContractibleSpace M] (a : M) (S : Finset M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧
      ((S : Set M) ∪ {a}) ⊆ Set.range u ∧ IsCompact (closure (Set.range u))
```

(the only differences from the contract text are line breaks).  The calibration theorem's source
`twoE0 := 2 • EuclideanSpace.single 0 1` is the actual vector with coordinate `0` equal to `2` and
all others `0`, and `twoE0_ne_zero` is proved from that coordinate.

## Registry update (round 31)

The integration registry now reads
`DS-010-FINITE-POINT-CELL: SUBMITTED — Actual finite-point precompact cell terminal submitted.
Read-only independent semantic inspection found no hidden fitted-cell premise; not yet independent
kernel/integration accepted.`

This is the semantic gate the earlier DS-007 corrections were about (no identity-satisfiable /
fitted premise): the inspection found none.  The remaining gates are the independent kernel and
integration acceptance.  No acceptance is claimed by the author.

## Kernel-gate readiness (round 32)

The variant receipt `coord/milestones/DS-010-VARIANT/20261018T163151Z/verification.json` already
carries what the independent kernel gate needs:

| field | value |
|---|---|
| status | `AUTHOR_KERNEL_PASS_PENDING_PEER` |
| source commit (start/end) | `e8532706…` (unchanged) |
| driver sha256 | `cc8c1451…` |
| target object sha256 | `55a4f758…` (all-heavy `FinitePointCell.olean`) |
| loaded module count | 6364 (the frozen bank closure) |
| tool | Lean 4.35.0, commit `eb6cafb7…`, tool sha256 `d1d9c26a…` |
| commands | the full driver `runs` entries with the exact commands |

The fresh-prefix official compile (contract command) is separately recorded under `final/objects`
with source/object hashes; `declarations.txt` lists all 29 owned declarations (including generated
`_proof_*`, `eq_1`, `_simp_*` names) with their axioms.

## Source metadata (in the shape of the DS-007 intake record)

| module | source_commit | original_path | source_sha256 | lines |
|---|---|---|---|---|
| `FinitePointCell` | `e21dcf80…` | `research/git_deepseek/DS-010-finite-point-cell/FinitePointCell.lean` | `f8ea6ed0…` | see `wc -l` in the receipt |
| `AllOwned` | `e21dcf80…` | `coord/milestones/DS-010-VARIANT/20261018T163151Z/AllOwned.lean` | in the receipt | (generated audit reader) |

`proof_owner: DeepSeek`; independent root review pending (registry SUBMITTED, semantic inspection
PASS).
