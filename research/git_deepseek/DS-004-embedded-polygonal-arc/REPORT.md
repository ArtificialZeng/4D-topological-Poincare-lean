# DS-004 report: actual embedded polygonal arc

Status: **proved, compiled, and kernel/axiom-audited from this worktree**.
Check status `AUTHOR_KERNEL_PASS_PENDING_PEER`; independent peer review is still
pending. This report describes only what the checked source proves.

## Exact declarations

All in `EmbeddedPolygonalArc.lean`, namespace `Freedman4D`, with
`E4 := EuclideanSpace ℝ (Fin 4)` supplied by the copied reference module.

1. `exists_injective_path_union_segments` — in a real normed vector space,
   two nondegenerate closed segments meeting only at their common endpoint
   form an actual injective path with exactly their union as range:

```lean
theorem exists_injective_path_union_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a z b : E} (haz : a ≠ z) (hzb : z ≠ b)
    (hmeet : segment ℝ a z ∩ segment ℝ z b ⊆ {z}) :
    ∃ γ : Path a b, Function.Injective γ ∧
      Set.range γ = segment ℝ a z ∪ segment ℝ z b
```

2. `exists_embedded_arc_avoiding_forbidden_segments` — the exact consumer of
   the unchanged hypotheses of
   `Freedman4D.exists_vertex_avoiding_forbidden_segments`:

```lean
theorem exists_embedded_arc_avoiding_forbidden_segments
    {ι : Type*} [Fintype ι]
    {U : Set E4} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (u v : ι → E4) {a b : E4} (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b)
    (ha_forbid : ∀ i, a ∉ segment ℝ (u i) (v i))
    (hb_forbid : ∀ i, b ∉ segment ℝ (u i) (v i)) :
    ∃ (z : E4) (γ : Path a b),
      z ∈ U ∧
      Function.Injective γ ∧
      Topology.IsClosedEmbedding γ ∧
      Set.range γ = segment ℝ a z ∪ segment ℝ z b ∧
      Set.range γ ⊆ U ∧
      (∀ i, Disjoint (Set.range γ) (segment ℝ (u i) (v i)))
```

No injectivity, embeddedness, or range formula for `γ` is assumed. The
supporting declarations are `injective_trans`, `polygonalArc`,
`range_polygonalArc`, `injective_polygonalArc`, and
`isClosedEmbedding_of_injective_path`.

## Proof actually used

1. `polygonalArc a z b` is the native concatenation
   `(Path.segment a z).trans (Path.segment z b)`.
2. `range_polygonalArc` rewrites the range with `Path.trans_range` and
   `Path.range_segment` to `segment ℝ a z ∪ segment ℝ z b`.
3. `injective_polygonalArc` applies the credited concatenation helper to the
   two injective segments (`Path.segment_injective_of_ne`) and transports the
   hypothesis `segment ℝ a z ∩ segment ℝ z b ⊆ {z}` through
   `Path.range_segment`.
4. `isClosedEmbedding_of_injective_path` uses
   `Continuous.isClosedEmbedding` for a continuous map from the compact unit
   interval into a Hausdorff space. No separate compactness or Hausdorffness
   assumption is introduced.
5. The consumer obtains the general-position vertex and the two whole-leg
   avoidance facts from the copied reference theorem. It proves `a ≠ z` and
   `z ≠ b` from the vertex's noncollinearity conclusion (`z` outside
   `affineSpan {a,b}`), builds the actual `polygonalArc`, rewrites its exact
   range, and derives both `range γ ⊆ U` and whole-obstacle disjointness
   index by index. No desired output is assumed.

## Genuine-obstacle regression test

`Freedman4D.test_segment_coord0` proves the elementary convexity fact that if
both endpoints of a closed segment have first coordinate `2`, then every point
of that segment has first coordinate `2`.

`Freedman4D.genuine_obstacle_test` then instantiates the consumer with
`U = univ`, the single index `Unit`, `a = 0`, `b = e₀`, and the whole
forbidden segment joining

```lean
e₀ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
e₁ = EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
p  = 2 • e₀ + e₁
q  = 2 • e₀ - e₁
```

The test proves, in one checked theorem:

* `p ≠ q`, because their second coordinates are `1` and `-1` (the endpoints are
  genuinely distinct, so the obstacle is nondegenerate);
* `0 ∉ segment ℝ p q` and `e₀ ∉ segment ℝ p q`, because the whole segment has
  constant first coordinate `2` while `0 0 = 0` and `e₀ 0 = 1`;
* the consumer's actual `z` and `γ`, with `γ` injective, a closed embedding,
  exact image `segment ℝ 0 z ∪ segment ℝ z e₀`, range contained in `univ`,
  and `Disjoint (Set.range γ) (segment ℝ p q)` for the one `Unit` index.

This verifies that the hypotheses are met by a real nondegenerate forbidden
segment and that the produced arc avoids the whole obstacle. It is **not** a
claim that this particular segment blocks every path from `0` to `e₀`, nor
that it intersects the straight segment `[0,e₀]`.

## Provenance and reuse audit

### Geometric input (L1 accepted upstream)

`reference/SegmentAvoidance.lean` is a byte-for-byte copy of the DS-002 repair
source, not an edited version:

* SHA-256 `2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a`;
* proof commit `ca5c997a80a931f44fae8ee629ecb382692d98ec`;
* independent nonauthor review `ffd1bc43f3fa332f9c322b8d2f027659e8255052`;
* now **L1 accepted** on the integration branch at
  `bcd2acb1205b3a44b137953bb1c33c49c5448bfc`; evidence
  `coord/milestones/DS-002-SEGMENT-REPAIR/L1_ACCEPTED.json` records
  `state: VERIFIED`, `formal_verification: PASS`,
  `model_semantic_review: INDEPENDENT_NONAUTHOR_PASS`,
  `actual_integration_fresh: 1`, and `actual_integration_all_owned: 22`.
  Human expert semantic review is recorded there as `NOT_RECORDED`, and
  `full_original_theorem_proved` is `false`.

The copied source is compiled as the separate module `SegmentAvoidance`; its
fresh object SHA-256 in this receipt is
`88a527134757f6126d1e7aeb3675ae1ab65cd40b175a92fc9e47c702b1b17e0d`, the same
object hash recorded by the DS-002 integration verification. The reference
file's proofs were not edited.

### Reused concatenation helper

`Freedman4D.injective_trans` is adapted from
`DifferentialGeometry.Topology.injective_trans`, lines 14–37 of
`DifferentialGeometry/Topology/LoopSpace/InjectiveLoop.lean` in the reference
repository (Copyright (c) 2026 DifferentialGeometry contributors, Apache 2.0;
authors: DifferentialGeometry contributors). The statement and the 24-line
proof are reused with Mathlib-only imports and explicit attribution in the
source header and at the declaration. This is **not** claimed as a novel proof.

### Native APIs and scratch work

The construction uses native `Path.segment`, `Path.range_segment`,
`Path.segment_injective_of_ne`, `Path.trans_range`, `Continuous.isClosedEmbedding`,
`EuclideanSpace.single`, and `PiLp.single_apply`; it introduces no custom
axiom, opaque path, or weakened definition.

`Scratch.lean` is development scratch only. It is not imported by the checked
source and is not part of the official audit. It contains the original
constant-first-coordinate experiment and the `EuclideanSpace.single` /
`PiLp.single_apply` coordinate checks that were moved into the checked
`test_segment_coord0` and `genuine_obstacle_test` declarations.

No earlier worktree, cache, shared document, or other agent's writable
directory was modified. No Git mutation was performed.

## Verification receipt

- Official command:

```text
python3 tools/lean_check.py --task DS-004-EMBEDDED-POLYGONAL-ARC \
  research/git_deepseek/DS-004-embedded-polygonal-arc/reference/SegmentAvoidance.lean \
  research/git_deepseek/DS-004-embedded-polygonal-arc/EmbeddedPolygonalArc.lean
```

- Evidence directory:
  `coord/milestones/DS-004-EMBEDDED-POLYGONAL-ARC/20261018T123310Z/`
  containing `verification.json`, `AllOwned.lean`, `axioms.txt`,
  `actual-loader.json`, and zero-diagnostic compile logs
  `SegmentAvoidance.txt` and `EmbeddedPolygonalArc.txt`.
- Status: `AUTHOR_KERNEL_PASS_PENDING_PEER`; `all_owned_count: 32`
  (20 main declarations plus 12 compiler-generated auxiliaries); axiom-audit
  exit `0`.
- All 32 owned declarations use only `propext`, `Classical.choice`, and
  `Quot.sound`. No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`,
  implemented-by declaration, or rejected declaration appears in the audit.
- Source `EmbeddedPolygonalArc.lean` SHA-256:
  `cdd71862a90a66f2d1122e636666f39472accf42104f41b8b68e9ed85bf8ac9e`.
- Source `reference/SegmentAvoidance.lean` SHA-256:
  `2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a`.
- Target object hashes:
  `EmbeddedPolygonalArc.olean`
  `3ab68615061dbea6e42b38dd5d84d5635ca97f2bbda59c5aa7f3b4144c0a29cd`;
  `SegmentAvoidance.olean`
  `88a527134757f6126d1e7aeb3675ae1ab65cd40b175a92fc9e47c702b1b17e0d`.
- Lean `4.35.0` (arm64-apple-darwin24.6.0, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release); driver SHA-256
  `cc8c14515e165088b42bb4096a8c4ae681f2bfe6dc0c155396aa1b469afa68ef`.
- 4855 modules loaded from the pinned canonical/native caches; the driver
  records that no dependency-cache hash lock is supplied by this scoped
  receipt.
- Source commit at audit start and end:
  `a88a28aeeed7eddb7d244ba56cdb963498440ef1` (branch `agent/deepseek-3`);
  all DS-004 deliverables were uncommitted worktree files at audit time.
  `source_compiled_from_own_worktree: true`, `outputs_isolated: true`,
  `peer_review_complete: false`, `full_original_theorem_proved: false`.

## Boundary

This result constructs an actual finite compact two-leg polygonal arc. It does
**not** construct a proper infinite ray, does not prove local flatness, and
does not construct a normal tube or product chart. It does not prove arbitrary
protected-arc avoidance, a global ray/tube theorem, or the original Freedman
theorem. The reused reference concatenation helper is credited; no global ray
or tube statement is claimed.
