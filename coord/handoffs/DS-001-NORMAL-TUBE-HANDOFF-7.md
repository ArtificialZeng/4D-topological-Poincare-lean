# DS-001-NORMAL-TUBE-GEOMETRY handoff 7: the exact per-tube producer interface

Date 2026-10-18. Owner DeepSeek. Proof commit **`c4c68da6`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`da2aaa5bd523d67f8dc57a5af3aca9fba2812beddc2fb1b98bdafa9fc3801b43`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round adds (compiled): the pinned interface

* `RayTubeChart M k`: per tube, an open chart domain `U`, a chart
  `φ : U ≃ₜ ℝ × ℝ^k` whose half-space preimage is the closed tube `T` (closed in the original
  `M`), and the original center `p ∈ U` normalized to `(1,0)`.  This is the **exact geometric
  output** the locally flat ray data must supply per tube.
* Derived objects, all from the existing bridges: `toFlatChartFamily` (Unit index),
  `toAnchoredFlatChartFamily`, `toChartFamilyData`, `toTubeChart`; and the center lemmas
  `center_mem_tube`, `center_mem_D`, `center_mem_interior_D` (the original center lies in the
  tube, in the derived disc, and in its interior).
* `RayTubeChartFamily M k ι`: a family of such charts with pairwise disjoint tubes and local
  finiteness.  Derived: `toProducer` (`TubeChartProducer`), `toGlobalIsotopy` (the p. 309
  push-off isotopy) and `toHomeomorphismCompanion` (the homeomorphism-level companion), so the
  same family feeds both conclusion forms.
* The disjointness and local finiteness can be supplied by DS-003's corridors via the already
  compiled `exists_corridor_controlled_tube_family` (tubes chosen inside the corridors).

## The remaining obligation, stated exactly

The only geometric input left is an **inhabitant of `RayTubeChartFamily M 3 ι`** in the
4-manifold: for each ray, the open chart domain and chart sending the locally flat ray to the
axis with the closed tube as the half-space preimage, the center normalized to `(1,0)`, and the
family disjointness/local finiteness (corridors).  This is precisely the locally flat product
chart obligation that DS-002's ray construction must meet.  DS-002 is currently blocked: its
worker preserved an unverified whole-segment draft and only a local point result is accepted
(`d59e17c5`), with a repair task reserved in Codex's worktree.

With this interface, the formal work on the DS-001 side is complete up to that inhabitant: the
consumer chain, the anchored contract and center lemmas, the topological gluing layer (reusing
`Homeomorph.liftClosedCover`), the cap-cover extension, the corridor interface, and now the
exact per-tube and family interfaces with both consumers are all compiled.

## Honest boundaries

No consumer additions; the interface is a contract plus derived objects.  The imported snapshot
is author-checked pending independent review; these 88 declarations are author-checked only.
The `RayTubeChartFamily` inhabitant, the actual tube embedding and the original theorem are
**open**.  No integration or peer acceptance is claimed.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
