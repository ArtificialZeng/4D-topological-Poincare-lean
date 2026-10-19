# CL-003-THREADFLATNESS — build record and handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `c105dbe2`. Proof commit `2667e693`.
Model ID `claude-opus-5-5`, reasoning effort `max`, both as shown in this session.

## Sources and commands

| File | Lines | sha256 |
|---|---|---|
| `ChartPlaneFlat.lean` | 380 | `29ad187de1d4d6c4cd279c737eb022409558d2979901520f80072507573545ba` |
| `DesignThreadFlat.lean` | 58 | `ca4446e6b63e7a5ab04040d560522aeada819dd971fee384d2bd77df590adddd` |

- `ChartPlaneFlat` imports `DesignThreadDisks` (`f4ed17e7`); `DesignThreadFlat` imports `ChartPlaneFlat`. No existing
  source changed.
- Author compiles (`leancheck.sh`, official Lean 4.35.0, pinned LEAN_PATH): both exit 0, zero errors, zero warnings
  (`compile-chartplane-run.txt`, `compile-threadflat-run.txt`). Six of the packet's twelve meaningful compiles were
  used. The failures fixed along the way were: `λ` as an identifier, a pointwise-smul shape, `E4` resolving to an
  unrelated chart of the same name inside `Whitehead`, the unavailable `Real.pi_gt_three`, and a `field_simp`
  residue.
- Independent audit (`axcheck-source.lean.txt`): the packet's exact producer statement and both consequences are
  restated verbatim and proved by the committed theorems. Exit 0, no `sorryAx`; all four terminals use only
  `propext`, `Classical.choice`, `Quot.sound` (`axcheck-run-01.txt`). No `sorry` in the sources.

## Terminals

- `isFlatTwoCell_chartPlane {X} [TopologicalSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source) : IsFlatTwoCell (e '' (relPlane ∩ solidTorus 2))`, the exact packet statement.
  The witness is a genuine open embedding of all of `ℝ⁴`, `x ↦ e (coeProd (affineHomeo c (coordHomeo
  (compress M x))))`:
  - `compress M x = √(1 + 1/M²) • univUnitBall (M • x)` is an open embedding into the ball of radius
    `K = √(1 + 1/M²)`, with `‖compress M x‖ ≤ 1 ↔ ‖x‖ ≤ 1`, preserving `plane`, and onto the closed unit ball;
  - `coordHomeo` is the coordinate homeomorphism `ℝ⁴ ≃ₜ ℝ × (ℝ × ℂ)`;
  - `affineHomeo c` is `(t, y, w) ↦ (π - 1/4 + c t, cz + c y, 2 w)`;
  - `coeProd` is `AddCircle.openPartialHomeomorphCoe (2π) (-1/4)` times the identity.
  The parameters `M = 2/ε'` and `c = min ε' δ / 4` come from an `ε`-thickening of the compact original disk inside
  `e.source` and from continuity of the angle coercion, so the whole image lies in that thickening. The image of
  `plane ∩ closedBall 0 1` is exactly `relPlane ∩ solidTorus 2`, proved in both directions.
- `DesignTree.threadDisk_flat (i) : IsFlatTwoCell (D.threadDisk e i)`: the root case uses `e`, and the high children
  use `(D.χ (k+1) a).trans e` with `χe_source`.
- `DesignTree.nearHomeomorphismRel_threadDisk (i) : NearHomeomorphismRel (D.designQuotMap e he) (D.threadDisk e i)`,
  from the AMBIENT `exists_ambient_homeomorph` (root) and `exists_ambient_homeomorph_disk` (`1473870d`, high
  children). The compact-core `lemma81_disk` is not used.
- `DesignTree.threadDisk_image_flat (i) : IsFlatTwoCell (D.designQuotMap e he '' D.threadDisk e i)`, by
  `NearHomeomorphismRel.image_flatTwoCell`.

## Explicit next obligation (not claimed)

The compact-neighbourhood `K` consumer for `theorem81_assembly`. The root disk touches the frontier of the compact
core, so it is not an interior flat cell there. The proposal `8ebcc69e` gives the route: `K = e '' cthickening δ
(solidTorus 2)` inside `e.source`. The ambient results above do NOT close the compact assembly.

Also not claimed: the second quotient and its `LargeFiberValues` finiteness, Step 3, identification with the actual
`α`, arbitrary Casson standardness, DET, the main theorem.
