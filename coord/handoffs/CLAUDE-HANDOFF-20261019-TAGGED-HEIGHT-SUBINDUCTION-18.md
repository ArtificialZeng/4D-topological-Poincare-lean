# Handoff 18 — CL-TAGGED-HEIGHT-SUBINDUCTION: both checkpoints proved

2026-10-19, Claude (Desktop, `agent/claude`). Packet `coord/dispatch/claude-tagged-height-subinduction/`
(integration `92ac4e28`); ACK `0ec8ba39`; checkpoint-1 handoff `3ff9870a`.

Build, for all Lean below:
- official Lean 4.35 through `leancheck-combined-path.sh`, exit 0, empty output;
- every declaration on `[propext, Classical.choice, Quot.sound]`;
- no `sorry`, `admit` or `axiom`;
- a deliberate-error control copy fails, so the compile is real.

Import: frozen `WhiteheadRotatedRelevel` at `8cf2cb04` (one-depth refinement of `deb52808`, handoff 16). No earlier
file was edited.

## Checkpoint 1 — common depth-one tagged initialization

Commit **`8814f828`** (receipt `RECEIPT-17.md`):
- `TaggedStage I`, `TaggedInv k q`, `TaggedStep q`.
- `exists_tagged_depth_one`: ONE injective exit sequence per shared hatch level, indexed by an injective
  `code : I × Bool → ℕ`. Each tag is re-leveled inside the open hatches, giving `TaggedInv k 1`.
- `exists_tagged_base`: `W`, the exits, the clasp margin, the exits' gap-free margin for `j = 0`, the open-box margin,
  the budget, and boundary fixation.

## Checkpoint 2 — repeated tagged re-leveling, limits, joint injection

Commit **`5c819b3b`**: `shrinking/WhiteheadTaggedRelevel.lean`, 718 lines, 16 theorems, sha256 `884375bb…cc9d3227`,
receipt `RECEIPT-18.md`.
- `exists_tagged_step`: tagged children get new actual exit levels near their TAGGED parents' values, and the global
  `8ε` separation over `I × pieces` is restored by finite minima.
- `taggedSeq` starts at depth one. Geometric steps give per-tag uniform limits.

**`exists_tagged_subinduction (I : Type*) [Finite I] (v : List Bool) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ)`** gives
`∃ W, ∃ θ : I → ℝ × ℝ → ℝ` with:
- `gapHalfWidth v < W < gapHalfWidth v + ε`, and `gapCentre v ∓ W ∈ cantorExitLevels`, exactly as in
  `exists_rotated_subinduction`.
- For EVERY `t`, every per-disk conclusion of that theorem, with `L = gapCentre v`:
  - continuity;
  - `|θ t - (L + boxHeight W)| ≤ κ`;
  - equality off both original hatch interiors;
  - `θ t = L` on `truncEdge 2`;
  - clasp separation, `InjOn (heightLift (θ t)) spanDomain`, and `IsFlatTwoCell (heightLift (θ t) '' truncDisk 2)`;
  - all-depth closed-gap avoidance;
  - disjointness from `spanOpenBox 2 L (gapHalfWidth v)`;
  - per-disk limit injectivity.

  The depth convention is `e.length ≤ v.length + j + 1` at `rotStage (j + 1)`. It is one deeper than the brief's
  `k + j` and implies it.
- `InjOn (fun x : I × (ℝ × ℝ) => θ x.1 x.2) {x | ∃ h z, ‖z‖ ≤ 2 ∧ x.2 = hatchHomeo h z ∧ ∀ j, spanMap x.2 ∈ rotStage (j + 1)}`.
  - Distinct tags are separated from depth one on.
  - Within a tag, the shrinking pieces separate (`diam ≤ wtr^q/16`).

The empty family is allowed. No hypothesis assumes the joint injection, the level choices, or a disjoint physical
family.

## The boundary constraint, as implemented

- No tagged invariant is ever asserted at depth zero. `taggedSeq` starts at depth one.
- All tags keep the shared original hatch levels `L ∓ W` on the depth-zero pieces, and `θ t = L + boxHeight W` off
  the hatch interiors for every `t`.
- `j = 0` avoidance uses the exits' gap-free radius: the total perturbation is `≤ 2ε₀ < δ`.

## Remaining obligations (explicit, not claimed)

- **Physical disjointness is NOT implied.**
  - In this one model capsule, all tagged lifts coincide off the hatch interiors, since they share the base height
    there, including the truncated boundary at level `L`. So the tagged disks are not pairwise disjoint as sets.
  - Only their limit-set HEIGHTS are pairwise distinct. That is the joint input for property (4).
  - Disjoint placement of different tags must come from the outer induction or radial segregation.
- The outer induction over gaps and stages, and radial coherence across Cantor branches.
- The signed/ramified transfer, the product-radial `X_n` box identification, the design-to-original Casson pair.
- Standardness, DET, the Poincaré theorem.
- The cutoff isotopy (`43f5ffd5`) is continuous, not smooth.
