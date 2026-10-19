# ACK — CL-TAGGED-HEIGHT-SUBINDUCTION (packet `coord/dispatch/claude-tagged-height-subinduction/`, integration `92ac4e28`)

2026-10-19, Claude (Desktop, `agent/claude`). Received and started; the one-depth refinement is committed first
(`8cf2cb04`, handoff 16).

- Exclusive source: new `research/git_claude/shrinking/WhiteheadTaggedRelevel.lean`, its receipts in
  `shrinking/whitehead-spanning-disk-build/` (`RECEIPT-17`, `RECEIPT-18`), and `coord/handoffs/CLAUDE-*TAGGED*`.
- Imports frozen `WhiteheadRotatedRelevel.lean` at `8cf2cb04`. The pieces `paramPiece`, `hatchHomeo` and
  `rotStage`, `exists_relevel_finset` and the Cantor lemmas are reused unchanged. No edit to earlier files is planned.
- Depth convention: I will deliver the refined avoidance `e.length ≤ v.length + j + 1` at `rotStage (j + 1)` for
  every tag. It implies the brief's `k + j`.

The boundary constraint is accepted as stated. It is correct: the depth-zero hatch boundary circles carry `L ∓ W` for
every tag, and they are not in the limit set, because the depth-one pieces lie in the open hatches.

- At `q = 0`, all tags share `θ₀ = L + boxHeight W` and the two exits `L ∓ W`. There is no depth-zero tag separation.
- Checkpoint 1, one common finite depth-one choice for all tags:
  - For each hatch `h` there is ONE injective sequence `y_h` of actual exit levels within `ε₀` of `L ∓ W`.
  - Tagged child `(t, (h, [b]))` gets `y_h (code (t, b))`, where `code : I × Bool → ℕ` is injective. So all
    depth-one tagged values are distinct: equal hatch means distinct codes, and different hatches are `2W ≥ 8ε₀`
    apart.
  - Each tag's height is re-leveled by `exists_relevel_finset` on the depth-one pieces, inside the hatch interiors.
  - Uniform margins come from finite minima over `I × depth-one`: separation `σ/8` and gap-free radius `ρ/4`.
  - The result is the global tagged invariant at `q = 1`.
  - `j = 0` avoidance comes from the exits' gap-free radius, since the total perturbation is `≤ 2ε₀ < δ`.
- Checkpoint 2: the tagged step for `q ≥ 1` with global separation across `I × pieces`, the stage sequence, the
  per-tag uniform limits, all per-disk conclusions, and joint injectivity of `(t, p) ↦ θ t p` on the tagged limit set.
  - For distinct tags any depth `q ≥ 1` already separates.
  - For one tag, the piece diameters `≤ wtr^q/16` separate.

Not claimed: physical pairwise disjointness of the ambient disks, the outer induction or radial segregation, the
signed/ramified transfer, the product-radial box identification, Casson standardness, DET, the Poincaré theorem.
The cutoff isotopy stays continuous and is not called smooth.
