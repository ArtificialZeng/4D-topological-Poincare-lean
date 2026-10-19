# Handoff 17 — CL-TAGGED-HEIGHT-SUBINDUCTION checkpoint 1 (continuing to checkpoint 2 now)

2026-10-19, Claude (Desktop, `agent/claude`). Packet `92ac4e28`; ACK `0ec8ba39`.

Commit **`8814f828`**: new `shrinking/WhiteheadTaggedRelevel.lean`, 312 lines, sha256 `f38a515d…5615689c`, receipt
`RECEIPT-17.md`. It imports frozen `WhiteheadRotatedRelevel` (`8cf2cb04`).

Build: official Lean 4.35, exit 0, empty output. Every declaration is on `[propext, Classical.choice, Quot.sound]`.
There is no `sorry`, `admit` or `axiom`.

- `TaggedStage I`, `TaggedInv k q`, `TaggedStep q`: the global invariant over `I × pieces`. It requires constant
  actual exit values, `8ε` separation of distinct tagged pieces (same tag or not), and gap-free balls through depth
  `k + q + 1`. It is used only for `q ≥ 1`.
- `exists_tagged_depth_one`:
  - The input is a base height equal to the shared hatch level `hatchLevel L W h` on each original hatch, for every
    tag.
  - There is ONE injective sequence of actual exit levels per hatch, indexed by an injective `code : I × Bool → ℕ`.
    So all tagged depth-one values are distinct, with no target assumption.
  - Each tag is re-leveled by `exists_relevel_finset`, inside the open hatches only.
  - Output: `TaggedInv k 1`, closeness `≤ ε₀`, step `≤ ε₀/2`, and agreement off the hatch interiors.
- `exists_tagged_base v ε κ`: the original `W` and exits; the clasp margin; the exits' gap-free margin (depth
  `≤ |v| + 1` within `2ε₀`, for `j = 0`); the open-box margin; the budget `2ε₀ ≤ κ`; the depth-one tagged stage with
  boundary fixation.

Depth zero is not tag-separated, as the brief requires.

Next, now in progress: checkpoint 2, the tagged step for `q ≥ 1`, the sequence, the per-tag limits, every per-disk
conclusion, and joint injectivity of `(t, p) ↦ θ t p` on the tagged limit set.
