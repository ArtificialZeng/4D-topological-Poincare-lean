# ACK — CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS (root 587b88312)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_ramified_component_descendants/`.

## Authority

Codex root dispatched this to the existing author in `integration 587b88312`
(`coord/lead/tasks/CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS/TASK.md`). The predecessors are:
- the ramified components, `91cf11647`, integrated as `d1f1e2be4`;
- the hatch meridian, `d351853d4`, integrated as `b1c6638ee`.

This dispatch is author-read and ACKed here. No other writer is started. As the TASK requires, no proof will be
compiled before root's raw / Core approval. The probes so far compiled only the two targets and their `Iff.rfl`
equivalence.

## Frozen raw target

Both files have official receipts `-001`, exit 0 with empty logs: `source/TypeIIComponentDescendantTarget.lean` (raw)
and `source/TypeIIComponentDescendantFullLiteralTarget.lean` (literal).

**`originalRamifiedComponentDescendantTraceTarget`** is stated for every `T, D, w, L, h, v₀`. Write `a, k, sign, m` for
the actual first parent, port, sign and reflection. The per-point formulas `v, z, G, α, σ, ζ, c` are exactly those of
the accepted raw: the variable `phaseLift`, the arc `frameInv`, and `c = C_s (e(σ)⁻² ζ)`. Assume the existing
`phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`. Then there is ONE `P : Bool → B₂ → Parameters` with:

1. **The family.**
   - `(P b ξ).1 = −σ_b ξ` and `(P b ξ).2 = c_b ξ`, at every point of the closed disk;
   - a lift `zB` with `zB = z_b ξ` and `hatchParam zB = stdPattern sign k (P b ξ)`, and uniqueness;
   - the full read `sourceRead T D w L (G_b ξ) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ξ))`, with the SAME `P`
     in every clause.
2. **Descent at every `j`.** For `u : Desc T D w j`, let `u′ := liftVertex u` be the `Fin.cast` along
   `Nat.add_right_comm (D + 1) j 1`. Assume the routing `ancestor T (D + 2) j u′ = v₀.val`. Then:
   - for each `b`: `descPiece j (h, u) ∩ range G_b = G_b '' {ξ | P b ξ ∈ range (relStd T (D + 2) j u′)}`;
   - the pointwise iff `G_b ξ ∈ descPiece j (h, u) ↔ P b ξ ∈ range (relStd …)`;
   - both refined pieces are compact and disjoint, and their union is exactly `descPiece j (h, u)`.
3. **Ambient strict nesting.** For `u : Desc T D w (j + 1)`, with the routing of BOTH `u` and `par u` explicit (as
   the TASK allows): `E_b (j + 1, u) ⊆ interior (E_b (j, par u))`.
4. **Depth one.** For `u : Desc T D w 1` with `a′ = v₀.val`, set `(θ, Z) = toPair (P b ξ)`, and define the second-port
   `v′, y′, x′, c′` with the genuine `childPhase sign′ k′`. Then:
   - `G_b ξ ∈ descPiece 1 (h, u) ↔ y′ ∈ tubeChart.target ∧ ‖x′.2‖ ≤ 2`;
   - under the guard, `‖c′‖ ≤ 2`, and there is a unique `p′ = (−x′.1, c′)` with `stdPattern sign′ k′ p′ = P b ξ`.

**The full literal** expands every owned helper as a literal local `let`:
- this task's `liftVertex` (the same `Fin.cast`, spelled out) and `compW`;
- the predecessors' `conjIf`, `hatchMap`, `hatchAngle`, `parentSign`, `diskUinv` and `hatchParam`;
- `phaseLift`, as the full finite sum with `d_ℓ`;
- `phaseBudget` and `hatchAlpha`.

Probe 003 checked raw ↔ literal by `Iff.rfl`. Hashes are in `TARGET_FREEZE.sha256`.

## Planned proof (from source; not yet compiled)

1. **Family.** `ramifiedChild_holds` gives the pointwise unique preimage. The read follows from `read_hatch`, the
   exact child equality, and the definitional first step `stdPath T (D + 2) v₀.val = stdPath T (D + 1) a ∘
   stdPattern sign k`, with `v₀.property : a = w`.
2. **Descent.**
   - **Formula:** `stdPath_cast`, `stdPath_ancestor`, the routing, and injectivity of `toPair` and `stdPath`.
   - **Coverage:** `stdPath_range_subset_ancestor` puts the piece inside `descPiece 0 (h, v₀)`, which is the
     two-disk union of `ramifiedComponent_holds`.
   - **Compactness:** `isCompact_descPiece` intersected with the closed component image.
   - **Disjointness:** the component images are disjoint.
3. **Nesting.** `desc_nested`, together with the open set `interior (old piece) \ range G_¬b` and the coverage of the
   parent.
4. **Depth one.** The pointwise iff at `j = 1`, where `relStd … 1 = stdPattern sign′ k′` definitionally, then the SAME
   `inverse_holds` and `toPair_injective`.

No field was found invalid, so nothing is weakened.

**Request.** Root raw review / Core approval before any proof compilation. Nothing proved is claimed. The original
theorem remains INCOMPLETE.
