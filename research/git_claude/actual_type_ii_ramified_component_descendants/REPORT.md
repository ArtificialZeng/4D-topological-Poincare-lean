# CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_ramified_component_descendants/`.

| step | commit |
|---|---|
| Dispatch | `integration 587b88312` |
| Freeze | `ce59eb1e7` |
| Review request | `45f5ae5fe` |
| Root raw review PASS, Core authorized | `dcb2e16b9` |

As the TASK required, no proof was compiled before that approval. Probes 001–003 compiled only the targets and their
`Iff.rfl` equivalence. The proof text was drafted before approval and compiled only after it (probes 004 onwards).

## Result

The frozen `originalRamifiedComponentDescendantTraceTarget` and its full literal are proved with official Lean 4.35.
The proofs are `componentDescendant_holds` and `componentDescendantFullLiteral_holds`. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

For the actual `T, D, w, L, h, v₀`, assume the existing `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`. Then there is
ONE explicit family `P b ξ = (−σ_b ξ, c_b ξ)`, at every point of the closed disk, with:

1. **The family.**
   - the original lift `zB` with `hatchParam zB = stdPattern sign k (P b ξ)`, and uniqueness;
   - the full read `sourceRead T D w L (G_b ξ) = toPair (stdPath T (D + 2) v₀.val (P b ξ))`.
2. **Descent at every `j`.** Take `u : Desc T D w j`, with `u′ = liftVertex u` (the `Fin.cast` along
   `Nat.add_right_comm`) and the routing `ancestor T (D + 2) j u′ = v₀.val`. Then:
   - `descPiece j (h, u) ∩ range G_b = G_b '' {ξ | P b ξ ∈ range (relStd T (D + 2) j u′)}`, with its pointwise iff;
   - both refined pieces are compact and disjoint, and their union is exactly `descPiece j (h, u)`.
3. **Strict nesting** in the ambient `ℝ × ℝ`: `E_b (j + 1, u) ⊆ interior (E_b (j, par u))`, with both routings.
4. **Depth one.** For `u : Desc T D w 1` with `a′ = v₀.val`:
   - `G_b ξ ∈ descPiece 1 (h, u)` iff the guard holds for the genuine `childPhase sign′ k′`;
   - under the guard, `‖c′‖ ≤ 2`, and there is a unique `p′ = (−x′.1, c′)` with `stdPattern sign′ k′ p′ = P b ξ`.

## Proof

1. **The family.**
   - `P` is explicit, with the norm bound of the SAME `ramifiedChild_holds`.
   - That theorem's unique preimage is identified with `P b ξ` by `Prod.ext` and `Subtype.ext`.
   - **The read** uses `read_hatch`, the exact child equality, and the definitional first step
     `stdPath T (D + 2) v₀.val = stdPath T (D + 1) a ∘ stdPattern sign k`. The final rewrite `a = w` goes through
     `congrArg (stdPath T (D + 1))`, because `k` depends on `a`.
2. **Descent.**
   - **Routed path.** `stdPath_cast` (by `subst`) and `stdPath_liftVertex` show the transported vertex has the SAME
     path. `stdPath_routed` is `stdPath_ancestor` at `u′`, with the routing.
   - **Pointwise iff and formula** follow from injectivity of `toPair` and `stdPath T (D + 2) v₀.val`.
   - **Coverage.** The routed path puts the piece inside `descPiece 0 (h, v₀)`, which is the two-disk union of the SAME
     `ramifiedComponent_holds`.
   - **Compactness and disjointness.** `isCompact_descPiece` meets the closed component image (closed embedding), and
     the component images are disjoint.
3. **Nesting.**
   - `desc_nested` puts the point in the interior of the old piece.
   - It also avoids the closed opposite disk, so it lies in the open set `interior (old piece) \ range G_¬b`.
   - By the coverage of the parent, that open set lies in the refined parent piece. Then `interior_maximal` applies.
4. **Depth one.** `relStd T (D + 2) 1 u′ = stdPattern sign′ k′` definitionally (`rfl` on ranges). Then the SAME
   `inverse_holds` and `toPair_injective`.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt, under environment sha256
`aa341e8e…`. This scope's Mathlib overlay has certificate `1a17cfdf…` and is not committed. Every log is empty, except
the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIComponentDescendantTarget (frozen) | `-001` | `c22daf35…` | 3.81 GB | 7 s |
| TypeIIComponentDescendantFullLiteralTarget (frozen) | `-001` | `dc2560d7…` | 3.80 GB | 7 s |
| TypeIIComponentDescendantRead | `-001` | `bf2e3ec1…` | 3.80 GB | 8 s |
| TypeIIComponentDescendantCore | `-001` | `f48b4d67…` | 3.83 GB | 6 s |
| TypeIIComponentDescendantLiteral | `-001` | `76eadaf9…` | 3.78 GB | 6 s |
| AuditTypeIIComponentDescendant | `-001` | `e2b7cb03…` | 4.58 GB | 154 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256` and root's `dcb2e16b9` record. MANIFEST lists every committed file.

**Development probe.** All 8 probe runs are archived; they are not evidence. The one failure, 005, had two causes:
- `desc_nested` / `isCompact_descPiece` were not imported;
- `rw [ha]` gave a motive error because `k` depends on `a`, so the rewrite now goes through `congrArg`.

## Audit (`AuditTypeIIComponentDescendant-001`)

- **Origin of names.** The two frozen targets come from their own modules, and every consumed original from its true
  module:
  - the ramified predecessor: `ramifiedComponent_holds`, `ramifiedChild_holds`, `phaseLift`, `phaseBudget`;
  - the hatch meridian: `read_hatch`, `inverse_holds`, `hatch_eq_image`, `hatchParam`;
  - the first height: `toPair_injective`, `sourceRead`;
  - the depth design: `ancestor`, `relStd`, `stdPath_ancestor`, `injective_stdPath`, `stdPath`;
  - the descendant trace: `Desc`, `par`, `descPiece`, `isCompact_descPiece`, `desc_nested`;
  - `tubeChart`.
- **std3 and safety.** All 28 owned declarations pass std3 with no unsafe/partial/implementedBy.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 14 pairs are checked, following auxiliary proofs. They include the SAME
  `ramifiedChild_holds`, `ramifiedComponent_holds`, `read_hatch`, `inverse_holds`, `desc_nested` and
  `isCompact_descPiece`.
- **Definitional equivalence.** The raw ↔ full literal equivalence is reproved by `Iff.rfl` in the official audit,
  with the standard axioms only.
- **Owned supplier frontier.** 19 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87531 names and 1014 project modules.

## Commits

| commit | content |
|---|---|
| `ce59eb1e7` / `45f5ae5fe` | ACK, environment, frozen raw and literal (`-001`), and the review request |
| (this commit) | The three Core modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `dcb2e16b9` is an independent source review of the raw target, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

The deeper refined pieces may be empty or disconnected. This task does not claim any of the following:
- canonical all-port refined indexing;
- invariance of the routing under `par` (kept explicit, as the TASK allows);
- a relevel on the refined index;
- contraction, singletons or survival of both branches;
- radial identification, hairs, the mapping cylinder, Casson standardness, DET or Poincaré.

The original 4D topological Poincaré theorem remains INCOMPLETE.
