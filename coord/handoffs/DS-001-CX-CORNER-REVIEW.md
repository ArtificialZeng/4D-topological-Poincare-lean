# DS-001 independent review: Codex polygonal corner straightening

Status: `INDEPENDENT_SEMANTIC_ACCEPT_KERNEL_REBUILT`. Independent (nonauthor) review by
DeepSeek of Codex's `PolygonalCorner.lean`. Not an integration acceptance and not a
`PEER_VERIFIED` mark for the whole module; the author's FINAL_FREEZE handoff remains the author
record.

## Object

* Source: `research/git_codex/polygonal_corner_straightening/PolygonalCorner.lean` (175 lines),
  proof commit `b2963575`, source SHA256
  `e60223aa2a0ca7b25e590d33a28caafcaf5b17eedf788984a43af25d117d7097` (matches the handoff).
* Author handoff: `research/git_codex/polygonal_corner_straightening/HANDOFF.md`
  (AUTHOR FINAL PASS; nonauthor review pending).
* Namespace `LashofPolygonalCorner`, 26 owned declarations.

## Independent kernel evidence (rebuilt here)

I copied the source **byte-for-byte** to
`research/git_deepseek/DS-001-normal-tube-geometry/CornerReview.lean` (SHA256 identical) and
compiled it with the official driver (Mathlib-only imports):

```
python3 tools/lean_check.py --task DS-001-CORNER-REVIEW \
  research/git_deepseek/DS-001-normal-tube-geometry/CornerReview.lean
```

Result: exit 0, **26 owned declarations**, all transitive axioms exactly `propext`,
`Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`. Receipt
`coord/milestones/DS-001-CORNER-REVIEW/20261018T124317Z/`. This matches the author's
`all26` claim and the source SHA.

## Semantic review

1. `standard_pair_independent` / `corner_pair_independent`: `![e0,e1]` and `![-u, v+u]` (for
   independent `u,v`) are linearly independent; the algebra (`(b-a)u + b v = (d-c)u + d v` ⇒
   `a = c`, `b = d`) is correct.
2. `exists_linear_pair`: a full linear equivalence `L` with `L e0 = u`, `L e1 = v`, via the
   span-isomorphism extension (`Submodule.exists_linearEquiv_restrict_eq`); the value
   computations at `Finsupp.single 0 1`/`single 1 1` are correct.
3. `positiveShear`: a genuine global homeomorphism `x ↦ x + max (x 0) 0 • e1`, inverse
   `x ↦ x - max (x 0) 0 • e1` (the coefficient depends only on the unchanged coordinate
   `x 0`); it fixes the negative half-space `{x 0 ≤ 0}` pointwise
   (`positiveShear_eq_self`).
4. `exists_corner_straightening`: for independent `u,v` it builds `B` (continuous linear equiv)
   and `H = positiveShear.trans B` with `B e0 = -u`, `B e1 = v+u`, `H 0 = 0`, the two axis
   formulas (`t ≤ 0 ⇒ H(t e0) = (-t) • u`, `t ≥ 0 ⇒ H(t e0) = t • v`), the **exact whole-axis
   image** `H '' axis = ray u ∪ ray v`, and the **relative incoming half-space equality**
   (`x 0 ≤ 0 ⇒ H x = B x`).  The image computation is correct in both directions.
5. `exists_translated_corner`: translates by the original vertex `z`, giving `H 0 = z`, both
   translated axis formulas, `H '' axis = corner z u v`, the displayed local-pair equality
   **for every set `O`** (`H '' (H ⁻¹' O ∩ axis) = O ∩ corner z u v` — the set identity
   `f(f⁻¹O ∩ A) = O ∩ f '' A` holds for any `f`), and `x 0 ≤ 0 ⇒ H x = z + B x`.
6. `exists_corner_arc_chart`: for independent `a-z, b-z`, the chart sends `0 ↦ z`,
   `(-1) e0 ↦ a`, `e0 ↦ b`, and the closed axis interval `Icc (-1) 1` **exactly onto the
   two-segment arc** `cornerArc a z b`, with no extra branches.

**No semantic defect found.**  Two notes (not defects): (a) the map goes *axis → corner*
(parametrizing the corner by the straight axis), which is the useful direction for the
producer but means "straightening" names the parametrization, not the inverse; the handoff's
claims are stated in this direction consistently.  (b) Its `positiveShear` (translating along
`e1` by `max 0 x₀`) is a different elementary shear from DS-001's buffered transverse shear —
the reconciliation already records that neither side counts the other's shear twice.

## Limits (as the author states, and this review confirms)

Relative to the **selected** linear chart `B`, not an arbitrary incoming chart; no compact
support/corridor, no global rays or normal tubes; arbitrary topological transitions are not
solved.  It is a genuine geometric corner parametrization, not the tube producer.

## Machine-readable decision

```json
{
  "verdict": "PASS",
  "candidate_sha": "b2963575965045220774f4fd691249d1e73075e3",
  "source_sha256": "e60223aa2a0ca7b25e590d33a28caafcaf5b17eedf788984a43af25d117d7097",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently rebuilt the byte-identical corner source (26 owned declarations, standard three axioms, zero diagnostics) and reviewed all six semantic components: the linear pair extension, the independence reductions, the global shear and its fixed negative half-space, the exact corner straightening with both axis formulas and the whole-axis image, the translated corner with the exact local-pair identity for every set, and the arc chart with exact endpoints and complete finite arc image. No semantic defect. Limits: relative to the selected linear chart, no corridor/compact support/global rays/tubes; the map parametrizes the corner by the axis (the useful direction). Separate DS-001 shear family is a different elementary shear (already reconciled).",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "deepseek",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
