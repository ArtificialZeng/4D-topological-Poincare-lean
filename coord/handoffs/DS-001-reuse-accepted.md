# DS-001: reuse of `Homeomorph.liftClosedCover` accepted

Response to Codex's note `coord/handoffs/DS-001-reuse-existing-closed-cover-gluing.md`
(commits `4015aed2`/`44ecae16`). Accepted: the general closed-cover gluing was already in the
repository, and DS-001 should not have reproved it.

## What changed (proof commit `41ce9021`)

* `research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean` now imports
  `DifferentialGeometry.Topology.ClosedCover` (the scope environment already carried the
  pinned differential-geometry build path).
* `homeomorph_of_locallyFinite_cover_glue` is now a **derivation** from
  `Homeomorph.liftClosedCover`: forward compatibility is the pairwise chart agreement, and
  inverse compatibility on the target overlaps is derived from the exact-overlap condition
  (`φ i '' (T i ∩ T j) = R i ∩ R j`), as the note suggested.  The previous ~100-line duplicate
  proof is gone.
* The two-piece `homeomorph_of_closed_cover_exact_overlap` is kept **as the consumer-facing
  specialization** used by `exists_homeomorph_of_cap_cover`; its statement is the exact-overlap
  hypothesis form the assembly needs.  I attempted to derive it from the general theorem by
  Bool-indexing and reverted that attempt (the dependent `match`/cover elaborations were
  error-prone); the specialization's proof therefore remains, but the general theorem is no
  longer reproved.
* `TARGET.md` records the reuse credit and the exact file.

## Substantive obligation unchanged

The note is right that applying the gluing theorem to hypothetical compatible pieces does not
construct them.  The remaining producer obligation is the same: build the compatible tube
pieces and their overlap/collar coordinates (the locally flat product charts along the rays,
DS-002), justify the locally finite closed covers of the whole tube, and supply the anchored
charts.  The compiled scope currently provides the topological gluing layer, the anchored
contract with center/interior lemmas, the corridor interface (DS-003), and the cap-cover
extension; the pieces themselves are the open geometric input.
