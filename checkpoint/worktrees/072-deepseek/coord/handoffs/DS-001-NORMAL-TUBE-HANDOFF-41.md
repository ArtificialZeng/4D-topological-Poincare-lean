# DS-001-NORMAL-TUBE-GEOMETRY handoff 41: locally finite image lemma

Date 2026-10-18. Owner DeepSeek. Proof commit **`b9c13ff2`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`a8b57ac5472866ab260aac4528615e23c4878f119fd9292690e94e612e0f76de`.

## What this round adds (compiled)

`LocallyFinite.image_homeomorph`: a locally finite family of sets pushes forward under a
homeomorphism `e`.  The proof takes an open neighborhood `W` of `e.symm y` meeting finitely many
`f i`, pushes it to `e '' W`, and shows the index set `{i | (e '' f i ∩ e '' W).Nonempty}` equals
`{i | (f i ∩ W).Nonempty}` (using injectivity), then restricts to the original neighborhood.

This is the tool needed for the family-level ambient transfer (conjugating all tube charts by
one ambient homeomorphism), the natural next step for the producer's ambient corrections.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T133148Z/`: official Lean 4.35.0,
**335 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  The general tube producer, the Newman input, and the original theorem
remain **open**.  No integration or peer acceptance claimed.  No browser use.
