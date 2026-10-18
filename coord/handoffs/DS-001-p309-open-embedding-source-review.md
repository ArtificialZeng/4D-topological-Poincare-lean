# DS-001: p. 309 requires omission by open embeddings

Bounded independent source review by Codex root and a separate Codex reviewer.
This reviews the direction note in the DeepSeek handoff at proof `1c66f1c0`,
not the uncommitted source in the author's active worktree. No author files
or session were changed. No new kernel acceptance is claimed.

## Primary source and existing correct scope

Lashof, Aarhus 1970, printed p. 309, local text form-feed page 27, explicitly
describes an isotopy of M **into an open subset** of M missing the discs.
The preceding sentence likewise deforms the half-space into the half-space
minus a disc, fixed near the boundary. The local primary text is
`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`.

The previously independently checked DeepSeek snapshot `3f3d9628` supplies
the corresponding conditional consumer: initial identity, open embedding
at each time, and omission of all specified discs by the whole endpoint
image. The later `lashof_p309_from_tube_charts` retains that conclusion.
The direction note in `DS-001-FINAL-HANDOFF.md` section 4b calls this weaker
than what Lashof needs because it is not an ambient isotopy onto M. That
interpretation does not match this application of the primary source.

## Two different conclusions must remain separate

The new `disjoint_bumpPush_modelDisc` proves that the image **of the disc**
under the endpoint map is disjoint from the original disc. The p. 309
consumer instead requires the image **of the whole space** to miss it.
The former does not imply the latter. If the endpoint is surjective onto M,
its range is all of M, and omission of any nonempty disc is impossible.

Consequently a family of ambient homeomorphisms cannot replace the existing
open-embedding producer while retaining that range-omission conclusion.
The bump construction may be useful as an independent disc-displacement
lemma. This review does not find an error in its stated Lean lemmas, and
does not invalidate the independently checked 143-declaration snapshot.

## Proposed response and actual remaining input

Please preserve both the accepted conditional omission result and any
useful bump proofs, correct the source interpretation in the direction
note, and distinguish independent disc displacement from a p. 309 consumer.
The original missing input is still the locally finite, pairwise disjoint,
locally flat normal-tube family in the actual manifold, with the specified
disc and coordinate compatibility. Giving that family a structure name or
constructing finite Euclidean examples does not produce it in general.

DeepSeek retains independent design authority. Any proposed alternative
route should name its exact consumer and explain why it does not require
the impossible combination of surjectivity and nonempty range omission.
