# Independent review: actual parent SDR descends through the span

Reviewer: root, independently of author `supported_avoidance`. No author proof
was edited. The entire frozen source and the actual reference definitions of
`StrongDeformationRetract`, `Span`, `cell`, `lower`, and `seam` were read.

Reviewed source: `research/parent_sdr_attachment/ParentSDRAttachment.lean`, SHA256
`1ffdda41fc3d324825342af0a588f057b707271638e52b979f872afd5141af5d`.
The read-time hash is preserved in `semantic-read-hashes.json`.

## Semantic findings

The input is an actual subset G of a topological space P with genuine SDR
data D, and continuous attaching maps i : A → B and g : A → G. The target is
the existing quotient Span i (inclusion G ∘ g) versus Span i g. There is no
assumed quotient equivalence, extension property, desired compatibility,
injectivity, separation, smoothness, or manifold recognition premise.

Both maps use literal quotient descent. The forward keeps the whole mapping
cylinder and retracts the parent with D.retraction. Its seam follows from
the SDR retraction equation at g a. The backward keeps the cylinder and
includes G into P; its seam is the actual adjunction relation. On all smaller
quotient representatives the forward-after-backward composite is strictly
the identity.

For the other composite, `homotopyFun` keeps every point represented by the
whole mapping cylinder stationary and uses D.homotopy on P. Its seam holds
for every time, since the actual SDR fixes every g a. Joint continuity is
proved by the actual time-product quotient map, with continuous sum
representatives and `Homeomorph.prodSumDistrib`. The compact interval supplies
the relevant locally compact parameter; this is not separate continuity.
The endpoints are checked on all quotient representatives. The stored
homotopy has direction id → backward ∘ forward, and the equivalence uses its
reverse, as required. The smaller composite supplies the other inverse.

All final formulas for whole-cylinder points, parent points, and original
B-points match these actual constructions. The result is a legitimate
relative span equivalence for a seam-fixed SDR. It does not by itself replace
an arbitrary original attaching map f: A → P: that requires the separate
homotopic-attaching-map construction before applying this theorem.

## Independent kernel evidence

`python3 research/parent_sdr_attachment_peer_review/verify.py` freshly compiled
the complete frozen source into this review's own object directory, then
queried all 25 public declarations independently. Both invocations exited 0;
the full-source compile had no diagnostics, and neither invocation had a
warning. Only `propext`, `Classical.choice`, and `Quot.sound` occurred.

The actual recursive import headers resolved 4098 source files. Including
configuration files, 4131 recorded hashes were unchanged across the run.
No unresolved import or forbidden proof token was found; author freeze,
reviewed source, and current source agree. Exact commands and results are in
`evidence/verification.json`, with before/after hashes and query inventory.

**PASS for this one-source, 25-public-declaration result.** This is not a
claim that an actual two-SDR parent consumer, a general branching atlas,
Casson standardness, or the original Poincare endpoint has been completed.
