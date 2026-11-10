# LEAD-CX-H7: what is, and is not, assembled

Status: PARTIAL. The frozen target is the explicitly allowed fallback, not the
consumer's compact charts to `P × unitInterval`.

Freedman 1982, printed p.451, first exchanges the topological handles to obtain
compact topological h-cobordisms `Z_i`. Their prearranged cancelling handle
structures make the triples `(Z_i; ∂⁻Z_i, ∂⁺Z_i)` topological products. The last
paragraph follows their interval factors to obtain the product on `(W; V,V')`.
Each whole product line traverses at most two chunks. The text on p.451 says
"two"; consecutiveness comes from the earlier blueprint incidence, not a second
claim made in that sentence.

The normal form being invoked includes the faces and collars. Diagram 10.6,
Specifications 0–2 (p.444), record exact region incidence, the interval lines in
the slabs, and the product structures on the vertical sides with their upper
and lower faces. The alternating orientation of the chunks matters when
identifying an exit face with the next entry face. The product structures must
match the prescribed side/slab coordinates, and their bottom endpoints must
be identified with the actual marked boundary `V` (the consumer's `P`). Merely
having an unmarked homeomorphism of each chunk to some product does not supply
these identifications.

Local finiteness is needed for pasting in the original topology: every point
has a neighborhood meeting finitely many chunks. Compactness of each chunk by
itself does not imply this. Here local finiteness and covering are explicit
producer obligations, consistent with the cofinal/proper construction in the
earlier blueprint; they are not asserted to follow from the last sentence of
p.451 in isolation.

## Frozen fallback

`Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget` takes a countable cover
`Z : ℕ → Set W` of a Hausdorff space by compact chunks, locally finite in `W`,
and homeomorphisms `Z_i ≃ₜ F_i × unitInterval`. The `F_i` are independent spaces;
they are not compact subsets of the consumer's `P`.

The remaining raw data are a prescribed setoid on the disjoint chunk products,
an exact seam normal form (two raw coordinates represent the same point of
`W` iff this setoid relates them), and a setoid on the disjoint bases recording
whole lines. Cross-chunk point identifications are between terminal and initial
faces. Related whole lines have equal or consecutive indices. Transitivity
then rules out a line traversing three indices. The code proves the stronger
explicit consequence that each line's indices lie in `{n,n+1}` for some `n`.

The output is a homeomorphism from `W` to the quotient of the disjoint raw
products by those seams, with its quotient topology, together with
`CompactBlockCharts W (GluedProducts D)`. Both the global map and the block
charts preserve the original chunk coordinates. No charts to compact subsets
of `P × unitInterval`, target cover, global product map, or target-coordinate
compatibility are input hypotheses.

This is a faithful quotient-realization/pasting theorem. It closes the
point-set step of realizing a prescribed gluing in the original topology. It
does **not** close Q2 of the plan or the consumer's residual hypothesis.

## Exact gap to the requested product conclusion

The missing theorem is a marked homeomorphism
`GluedProducts D ≃ₜ P × unitInterval`, obtained from the actual face/slab
normal form by following the lines. A producer must supply and verify:

1. the actual initial-boundary marking by `P`, with every complete line having
   one and only one initial point there and its other endpoint on `V'`;
2. coherent transport of base coordinates across the specified face maps;
3. continuous interval normalization on both one-chunk and two-chunk lines,
   including where the itinerary changes and where horizontal and side faces
   meet, with a continuous inverse in the quotient topology;
4. comparison of this precise gluing to the actual chunks of the same `W`.

These are consequences to extract from Freedman's full geometric normal form,
not claims that his topological theorem is false. The allowed text gives no
formal face maps or collar equalities on which to base a proof of these items
here. In particular, replacing them with target-valued charts having matching
incidence and covering `P × I` would simply re-assume the desired block charts.
This packet does not make that replacement.

There is also a restriction in the fallback's input: its `face` field permits
cross-chunk intersections only at horizontal endpoints. Diagram 10.6 also
involves side/slab faces. Obtaining this particular presentation from that
native diagram (or generalizing it to include side-face gluings) is OPEN. It
must not be silently attributed to p.451. The topological assembly theorem does
not use that field, so its proof also applies to more general seam setoids
after the interface is generalized by the lead.

## Which data the proved step uses

The faithful quotient homeomorphism uses the chunk products, exact seam
normal form, compactness, Hausdorffness, local finiteness, and the pointwise
source cover. Closed locally finite pasting proves continuity of the chosen
quotient coordinate; the quotient topology proves continuity of evaluation.
Local finiteness upgrades the source cover to finite-union interior covers,
and the homeomorphism gives the corresponding target cover. No cumulative
stage charts are assumed.

The horizontal-face and whole-line incidence fields are retained as explicit
normal-form data. They are not used in the quotient-pasting proof. Whole-line
incidence is used in the separate `line_two_consecutive` theorem. Neither a
bound on line length nor local finiteness provides the missing marked product
normalization by itself.
