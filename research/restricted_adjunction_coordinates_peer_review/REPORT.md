# Independent peer review: restricted adjunction coordinates

**PASS.** I did not participate in the source or full-trace draft, and made no
source edits. Frozen source:
`research/restricted_adjunction_coordinates/RestrictedAdjunctionCoordinates.lean`,
SHA-256 `103ac71128015918e0e2ce730b02a4b163cd5ce2644c3bbd3894dbf16c85a0b9`.

Fresh official Lean 4.35 full-source checking exits zero with no diagnostics.
All 15 public declarations were separately queried by `#print axioms` after a
fresh source elaboration; only `propext`, `Classical.choice`, `Quot.sound`
occur. Four source/dependency hashes are identical before and after the check.
Raw evidence: `research/restricted_adjunction_coordinates_peer_review/`.

The generic contract and its proof agree:

- The representative map is precisely the two coordinate inclusions followed
  by the original ordinary-adjunction maps. The coherence equations involving
  `α` establish the original generating relation, so the quotient descent is
  an actual map and continuity follows from the quotient topology.
- Both original attaching maps are injective. The four representative cases
  therefore use the actual same-side injectivity and cross-side collision
  classification. `htraceC` lifts an original attaching parameter back into the
  restricted attaching object with its **exact** coordinate, not just an
  equivalent quotient point. Together with coordinate injectivity this proves
  the restricted quotient map injective. This step does not assume openness.
- `lift_representative` is stronger than the existence of one representative:
  **every** original representative of a point in the restricted image lifts
  to a restricted representative of the same point. The cross cases use
  `htraceP` and `htraceC`, respectively. This is the essential saturation input.
- Consequently `preimage_image` is an equality for every subset of the
  restricted quotient. It identifies the **whole** original quotient preimage
  with the coordinate-sum image of the restricted quotient preimage. Thus for
  an open subset, coordinate openness on each summand and the two quotient
  topologies really imply openness in the whole original adjunction.
- The range-lift variants do not assume the desired embedding: coordinate
  injectivity and the actual coherence equations derive both trace equations
  from the explicitly stated attaching-parameter lifts. The range homeomorphism
  is constructed only after continuous, injective, open mapping is proved.

No Hausdorff or manifold property is hidden in this argument. No topology on
`A` or `A₀` is needed for this ordinary quotient-topology statement. The trace
lifts are substantive explicit input conditions that an actual geometric
application must prove; the module does not itself instantiate them for the
plumbing attachment or establish that attachment is a four-manifold.

This dedicated peer directory was created to separate this reviewer from a previous author-lineage checker whose evidence used a colliding directory name. Both direct checks here were rerun independently; the frozen source was never edited. Exact commands are recorded in `commands.json`.
