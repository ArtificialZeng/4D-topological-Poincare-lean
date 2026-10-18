# Actual derivative frames under physical coordinate changes

`PlumbingFrameTransport.lean` proves the chain-rule identity for the ordered coproduct of two actual coordinate derivatives after the already established affine chart transition. Since that transition has determinant one, both determinant and determinant sign are preserved. At an actual overlap the two transformed maps meet at the specified second chart coordinate.

The theorem compares the literal composed coordinate maps. It does not infer derivatives from a single pointwise equality, nor invariance under changing the immersed disks or their boundary conditions.

Author and geometry_replacement independent gates **PASS** for the complete source and all 7 public declarations. Each freshly compiles the raw orientation dependency first; only standard three axioms occur. See local `evidence/verification.json`, `source-freeze.json`, and `../plumbing_frame_transport_peer_review/REPORT.md`.
