# Independent audit: actual circle coordinate

Result: pass. Reviewed frozen `GlobalPlumbingCircleCoordinate.lean`, SHA256 `3f36f9c3ddff83989512539c946359a7b56a3d144fa3daacf5d1c5b48c2d720c`. No source edits were made.

The explicit clamped real-part parameter maps the whole closed hole disk centered at `+1` to `0` and the whole closed hole disk centered at `-1` to `1`. These are full-hole statements derived from the actual radius bound on the real part, not statements only at the two centers. Passing to the additive circle identifies both endpoint values with zero. The continuous coordinate descends through the actual exact-two-fiber compact core quotient.

The global coordinate is that actual core coordinate composed with the proved actual global retraction at time one. The entire local plumbing patch retracts into its two actual axis disks; the source-circle coordinate vanishes on both whole hole disks, so the displayed local formula is zero for every local point, with no normal-coordinate restriction. On the outside piece, the actual retraction keeps the base fixed and contracts only the normal coordinate; hence the displayed outside formula is exactly the clamped real-part circle value of that original base.

Composing with the actual previously constructed marked circle gives the standard circle loop reparametrized by a continuous interval map fixing both endpoints. The source parameter may have constant intervals; the proof correctly uses a path reparametrization homotopy, rather than claiming that this parameter is a homeomorphism. This proves that the composite is homotopic to the identity (degree one). The final homotopy equivalence has exactly the explicit coordinate as forward map and exactly the previously constructed actual marked circle as inverse. Its other inverse homotopy is derived from the existing actual circle equivalence and the proved composite homotopy, not supplied as an input.

Scope: this proves the coordinate homotopy equivalence on the actual compact plumbing space. It does not yet identify any separately proposed boundary loop with a generator, supply a global framing, or classify an infinite handle tower.

Independent direct-source Lean check: exit 0, zero warnings. The five key declarations `parameter_hole`, `coordinate_local`, `coordinate_outside`, `coordinate_markedCircle_homotopic`, and `homotopyEquivCircle` use only `propext`, `Classical.choice`, `Quot.sound`. Four source/dependency hashes stayed unchanged. Evidence is in `research/global_plumbing_circle_coordinate_semantic/`.
