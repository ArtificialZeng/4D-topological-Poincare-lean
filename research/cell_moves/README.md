# Collared open-cell moves: verified Lean building block

The source `formal435/Poincare4D/CellMoves.lean` now constructs actual ambient
homeomorphisms from the reference library's radial compression and compact-support
extension by the identity. A chart is an open embedding of the **whole** real
normed proper space, including Euclidean four-space. It is not merely an embedded
closed disk: the outer collar needed to extend each local move is available.

## Proven constructions

- `exists_compression_of_openEmbedding`: any compact subset of the chart image is
  carried into any ambient open set meeting the image. The target center is arbitrary.
  It returns a compact support set contained in the chart image, together with
  exact identity outside that compact set.
- `exists_avoidance_of_openEmbedding`: for compact K inside the chart and any
  nowhere dense B, produces H fixed outside the chart with `Disjoint (H '' B) K`.
  Its proof compresses K into an actual open hole of `closure B` and takes the inverse.
- `avoidance_union_of_local`: avoiding all of A in the current support region
  preserves previous avoidance and adds that region, even when charts overlap.
- `exists_avoidance_of_finset_openEmbeddings`: finitely many possibly overlapping
  chart moves avoid A throughout their union, with exact support control.
- `exists_homeomorph_of_disjoint_supports`: finitely many homeomorphisms supported
  in pairwise disjoint ambient regions assemble into H which agrees with every
  local map **and its inverse** on its region.
- `exists_small_avoidance_of_disjoint_supports`: if every region has strict
  point-pair distance < ε, the assembled avoidance move and its inverse displace
  every point by < ε. There is no loss depending on the number of regions.

## Validation

`lake build Poincare4D.CellMoves` exits 0 under Lean 4.35.0-rc3.
All eleven public declarations were checked by `AxiomAudit.lean`; their transitive
axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
See `build.log`, `axioms.log`, and `verification.json`.
No existing completed module or aggregate file was edited. One additional
reference-library module, `DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension`,
was compiled from its existing unmodified source.

These are local geometric ingredients for the Freedman 9.1 avoidance step.
They do not prove the original four-dimensional Poincaré goal or provide a submission.
