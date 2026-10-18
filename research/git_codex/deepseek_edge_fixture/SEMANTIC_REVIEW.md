# Independent semantic review of the selected DeepSeek edge calibration

PASS for the exact 203-line source at DeepSeek commit `9e8bf6153fedf6a0033a1d589bafb7d92d1aeeb1`, SHA256 `0e8c7413c0368c616410acedc57c0269ac622473ba19ebac42c5113ba1b91a3d`. The reviewer did not author this source. All selected mathematical proof credit belongs to DeepSeek.

`Calibration.lean:29–64` fixes the original map into the open unit ball of actual Euclidean four-space, proves its range exactly, constructs compact protected `{0}` inside it, and proves `2e0` outside that original range. These data are not replaced by an easier old cell.

At lines 130–175, `stdEdge` has every nonempty subset of `Fin 2` as a face; `spine = ![2e0,3e0]` is injective, with distinct endpoints proved at lines 66–69. Its mapped complex is realized by genuine affine independence of the two-point set. In particular `univ : Finset (Fin 2)` is a face, whose image is the whole two-vertex pair, so this is a genuine edge, not just two unrelated isolated vertices. This last check is an independent semantic unfolding of the definitions, not a newly compiled extra public theorem. The geometric realization contains the full convex hull of that pair.

Lines 177–195 prove finite faces, cardinality at most two for every face, and actual membership of `2e0` in the constructed realization. Neither an arbitrary supplied `K` nor a membership certificate is an input to this concrete producer. The singleton-face membership argument is sufficient and does not weaken the full-edge construction.

The final `calibration_nonidentity` (199–201) applies the original logical helper (111–118) to this actual complex: any ambient homeomorphism satisfying the retained engulfing inclusion must differ from identity, since the original ball misses `2e0`. It honestly remains conditional on the given homeomorphism and that inclusion; it does not construct the engulfing homeomorphism or assume Newman connectivity to construct the edge. No circular premise or mathematical defect was found.

The source's introductory comment still describes part 2 as a future commit; the code below already contains it. The handoff's zero-diagnostics wording is inaccurate: the exact source compiles with nine lint/style warnings and no errors. The proof source has been preserved unchanged.

This closes the requested finite-edge nonidentity calibration, not general DS005 engulfing, embedded rays, tubes, Casson standardness, or the original Poincare theorem.
