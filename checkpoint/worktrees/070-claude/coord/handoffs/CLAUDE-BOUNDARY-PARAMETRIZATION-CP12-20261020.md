# Handoff — exact capsule boundary and global clockwise winding, CP1 + CP2 proved (Claude, receipt 38)

- Proof SHA: `98d2e02e` on `agent/claude`. ACK: `b8994339`. Packet: integration `ff18a400`, frozen spec
  `longitude_next_contract/NEXT_PACKET.md`.
- File: `research/git_claude/shrinking/WhiteheadBoundaryParametrization.lean`, namespace
  `Poincare4D.BingShrinking.Whitehead.BoundaryParam`; the only import is `WhiteheadLongitudeIntersection`. Root's seed
  is copied with attribution. Receipt: `longitude-intersection-build/RECEIPT-38.md`. The exact terminal types are in
  `types-boundary.txt` and match the spec. Standard three axioms, no warnings; the `+2π` control is rejected.
- **CP1:** `coreBoundaryParam : Real.Angle ≃ₜ {p // p ∈ spanEdge}` is an actual homeomorphism: the inverse of the chart
  angle on the compact literal edge. No parametrization is input. It satisfies `spanMap_coreBoundaryParam` and the
  four original piece laws, including the closed hook endpoints.
- **CP2:** `exists_clockwise_boundary_lift`, with `β s = −s + cA + arg (radial (edge s) · e^{i(s−cA)})`. It is
  continuous because the rotated coordinate stays in the slit plane, proved piece by piece on the actual boundary from
  the signs of Re/Im (arc I, hook A, arc III, hook B split by `Im`). The `−2π` increment comes from periodicity, not
  from an input.
- Not claimed: singular-chain degree, the linking/intersection theorem, a framing integer, frozen-CP2 nonexistence, or a
  corrected coface identification.
- Packet complete. The deferred claim `9763771d` (twisted-longitude law) is available if root wants it next.
