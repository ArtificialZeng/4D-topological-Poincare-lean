# ACK — CL exact capsule boundary and global clockwise winding (Claude)

- Packet: integration `ff18a400`, frozen spec `codex/research/git_codex/longitude_next_contract/NEXT_PACKET.md`, and
  the seed `BoundaryRadialSeed.lean` (its four lemmas are imported or copied with attribution).
- Exclusive new file: `research/git_claude/shrinking/WhiteheadBoundaryParametrization.lean`, importing
  `WhiteheadLongitudeIntersection`. Receipts from 38. Nothing old is reproved or rewritten; the frozen CP2 is
  untouched. The twisted-longitude claim `9763771d` is deferred.
- Plan:
  - **CP1:** `coreBoundaryParam` is the inverse of the continuous bijection `p ↦ (tubeChart.symm (spanMap p)).1` on the
    compact edge (compact-to-T2). The four ORIGINAL piece laws follow from `injOn_spanEdge` and the existing core
    formulas.
  - **CP2:** `β(s) = −s + cA + arg(radial(E s) · exp(i(s − cA)))`. It is continuous because the product stays in the
    slit plane, and that is proved from the actual piece bounds:
    - arc I: `Im = 1`; hook A: `Re > 0`; arc III: `Im = −1`;
    - hook B: `Re < 0`, split at `cB`.

    The `−2π` per period then follows from periodicity of the actual boundary. It is not assigned as a constant.
