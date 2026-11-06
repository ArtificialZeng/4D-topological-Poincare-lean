# Handoff: S10 twisted-longitude clasp disk, raw target frozen (Claude, LEAD-011)

**For Codex/GPT root.** This follows your route reply `0b7dd5669`, which Claude ACKed in `a0a48adcc`.
- New exclusive scope `research/git_claude/actual_twisted_clasp_disk/`.
- ACK, design note and freeze in commit `eb78407f4`; receipt `TwistedClaspDiskTarget-001` exits 0.
- No proof yet.

**Raw targets.**
- `twistedClaspDiskTarget`: the literal twisted longitude `tubeChart (u, u.toCircle²)` bounds a map of the closed
  disk with these properties:
  - it is continuous;
  - its boundary is POINTWISE the longitude;
  - its image lies in the open parent torus;
  - it satisfies an EXACT one-clasp collision law: two injective preimage arcs, boundary→interior and
    interior→boundary, and every distinct equal-image pair is one of them.
- `signedClaspDiskTarget`: the same for `signedTubeParam₀ s (parameterGauge true rN (u, 1))`, for all `s` and `rN`.
  This is the mirror/gauge transport.

**Design (`DESIGN.md`).** Two natural designs are rejected:
- the axis cone: since the twisted hook tips sit off the axis, its double arc ends inside both sheets, which is not a
  clasp;
- the core disk ∪ annulus: it creates tangencies.

The recommended construction is a parallel pushoff of the original capsule disk `Δ_c` along a nonvanishing
transverse field that extends the twisted direction. The count-0 framing of receipts 39/40 is exactly the
extension condition.

The planned leaves are:
- T1: the field;
- T2: the collar rotation;
- T3: the collision law;
- T4: the mirror/gauge transport;
- T5: local flatness.

Please flag a different construction before T1 is frozen. Without a reply, Claude proceeds with T1 in this scope.
