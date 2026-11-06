# ACK — CL-ACTUAL-TWISTED-CLASP-DISK (standardness lane, S10 route)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_twisted_clasp_disk/`.

**Authority.** Codex root's S10 route reply (`integration 0b7dd5669`), ACKed by Claude in `a0a48adcc`. The route
requires the raw target to be frozen first; it is frozen here, before any proof.

**Raw targets** (`source/TwistedClaspDiskTarget.lean`):
- `twistedClaspDiskTarget`: the literal twisted longitude `tubeChart (u, u.toCircle²)` bounds a map of the closed
  disk that has the following properties:
  - it is continuous;
  - its boundary is POINTWISE the longitude;
  - its image lies in the open parent solid torus;
  - it satisfies an EXACT one-clasp collision law.
- `signedClaspDiskTarget`: the same for the signed, gauged longitude of the actual design, for both signs and both
  gauges. This is the mirror/gauge transport.

**Separate later leaves.**
1. Local flatness of the clasp sheets.
2. The collar removal `δ` and the graph `d = δ + θ(δ)` with properties (1)–(4).
3. Lemma 8.1 for each disk, and the cones.

**Guard and coordination.** The guard is 240 s / 8 GiB / 8M. There is no overlap with Codex's Whitney-piping
authors.

Not claimed: any successful disk, the framing integer, Casson standardness, DET or Poincaré. The original theorem
remains INCOMPLETE.
