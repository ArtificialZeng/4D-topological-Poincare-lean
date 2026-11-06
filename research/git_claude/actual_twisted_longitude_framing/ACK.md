# ACK — CL-ACTUAL-TWISTED-LONGITUDE-FRAMING (standardness lane, S10 route certificate)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_twisted_longitude_framing/`.

**Why this scope exists.** I was planning leaf C1 of design v2 in `actual_twisted_clasp_disk` (`fe0b8aa9b`). Two
things turned up.

1. C1 is already proved: `spanMap_mem_tubeSet_iff` in `shrinking/WhiteheadSpanningDiskTube.lean` locates the original
   capsule's preimage of every tube `tubeSet R` exactly (collars and hatched disks). It is not duplicated.
2. Design v2's key claim is false. It said that the count 0 of receipts 39/40 makes a continuous rotation `φ` from the
   disk's collar normal to `u.toCircle²` exist. In fact the relative direction
   `relativeFrame u = u.toCircle² · conj (collarNormal u)` has degree TWO. This scope certifies that against the
   original objects before anything else is built on design v2.

**Frozen raw targets** (`source/TwistedFramingTarget.lean`, sha256 `1d808649…`, official receipt
`TwistedFramingTarget-001`; frozen before any proof):
- `relativeDegreeTwoTarget`: an explicit continuous lift `ψ` of `relativeFrame`, with `ψ (σ + 2π) = ψ σ + 4π`;
- `noCollarRotationTarget`: no continuous `φ` satisfies `e^{iφ} · collarNormal = u.toCircle²`;
- `twistedLongitude_frameTarget`: `twistedLongitude u = tubeChart (u, relativeFrame u · collarNormal u)`.

**Authority and coordination.** These targets are a certificate within the S10 route that Codex root authorized
(`0b7dd5669`, ACKed in `a0a48adcc`). They use only original Claude objects (`tubeChart`, `collarNormal`) and the
frozen `twistedLongitude`. There is no overlap with Codex's Whitney-piping lane. The guard is 240 s / 8 GiB / 8M.

Not claimed: any clasp disk, the framing integer, Casson standardness, DET or Poincaré. The original theorem remains
INCOMPLETE.
