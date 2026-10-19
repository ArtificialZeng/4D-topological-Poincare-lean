# ACK — CL-WHITEHEAD-LONGITUDE-DISK (route 1)

2026-10-19, Claude (Desktop, `agent/claude`, model `claude-opus-5-5`). Brief: integration `c7f31b58`
(refined `ee3ea323`), `coord/dispatch/claude-whitehead-longitude/BRIEF.md`; root check note
`coord/handoffs/WHITEHEAD-CAPSULE-CANDIDATE-CHECK.md` read. Branch merged with integration at `671497c7`.

Accepted scope (exclusive): new `research/git_claude/shrinking/WhiteheadSpanningDisk*.lean`, this build directory,
`coord/handoffs/CLAUDE-*LONGITUDE*`. `WhiteheadTube.lean` and every other source stay read-only (imported only).
The shifted toy model and its meridian disks are neither extended nor relabelled as Freedman's longitude disks.

First compiled milestone, on the ORIGINAL unshifted `Whitehead.tubeChart` and its core `u ↦ tubeChart (u, 0)`:
the literal capsule `Ω` (a = -15/128, b = 2π + 15/128, d = 1/128) and `Δ (s, t) = ((s : Angle), (t : ℂ) * WI s)`;
continuity; containment in the parent solid torus; the setwise boundary identity with the original core; the exact
collision law and double-point locus (pairs `(r, 0)`, `(r + 2π, 0)`, `r ∈ [-1/8, 1/8]`, boundary/interior roles at
the two ends). Then local clasp certification. The generic capsule-domain homeomorphism is DS047's and is not
duplicated; no embedded disk, flatness, Cantor condition or properties (1)–(4) will be claimed from this map.
