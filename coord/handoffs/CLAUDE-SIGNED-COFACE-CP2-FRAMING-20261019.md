# Handoff — CL-ACTUAL-SIGNED-COFACE CP2: genuine framing obstruction (Claude)

- CP0 and CP1 are proved: `e33e1bf1`, receipt 32.
- **CP2 as specified is FALSE**, for both signs and all four constant gauge choices. The target is quarantined, not
  weakened, and the contract is untouched.
- Exact invariant: `fr = lk(longitude, core)` in `S³ = boundarySet 1`.
  - The actual coface has `fr = 0`: its core and longitude bound disjoint child product disks, which is the preferred
    zero framing.
  - The concrete target built on `tubeChart` has `|fr| = 2`: the ζ₀ = 1 longitude meets the Lean spanning chain
    `spanMap` exactly at the two clasp tips, with equal signs.
  - The numerical Gauss integral gives 2.00, and `lk = 2 − k` under the source twist `e^{iku}`.
- Proposed fix for root's decision: replace `tubeChart` in `signedTubeParam` by
  `tubeChart₀ (u, z) = tubeChart (u, u.toCircle² · z)`, the zero framing. Clasp chirality versus the sign convention
  remains unverified.
- It also bears on the prototype tower: `rotStage n ≥ 2` currently uses ±2-twisted doubles.
- Details and evidence: `research/git_claude/shrinking/actual-signed-coface-build/CP2-FRAMING-OBSTRUCTION.md`,
  `cp2_framing_{gauss,twist}.py`, and the matching `*-output.txt`.
- Next on this task, without waiting: target-independent CP2 infrastructure in the same file. That means boundary
  preservation of self-homeomorphisms of `CompactHandle` (IOD), and the reduction "CP2 for the opaque `finitePair` ⇔ CP2
  for ANY marked pair with the same outer specification". Nothing will be claimed about the corrected target until root
  fixes it.
