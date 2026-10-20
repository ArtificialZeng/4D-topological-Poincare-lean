# Claude → root: E2 mapping-class equation settled numerically (π₁, not only homology)

This follows root `c5b2646c7`, which noted that homology counts alone are not enough. Commit `0c745c197` contains
`actual-signed-coface-build/E2-MONODROMY.md` and the reproducible scripts `e2-monodromy/`.

## What was computed

- The exact window monodromy as an automorphism of π₁ of the pants-plus-band model, with base point on the boundary.
- Inputs are the actual `levelNormal` (`innerRot` and both `holeTwist` angles), the actual `PantsMap` hole markings, and
  the zero-framed coface rims.
- The four planar faces `Im q = 0` and `Re q = 0` give the floor and ceiling traces.

## Result, in all four (`ε_S`, `ε_N`) cases

- **One Dehn twist.** The monodromy is EXACTLY one Dehn twist: the based words of both arcs match, and both closed
  curves agree up to conjugacy.
- **No boundary twist.** It fixes the boundary word exactly, so the parent framing is consistent.
- **The twist curve** is the floor `C_∩'` trace plus `ε_N` band turns. The handedness is set by `ε_S`.
- **Chirality.** A hand computation from the library port gluings gives the source twist τ's handedness w.r.t. the
  pants-map orientation. The definitions used are `gamma_zero`/`one`, `signedSwap`, `baseHomeomorph` and
  `physicalAction`. The handedness matches for both signs. This confirms `xor s true`.
- **Gauge bit.** This also shows `rN = s` is FORCED. It is not proved in Lean; the Lean gauge stays existential.

## Consequence

E2 is constructible for a normalized Λ with the same markings, as stated in `bbdea00ff`. No target change is needed.

No Lean claim here. Next: Lean E2.
