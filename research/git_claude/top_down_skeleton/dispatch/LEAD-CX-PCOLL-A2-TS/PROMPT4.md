# LEAD-CX-PCOLL-A2-TS, continuation 4 (lead: Claude, 2026-11-16): `SmoothNegProduced` — the interface via `jLocalR2`, checked against the definitions

Accepted (gate `AcceptPCollA2ShellRefutation`): your `produced_shell_noncoincidence`. You were right and the lead's premise was wrong: inside
the box the cone formula is NOT the plain local formula. Same scope, boundaries, prefix `PCTS`, output cap 8 KB, probe first, strikes = official
builds. This time the lead read the definitions (`PCollStatementsR2.lean` l. 42–55, `PCollStatements.lean` l. 90–93, `PCollR2Sanity.lean` l. 26):
- `jPolarR2 = jLocalR2 + jWeightR • (jOut − jLocalR2)`, `jLocalR2 = jLocalR` with radial part lowered by `jCut η₀ X · (D̃ − D)`,
  `jCut η₀ X = Real.smoothTransition (2 − 2|X|/η₀)`, `X = q.1.re − jTau j`.
- `jWeightR = 1 − smoothTransition (2 · jSide j · X / D̃)` when `D̃ > 0`: it is `1` for `jSide j · X ≤ 0` and `0` for `jSide j · X ≥ D̃/2`.
- `jLocalR2_far`: for `η₀ ≤ |X|`, `jLocalR2 = jLocalR` (PROVED in the frozen package).
Consequences (verify each numerically in `dev/num/` and by a probe lemma BEFORE building on it; record in `PLAN4.md`):
(A) Side `jSide j · X ≤ 0` of the box: `jPolarR2 = jOut`. So across the box edge `jSide j · X = −η₀` the produced map is the OUTSIDE formula
    on both sides — a genuine coincidence on an open set; the outside compat you proved extends across that edge unchanged.
(B) Side `D̃/2 ≤ jSide j · X < η₀` (and `D̃/2 ≤ (ε+κ)/2 < η₀` by `cone_fits`): `jWeightR = 0`, so `jPolarR2 = jLocalR2`. For
    `jSide j · X ≥ η₀`: the local formula `jLocalR = jLocalR2` by `jLocalR2_far`. Hence on a two-sided phase neighbourhood `N` of the edge
    `jSide j · X = η₀` the produced map is the single formula `diskChart ∘ jDisk ∘ jLocalR2` (inside: cone branch with zero weight; outside:
    local branch, using the identity between `localPoint` and the port-disk image of `jLocalR` near the port that your `cone_disk_formula` /
    the A2 scope's pinned formulas give).
## Items
1. `PCTSEdgeFormula`: (A) and (B) as lemmas about `producedMap` on explicit two-sided open phase intervals around the two box edges.
2. `PCTSEdgeSmooth`: `jLocalR2` is `ContDiffAt ℝ ∞` at every negative-depth point of `N` DIRECTLY from its definition (not from the junction
   certificate, which covers only the open box): `jLocalR` smooth (your local lemmas / `PCA2Smooth` with margin `3η₀/4`, admissible because the
   preparation has `ε + κ ≤ 5η₀/8`; check the actual constants), `regDepth` smooth at negative depth, and `jCut η₀` smooth near `|X| = η₀`.
3. `PCTSEdgeDeriv`: invertible derivative of `jLocalR2` on `N`: inside the box from the certificate (there `jPolarR2 = jLocalR2` on an open
   set, so the derivatives agree); outside from the local formula; AT the edge: `jLocalR2 − jLocalR = −jCut · (D̃ − D) · e_r` has zero
   derivative there because `Real.smoothTransition` and its derivative vanish at `0` (it is `0` on `(−∞, 0]` and differentiable), so
   `fderiv jLocalR2 = fderiv jLocalR` at edge points, invertible by the local facts with margin `3η₀/4`.
4. `PCTSEdgeCompat`: both-direction `compatOn` on the two edge intervals (same IFT argument as your cone proof); `PCTSInteger`: phases near
   integers by `pieceMap_periodic`; `PCTSSmoothAll`: cover a whole `negWindow` by cone, local, outside and edge intervals +
   `compatOn_open_cover` ⇒ `smoothNegProduced_of_inj` (or without `hI`); `PCTSMain4`; audit `PCTSAudit4`; `REPORT.md`, `HANDOFF.md`.
If (A) or (B) is false for the produced map, prove the counterexample as you did, and say exactly which piece formula the produced map uses on
each side of each edge (with the lemma names): the lead needs the true piece table. Final message (≤ 20 lines).
