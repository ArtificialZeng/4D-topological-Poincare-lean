# LEAD-CX-PCOLL-A2, continuation 5 (lead: Claude, 2026-11-14): injectivity and embedding through ONE continuous readout

Accepted by the lead's gate `AcceptPCollA2Cert` (commit `c984ae9311`): `PCA2Certified`, the angular bounds, same-cone injection, opposite-cone
exclusion, core/core injection, the relative polar/block chart with its closed normal face. Same scope, boundaries, prefix `PCA2`, output cap
8 KB, probe first, strikes = official builds, never edit or rebuild an exit-0 module. Off-tubes and negative-depth smoothness belong to the
other worker (`OffTubesAnnulusProduced` is already reduced to YOUR injectivity by `offTubesAnnulusProduced_of_inj`).
You were right that the coarse-region route fails (`cReg` overlaps the local and outside chart ranges); drop it.

## Route: a continuous left inverse (readout) of the produced map
1. `PCA2ReadoutDef`: define, on the block of tube `k`, a readout `R : FiniteKinkPlumbing.Space sign → ℂ × ℂ` (phase-unwrapped modulo `ℤ`, depth,
   normal coordinate) piecewise by the INVERSE pinned formulas: on the local and outside pieces the explicit inverses of `local_formula` and
   `outside_formula` (unwrapped coordinates on the EXTENDED disk, as your HANDOFF says), on the cone pieces the certificate's inverse of
   `jPolarR2` (your accepted `SBA5`-style junction inverse pattern: invertible derivative on the closed box, `InjOn`, open image), on the core the
   attaching-torus inverse. Each piece of `R` is defined on the image of the corresponding phase window of the produced map.
2. `PCA2ReadoutAgree`: on overlaps of piece images (only near the shared phase endpoints, by the angular bounds you proved and the phase
   ordering), the piece inverses agree — because the pinned formulas agree at the endpoints and each piece map is injective near there.
   State the overlap claim exactly first; if two piece images overlap AWAY from the shared endpoints, that is a collision: write it down with
   numbers and stop that branch.
3. `PCA2ReadoutLeft`: `R (producedMap q) ≡ q` modulo the `ℤ` phase shift, for every `q` in the parent side. Then
   `FundamentalInjectivityProduced hJ` follows at once.
4. `PCA2ReadoutEmb`: continuity of the produced map (piecewise on a finite closed cover by phase, matching at the endpoints) and continuity of
   `R` on the image of each phase window ⇒ topological embedding; openness of the image relative to the block from the local homeomorphism
   property of each piece (your `isOpenEmbedding_polarBlock`, `pcollCornerHomeo_holds`, the outside formula) plus the interface step 2 ⇒
   `EmbProduced hJ` via `IsOpenEmbedding.of_continuous_injective_isOpenMap` or `IsEmbedding` + open range.
5. `PCA2MainS3`: the certified and noncertified conditionals with ONLY `SmoothNegProduced` left (use `offTubesAnnulusProduced_of_inj`; if its
   module is not importable from your scope, state the composite theorem for the owner instead). Audit `PCA2Audit6`, `REPORT.md`, `HANDOFF.md`.
Modules ≤ 300 lines each. Final message (≤ 20 lines): status, official exit codes, exact hypothesis lists, `HANDOFF.md` path.
