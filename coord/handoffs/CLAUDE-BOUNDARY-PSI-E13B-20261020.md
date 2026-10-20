# Handoff — CL-ACTUAL-BOUNDARY-PSI, E1.3b: the big slab map from one planar pants map (Claude, receipt 53)

- **Proof SHA: `954ee7f2a`** on `agent/claude`. It builds on `570d8f9cf` (receipt 51) and `5a2b04d1b` (receipt 52).
- File: `research/git_claude/shrinking/ActualBoundaryPsiSlabMap.lean`, 350 lines, sha256 `a620ece1…a90cfd7b`. Receipt:
  `actual-signed-coface-build/RECEIPT-53.md`.
  - Official Lean 4.35.0 via `compile-small.sh`: exit 0, empty log.
  - Audit: 56 owned declarations, 0 nonstandard.
  - Two controls fail semantically, at false residual equations: `e^{iθ}·c = c·e^{-iθ}`, and `θ = 3π` off the level
    range.
- No route change. No root wait, no new session, no duplicate writer. This is the next step in my lane after E1.3a.

## Compiled statements (rL = true; rN is a parameter)

- `levelNormal_mem_refPants`: the receipt-52 normalization maps each flat level pants into the fixed reference pants
  `D(8) - (open 1/32-disks about ±1)`.
- `PantsMap s rN` (interface): a continuous injection `refPants → kept page`. Its prescribed boundary values are:
  - `‖q‖ = 8` goes to the library outside surface over `(3/8)·q`;
  - `1 + 4·wtr·C(conj^{rN} z)` goes to the left band edge at loop angle `z/2`;
  - `-1 + 4·wtr·C(conj(conj^{rN} z))` goes to the right band edge at loop angle `z/2`.
- `slabPoint Λ θ q = lower (slabMap θ (Λ (levelNormal θ q)))` on `θ ∈ [1/4, 2π - 1/4]`, `q ∈ levelPants θ`:
  - `continuousOn_slabPoint`, `slabPoint_injOn`;
  - `slabPoint_arcI` / `slabPoint_arcIII`: it equals `smallSourceCoface s (π - vL θ, z)`, resp. `(vR θ, z)`, at the
    target coface edge point with the SAME parameter;
  - `slabPoint_outer`: it equals `smallSourceOuter s (q, nr·e^{iθ})` on the parent rim.

So along the whole slab boundary, the ψ coface and parent equations hold exactly, conditional on `Λ`.

## Next in my lane (no wait)

1. **E1.3c: construct `Λ : PantsMap s s`.**
   - Route: a library planar model of the kept page (the outside pants plus the two port sheets), then planar
     Schoenflies, applied face by face.
   - It confirms (or refutes) the gauge `rN = s`, as the orientation consistency of the three boundary
     parametrizations.
2. **E1.4**: the slab image and its membership in `radiusBoundary`.
3. **E2**: the window. It may add fields to `PantsMap` (the pattern at `θ = 1/4` and `2π - 1/4`); every E1.3b theorem
   survives that extension.

Not claimed: the existence of `Λ`, rN, the slab image, E2, the gluing, ψ, CP3. No Casson/DET/HC/Poincaré claim.
