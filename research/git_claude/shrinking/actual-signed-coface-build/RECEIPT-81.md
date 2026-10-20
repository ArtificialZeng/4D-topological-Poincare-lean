# Compile and axiom receipt 81 — E2.8b–c: the band part of `Σ'`, `Σ'` on the floor surface, and `Σ'_tor`

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 51 (`levelStr`), 65 (the floor surface and its chart `Θ`),
  67 (`sigmaPage = LN_F⁻¹ ∘ LN_C ∘ Rq`, `tubeChart_sym`) and 80. Design: `E2-SIGMA-SOURCE-DESIGN.md`, band part.
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiSigmaBand.lean`, 331 lines, sha256
    `79bb744d5158e7a9196027c30505ecca76900f08dfb5354c2cd49e07f1a3a749`;
  - `research/git_claude/shrinking/ActualBoundaryPsiSigmaSurf.lean`, 298 lines, sha256
    `379f43164b7b4addcc3a5a66a6accd27da56f3c7671f0e6c8c975e2ed176de66`.
- Official Lean 4.35.0 via `compile-small2.sh`: both exit 0 with empty logs (`compile-psi-e2w-SigmaBand.txt`,
  `compile-psi-e2w-SigmaSurf.txt`).
- Owned audit (`AuditSigmaSurf.lean.txt`, both modules): `AUDIT-SIGMASURF owned declarations=107 nonstandard=0`
  (`audit-psi-e2w.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2w.lean.txt`, `control-psi-e2w.txt`; exit 1). All three fail semantically:
  1. The band transport is claimed to fix the ceiling left edge. The goal left is `eL θF = eL θC`.
  2. `σF` is claimed to swap the band ends. The goal left is `sI = sIII`.
  3. At hole I, `sigmaPage` is claimed to be the identity. The goal left is the rotation by `rotσ sI` against the
     identity.

## Proved

**The band transport** `aff = levelStr θF ∘ levelStr θC⁻¹`.
- `aff_levelStr`: `aff ∘ levelStr θC = levelStr θF` on `[-ρ, ρ]`.
- `aff_eL`, `aff_eR`: it sends the ceiling band edges to the floor band edges.
- `aff_strictMono`: it is strictly increasing.

**The floor band core parameter.** `σF σ = 2π - arccos (aff (ρ cos (σ + 3/8)) / ρ)`. Here `σ + 3/8` is the ceiling
coface angle of the window symmetry: `sI + 3/8 = π - vL θC` and `sIII + 3/8 = 2π + vR θC`.
- On `[sI, sIII]` it is continuous and strictly increasing, and it fixes both ends (`σF_sI`, `σF_sIII`). It is onto.
- `cos_σF`: `ρ cos (2π - σF σ) = aff (ρ cos (σ + 3/8))`.

**The band part of `Σ'`.** `sigmaBand (σ, ζ) = (σF σ, e^{i(3/4 + 2σ + 2σF σ)} ζ)` is a continuous bijection of
`Bpar`.

**The hole junctions, exact for both signs.**
- `sigmaPage_holeI`: `sigmaPage (1 + (1/64) bconj c ζ) = 1 + (1/64) bconj c (e^{i rotσ sI} ζ)`. Here `rotσ sI`
  is `π - 1/4` mod `2π`, which is the collar twist `Δtw = εS (π - 1/4)` read through `bconj`.
- `sigmaPage_holeIII`: the same at hole III, through the conjugated frame. There `-rotσ sIII` is `π - 1/4` mod
  `2π`.

**`Σ'` on the floor surface and on the torus.**
- `sigmaPage` is a homeomorphism of the plane preserving the floor page, with an explicit inverse.
- `sigmaSurf` is `sigmaPage` on the page part and `sigmaBand` on the band part. It is continuous and injective, with
  image the floor surface. So `sigmaSurfHomeo` is a homeomorphism of the floor surface.
- **`sigmaTor = Θ ∘ Σ' ∘ Θ⁻¹ : torSurf ≃ₜ torSurf`**, with exact values:
  - `sigmaTor_page`: `floorChart q ↦ floorChart (sigmaPage q)`;
  - `sigmaTor_band`: `bandChart c p ↦ bandChart c (sigmaBand p)`.

## Not claimed

None of the following is proved here:
- the ceiling correspondence;
- the isotopies, and the choice of `kW`;
- the window, E2, CP2 and ψ.
