# Compile and axiom receipt 67 — E2.6b–d: the page part of `Σ'`, the window symmetry, the band seams

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 60 (window columns) and 63–66 (torus model and maps).
- Design: `E2-SIGMA-SOURCE-DESIGN.md`. These modules prove its target-page part and the source band seams in Lean.
- Sources (`research/git_claude/shrinking/`):
  - `ActualBoundaryPsiSigmaPage.lean`, 258 lines, sha256
    `0de63d591d91fcc15cb23b6d8d73817e66310b07c42c67d484a4c402568eb791`;
  - `ActualBoundaryPsiTubeSym.lean`, 106 lines, sha256
    `38a786aedb060952f1449662d26f1e9e78396048e4bc245f00c80ee7b6e1df4d`;
  - `ActualBoundaryPsiWindowBand.lean`, 184 lines, sha256
    `ea9ce6e658e63dfd976de71af8a6366747d18da3b8addff3ff1d30b75ff8bdbf`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log for all three
  (`compile-psi-e2i-SigmaPage.txt`, `compile-psi-e2i-TubeSym.txt`, `compile-psi-e2i-WindowBand.txt`).
- Owned audit (`AuditSigmaBand.lean.txt`): `AUDIT-SIGMABAND owned declarations=66 nonstandard=0`
  (`audit-psi-e2i.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2i.lean.txt`, `control-psi-e2i.txt`; exit 1). All three fail semantically:
  1. The floor-to-ceiling hole-twist increment is claimed with the opposite chirality, `ω(θC) = ω(θF) − Δtw`. A
     residue `2 Δtw ≠ 0` is left.
  2. The window symmetry is claimed to keep the tube-chart level. The goal left is `−θ = θ`: it reverses the level.
  3. The floor over the band is claimed to be the lower half of the small tube (`e^{-iu}`). The goal left is
     `ρ cos u − ρ sin u · i = ρ cos u + ρ sin u · i`.

## Proved

- **The page part of `Σ'`** (`SigmaPage`). At the two window levels:
  - The level data: `connArg θF = 0`, `connArg θC = π/2`, `holeMod = 1` at both levels (so both hole shears are
    trivial), `AI θF = 0`, `AI θC = π/2`.
  - `omegaI_thC`, `omegaIII_thC`: both hole-twist angles increase by the same `Δtw = εS (π − 1/4)`.
  - `holeTwist_add`, `holeTwist_comm`; `innerRot_thC_Rq`: `innerRot θC ∘ Rq` is the ring spiral
    `q ↦ e^{iψ(‖q‖)} q`, `ψ(r) = εS (π/2)(1 − rotCut r)`, where `Rq q = baseConj(i) q` is the window symmetry on bases.
  - **`levelNormal_sigmaPage`**: `levelNormal θF (sigmaPage q) = levelNormal θC (Rq q)` for EVERY `q`, so
    `sigmaPage = LN_F⁻¹ ∘ LN_C ∘ Rq` (`sigmaPage_eq_inv`).
  - In the torus chart: `floorChart_sigmaPage_ring` (the corner spiral), `floorChart_sigmaPage_collarI`/`III` (the
    vertical shears `∓ Δtw · twCut / 2π`), `sigmaPage_mid` (the identity on the middle).
- **The window symmetry on the band** (`TubeSym`): **`tubeChart_sym`**: for `sI ≤ σ ≤ sIII`,
  `tubeChart (cA + cB − σ, ζ) = (−(tubeChart (σ, ζ)).1, i · (tubeChart (σ, ζ)).2)`. So `R(θ, w) = (−θ, i w)` maps the
  floor band of tube A onto the ceiling band of tube B, keeps `ζ` and reverses the core parameter. Checked on arc I,
  the hooks and arc III.
- **The source band seams** (`WindowBand`):
  - **`windowCol_zero_band`**: for `vR θF ≤ u ≤ π − vL θF`, the window column bottom over
    `pageChart (z, ρ cos u)` is the small tube point `(z, ρ e^{iu})`.
  - **`windowCol_one_band`**: if `τ p = pageChart (z, ρ cos u)` with `π − vL θC ≤ u ≤ 2π + vR θC`, the column top over
    `p` is `(z, ρ e^{iu})`.
  - **`tubeAt_seam`**, **`tubeAt_eq_coface`**: in the small filled space the small tube point `(loopOf z, ρ e^{iu})` IS
    `smallSourceCoface (u, z)` (`‖z‖ = 2`). This uses `adjunction_coherence`.
  - **`windowCol_zero_coface`**, **`windowCol_one_coface`**: the window columns over the floor and ceiling band
    realize the source coface exactly, at the SAME parameter `(u, z)`.

## Not claimed

- The band part of `Σ'` as a torus map.
- The source page chart `A` and the normalized `Λ_n`.
- The isotopy `B A⁻¹ ≃ id`, the target cells, the window map, E2, CP2, ψ.
- `rN = s` remains forced by hand only (E2-MONODROMY.md), not proved in Lean.
