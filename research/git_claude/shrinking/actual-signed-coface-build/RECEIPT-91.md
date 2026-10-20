# Compile and axiom receipt 91 — E2.10e–f: the torus chain for the actual `Σ'_tor ∘ ρ`, both signs, `kW = −εS`

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation. Builds on receipts 82 (`rhoHomeo`,
  `sigmaTor`), 84 (`Elift`, `eHom`), 86 (`twW`), 87 (`sigmaTor_col`) and 89–90 (`chain`).
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiChainSym.lean`, 157 lines, sha256
    `010341d63f7620bb41ada936dc8300109ec704b6311bc4009fd8b8b77eb4571a`;
  - `research/git_claude/shrinking/ActualBoundaryPsiChainInst.lean`, 448 lines, sha256
    `729ced4c712287ef3851f537d8a7180af9d3a688f97a163a61ead3847bd4f179`.
- Official Lean 4.35.0 via `compile-small2.sh`: both exit 0 with empty logs (`compile-psi-e3g-ChainSym.txt`,
  `compile-psi-e3g-ChainInst.txt`).
- Owned audit (`AuditChainInst.lean.txt`, both modules): `AUDIT-CHAININST owned declarations=132 nonstandard=0`
  (`audit-psi-e3g.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e3g.lean.txt`, `control-psi-e3g.txt`; exit 1). All three fail semantically:
  1. The shear turns are claimed to be the same for both signs. The goal left is `False` (`−1 = 1`).
  2. A corner spiral is claimed to commute with conjugation without reversing. The goal left compares
     `conj (spiral (−β) z)` with `conj (spiral β z)`.
  3. `Σ'_tor ∘ ρ` is claimed to be the column map alone for `s = false`. The goal left compares
     `colHom (spH x)` with `colHom x`.

## Proved

**Symmetries (`ActualBoundaryPsiChainSym`).**
- **`spiral_qrot`**: corner spirals whose angle vanishes from a radius `≤ 1/2` commute with the quarter turns.
- **`spiral_conj`**: `spiral β ∘ conj = conj ∘ spiral (−β)`.
- `conjTor`: the reflection `(u, v) ↦ (u, −v)`, with `cj f = conjTor ∘ f ∘ conjTor`.
- **`IsoRel.conj`** and `IsoRel.of_conj`: isotopies rel the corner disk are carried by the reflection.

**The actual data (`ActualBoundaryPsiChainInst`).**
- `phiS_strictMono`: the band reparametrization is strictly increasing.
- `colData` and `colDataT`: `(phiS, ±gS)` with net turn `2`.
- `spData` and `spDataT`: `±betaK`.
- `hLift`: the lift of `ahat`. `ahat_eq_toCircle`: `ahat y = toCircle (hLift y)`.
- `twData` and `twDataT`: the shear `Gsh` with `kW = 1`, resp. `−Gsh` with `kW = −1`.
- `PE`: the lift of `eHom`. `eHom_eq`: `eHom = toCircle ∘ circMap PE`, strictly increasing by `Elift`.
- **`sigRho_false`**: `Σ'_tor ∘ ρ = colHom colData ∘ spH spData` on the model surface. This uses
  `sigmaTor_col` and `spiral_qrot`.
- **`sigRho_true`**: `Σ'_tor ∘ ρ = conjTor ∘ (colHom colDataT ∘ spH spDataT) ∘ conjTor`. This uses
  `spiral_conj`.
- `sigRho_fix`: `Σ'_tor ∘ ρ` fixes the corner circle.
- **`isoRel_sigma`**: `IsoRel (ext (Σ'_tor ∘ ρ)) (twW s (kW0 s))` for both signs, with `kW0 s = −εS`
  (`1` for `s = false`, `−1` for `s = true`). By receipt 86, `twW s kW = ext (A τ_a A⁻¹)`.

## Not claimed

None of the following is proved here:
- the assembly `ext mono ≃ id` (next);
- the window map with Codex's `Φ`;
- CP2 and CP3, E2 as a whole, ψ.
