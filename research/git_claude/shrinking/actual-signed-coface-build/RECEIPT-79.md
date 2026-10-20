# Compile and axiom receipt 79 — E2.7r: the floor of the source window is `A⁻¹ ∘ Θ`

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 60 (window columns), 65 (floor chart `Θ`), 67
  (`windowCol_zero_coface`), 70 (forced band), 75 (`Λ_n`, the shear) and 78 (`A`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiFloorCorr.lean`, 144 lines, sha256
  `9b2025ef64ecf58bedd42afc3aa9d2e1da9b94c7d602548782767ff22a682d8f`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2u-FloorCorr.txt`).
- Owned audit (`AuditFloorCorr.lean.txt`): `AUDIT-FLOORCORR owned declarations=8 nonstandard=0`
  (`audit-psi-e2u.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2u.lean.txt`, `control-psi-e2u.txt`; exit 1). All three fail semantically:
  1. The shear profile on the band is claimed to vanish. The goal left is `ν_C (2π - bandXinv x)/π = 0`.
  2. `A⁻¹` of the forced band value is claimed to be the left kept strip edge. The goal left is
     `pageChart (loopOf z, bandStrip u) = pageChart (loopOf z, leftEdge)`.
  3. `A⁻¹` of a floor-page point is claimed without the stretch. The goal left is
     `pageStr θF (Λ_n (levelNormal θF q)) = Λ_n (levelNormal θF q)`.

## Proved

- **`Gsh_band`**: on the whole band `[1/4, 3/4]`, the shear profile is the forced height `ν_C (2π - bandXinv X)/π`.
  This includes `X = 3/4`, by periodicity: `Gsh (3/4) = Gsh (-1/4) + kW = gB3`.
- **`Achart_band_value`**: `A (pageChart (loopOf z, ρ cos u)) = bandChart (xor s true) (bandPar s z u)`, for `u` in the
  floor band range. Here `W⁻¹` removes exactly the forced height `ν_C u/π` of receipt 70 `bandChart_bandPar`.
- **`floor_band`**: the window column bottom over `A⁻¹ (bandChart (bandPar (u, z)))` is the source coface
  `smallSourceCoface (u, z)` (receipt 67).
- **`floor_page`**: for `q ∈ floorPage`, the window column bottom over `A⁻¹ (floorChart q)` is the E1 big slab point
  `slabPoint Λ_n θF q`. This uses receipt 78 `Achart_lamN`, `lnInv_levelNormal` and receipt 60
  `windowCol_zero_kept`.

So the actual floor correspondence of the window is `A⁻¹ ∘ Θ`, on the pants part and on the band, for both signs and
every net turn `kW`.

## Not claimed

None of the following is proved here:
- the ceiling correspondence;
- the isotopy from `A` to the ceiling chart, and the choice of `kW`;
- the window map, E2, CP2 and ψ.
