# Compile and axiom receipt 87 — E2.10a: `Σ'_tor` in column form, `Σ'_tor = VS ∘ kapT`, net vertical turns `kS = −2 εS`

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation. Builds on receipts 65–66 (floor chart `Θ`,
  ring, collar and band charts) and 81 (`sigmaPage`, `sigmaBand`, `sigmaTor`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSigmaCol.lean`, 548 lines, sha256
  `0047314908a5f4ada57c6f2f3ca7e8a074c6b325feb00764dd4d2ab3fb886601`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3c-SigmaCol.txt`).
- Owned audit (`AuditSigmaCol.lean.txt`): `AUDIT-SIGMACOL owned declarations=97 nonstandard=0`
  (`audit-psi-e3c.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e3c.lean.txt`, `control-psi-e3c.txt`; exit 1). All three fail semantically:
  1. The vertical shift is claimed to have no net turn. The goal left is `gS X + kS = gS X`.
  2. `Σ'_tor` is claimed to be the column map alone. The goal left is `VS (kapT y) = VS y`.
  3. The corner spiral is claimed trivial on the ring. The goal left is `π (e^{-i ringAngle (1/(5|w|))} w) = π w`.

## Proved

- `colMap φ g`: the plane column map `(X, Y) ↦ (φ X, Y + g X)`. `compat_colMap` shows it descends to the torus when
  `φ (X+1) = φ X + 1` and `g (X+1) = g X + k`.
- **`phiS`**: the identity on `[-1/4, 1/4]`, and `bandX ∘ σF ∘ bandXinv` on the band `[1/4, 3/4]`.
  `phiS (X+1) = phiS X + 1`.
- **`gS`**: the vertical shift of `Σ'`.
  - It is `0` on `[-3/16, 3/16]`.
  - It is `-Δtw twCut / 2π` on collar I and `+Δtw twCut / 2π` on collar III.
  - It is `-εS rotσ / 2π + 2 εS` on the band.
  - **`gS (X+1) = gS X + kS` with `kS = -2 εS`** (`kS_eq`). The period matching `g0_period` closes only with this
    value: `rotσ sI = 5π - 1/4`, `rotσ sIII = 7π + 1/4`, `Δtw = εS (π - 1/4)`.
- `betaK`, `kapT`: the corner spiral with angle `-ringAngle (1/(5r))` (`-εS π/2` at `r ≤ 1/40`, `0` for
  `r ≥ 1/10`); `VS`: the descended column map.
- **`sigmaTor_col`**: `Σ'_tor y = VS (kapT y)` for every point `y` of the model surface.
  - Ring: the corner spiral. Collars: vertical shears. Band: `(bandX σ, Y) ↦ (bandX (σF σ), Y - εS rotσ σ / 2π)`.
    These use the chart formulas `floorChart_sigmaPage_ring/collarI/collarIII`, `bconj_exp` and `angCls_rot`.
  - Middle: `Σ' = id`. By injectivity of the floor chart, a middle point is neither a ring point (`|w| < 1/10`) nor a
    collar point (`|X| > 3/16`), so both `VS` and `kapT` fix it.

## Not claimed

None of the following is proved here:
- the isotopies `VS ≃ T_b^{-kS}` and `kapT ∘ ρ ≃ T_a T_b T_a`, or the torus chain;
- `kW`;
- `mono ≃ id`, E2, the window and ψ.
