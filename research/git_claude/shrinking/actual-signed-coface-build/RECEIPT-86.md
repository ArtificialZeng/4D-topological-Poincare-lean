# Compile and axiom receipt 86 — E2.9f: the concentrated twist in torus coordinates, `ext (A τ_a A⁻¹) = W ∘ twTor eHom ∘ W⁻¹`

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation. Builds on receipts 78 (`AfullHomeo`, `Wsh`),
  83 (`twistBy`, `aTw`), 84 (`chart_band'`, `eHom`) and 85 (`twSurf`, `Achart_symm_val`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTwistTorus.lean`, 260 lines, sha256
  `b4d5d5c15d67e9d2ffb3139153ecbe736222f0280295014c43b106214a003b6c`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3b-TwistTorus.txt`).
- Owned audit (`AuditTwistTorus.lean.txt`): `AUDIT-TWISTTORUS owned declarations=30 nonstandard=0`
  (`audit-psi-e3b.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e3b.lean.txt`, `control-psi-e3b.txt`; exit 1). All three fail semantically:
  1. The circle-chart twist is claimed to be the identity on the twist rows. The goal left is
     `(e⁻¹ (exp (aTw (sigA (2Y))) · e u), Y) = (u, Y)`.
  2. The concentrated page twist is claimed to fix every full-chart point. The goal left is
     `AfullHomeo ⟨twTor x, _⟩ = AfullHomeo x`.
  3. The twist on the floor torus is claimed to be the identity. The goal left is `W (twTor (W⁻¹ x)) = x`.

## Proved

- `ahatR`, `ahat`: the twist angle `exp (i aTw (σ(Y)))` as a function of the torus height, descended to `ℝ/ℤ`. It is
  `1` off the twist rows `[Ylo, Yhi]` (`ahatR_off`), and `exp (i aTw (sigA (2Y)))` on them (`ahatR_band`).
- **`twTor e`**: for a circle chart `e : ℝ/ℤ ≃ₜ Circle`, the torus homeomorphism `(u, v) ↦ (e⁻¹ (â v · e u), v)`. It
  is the identity on the rows off the twist band (`twTor_off`).
- `mem_Kfull_row`, `mem_Kfull_of_row`, `twTor_mem`: the full-chart region contains every row of height in
  `[0, 1/2]`, and `twTor e` preserves the region.
- **`twistBy_chart`**: `twistBy aTw (AfullHomeo x) = AfullHomeo (twTor eHom x)` for every full-chart point `x`.
  - On the twist rows this is the product form `chart_band'`.
  - Off them both sides are the identity. A Hopf point at a twist height lies only over a twist row, because
    `AfullHomeo` is injective and `eHom` surjective.
- **`twSurf_one_eq`**: `ext (A τ_a A⁻¹) = twW := W ∘ twTor eHom ∘ W⁻¹` on the whole torus. On the corner disk
  `W⁻¹` lands at the rows near `3/4`, where `twTor` is the identity.

## Not claimed

None of the following is proved here:
- the isotopy `twTor eHom ≃` a standard horizontal twist;
- the torus chain for `Σ'_tor ∘ ρ` and the value of `kW`;
- `mono ≃ id`, E2, the window and ψ.

The hand computation of the net vertical turns of `Σ'_tor` is `−2 εS`, from `sIII − sI = π/2 + 1/8`,
`rotσ (sIII) − rotσ (sI) = 2π + 1/2` and `Δtw = εS (π − 1/4)`. It predicts `kW = −εS`. This is not yet a Lean
statement.
