# Compile and axiom receipt 75 — E2.7m: the normalized pants map `Λ_n`

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 65 (floor chart), 67 (floor-level facts), 70 (forced band) and
  74 (kept chart). Design: `E2-SOURCE-CHART-DESIGN.md` step 6.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiLambdaN.lean`, 468 lines, sha256
  `8ffddcdb03aa1257bacca10864e710a41219a185968232d7245517a635a6a1d1`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2q-LambdaN.txt`).
- Owned audit (`AuditLambdaN.lean.txt`): `AUDIT-LAMBDAN owned declarations=73 nonstandard=0` (`audit-psi-e2q.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2q.lean.txt`, `control-psi-e2q.txt`; exit 1). All three fail semantically:
  1. `Λ_n` is claimed to send hole `+1` to the right kept strip edge. The goal left is
     `pageChart (loopOf z, leftEdge) = pageChart (loopOf z, rightEdge)`.
  2. The shear profile is claimed to vanish at the corner column. The goal left is `1/4 = 0`.
  3. The floor chart at hole `+1` is claimed without the forced band shift. The goal left is
     `(1/4, loopOf z + gR) = (1/4, loopOf z)`.

## Proved

- **The floor normalization inverts explicitly.** At `θF` it is the two hole twists (`innerRot = holeShear = id`,
  receipt 67). `lnInv` undoes them (`levelNormal_lnInv`, `lnInv_levelNormal`). It is continuous and injective, and it
  preserves the reference pants (`lnInv_mem`). The receipt 65 floor page is exactly `refPants`.
- **The floor values at the two hole circles.** The chain is E1 `levelNormal_arcI/III` and `target_base_arcI/III`,
  then receipt 65 `floorChart_holeI/III`, then receipt 70 `bandChart_bandPar`. It uses `WI θF = lq`, `AI θF = 0`,
  `AIII θF = π`, and the frame angles reducing to `-2u` modulo `2π`.
  - `floorChart (lnInv (refHoleI z)) = (1/4, loopOf z + gR)`;
  - `floorChart (lnInv (refHoleIII z)) = (3/4, loopOf z + gB3)`.
- **The vertical shear `W = Wsh kW`** of the torus model, for any net turn `kW : ℤ`. Its profile
  `G (x + 1) = G x + kW` is:
  - `1/4` on the corner column `|X| ≤ 1/40`, so the corner disk moves rigidly to `c₀`;
  - `gR` at `X = 1/4` and `gB3 - kW` at `X = -1/4`;
  - the forced band value `ν_C (2π - bandXinv X)/π` on `[1/4, 3/4]`.

  It is built with `AddCircle.liftIco`; `Wsh_symm_π` gives its inverse on lifts.
- **`lamNMap kW h : PantsMap s s`** for every Hopf region `h`. Here
  `Λ_n = Gtor h ∘ W⁻¹ ∘ floorChart ∘ levelNormal θF⁻¹` on `refPants`, and every field of the receipt 53 structure is
  proved:
  - continuity and injectivity;
  - keptness;
  - the outer marking `outerPage` (the corner circle, sheared back to `c₀`);
  - both hole markings `pageChart (loopOf z, leftEdge / rightEdge)`. The shear removes exactly the forced band
    heights `gR`, `gB3`, so the torus height is the loop angle.
- With `hRegFalse` this gives a normalized pants map for `s = false`, with the same markings, for every `kW`.

## Not claimed

The negative-sign Hopf region (hence `Λ_n` for `s = true`), the choice of `kW` (fixed later by the isotopy chain), the
band part of the chart and the homeomorphism `A`, the isotopy, the window, E2, CP2, ψ.
