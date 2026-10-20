# Compile and axiom receipt 78 — E2.7q: the full source chart `A : Page ≃ₜ torSurf`

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 65 (`torSurf`, floor chart), 70 (the band chart), 74 (the
  kept chart `gK`) and 75 (the shear `W`, `Λ_n`). It holds for every Hopf region `h`, so for both signs
  (receipt 77).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiFullChart.lean`, 648 lines, sha256
  `d3e5db2924a7cf65c1a4fe0f6806231cf3e95f90786aeba4a71cb3ee204c54f6`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2t-FullChart.txt`).
- Owned audit (`AuditFullChart.lean.txt`): `AUDIT-FULLCHART owned declarations=73 nonstandard=0`
  (`audit-psi-e2t.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2t.lean.txt`, `control-psi-e2t.txt`; exit 1). All three fail semantically:
  1. The full chart on the band column is claimed to be the stretched kept chart. The goal left is
     `bandLift s w = pageStr s thF (gK s h w)`.
  2. The torus region of the full chart is claimed to miss the corner disk at `0`. The goal left is
     `(π '' ball c₀ (1/40))ᶜ = (π '' ball 0 (1/40))ᶜ`.
  3. The floor relation is claimed without `levelNormal θF⁻¹`. The goal left is
     `floorChart (lnInv s q) = floorChart q`.

## Proved

**The full chart on the lift.** The lift region is `Kfull = Kpage ∪ Bstrip`, where `Bstrip = [1/4, 3/4] × [0, 1]`.
The map `gF` is `pageStr θF ∘ gK` on `Kpage` and `bandPiece` on `Bstrip`.
- It is continuous: the two parts agree on `X = 1/4` by `pageStr_leftEdge`.
- `gF_fib`: it is constant on the fibres of `π`, via canonical lifts. The seam `X = -1/4 ~ 3/4` uses
  `pageStr_rightEdge`; the seam `Y = 0 ~ 1` uses `gK_seam`.
- `gF_inj`: it identifies only points of one fibre.
  - Over the kept page, `pageStr θF` is injective.
  - A stretched kept point and a band point meet only on the edge `x = ρ`, at `X = 3/4`. This uses strict
    monotonicity of `levelStr θF` and of `xOfX`.
- `gF_surj`: it is onto the whole page.
  - Strip coordinates `≥ eR θF` or `≤ eL θF` are stretched kept coordinates, by the intermediate value theorem.
  - The band chart covers `[eL θF, eR θF]`.
  - Points off the strip are fixed by `pageStr` and kept.

**`AfullHomeo h : π '' Kfull ≃ₜ Page s`.** It is the descended chart: a continuous bijection from a compact space to
a Hausdorff space.

**The shear.**
- `image_Kfull_eq`: `π '' Kfull` is the torus minus the open corner disk at `c₀`.
- `torSurf_eq`: `torSurf` is the torus minus the open corner disk at `0`.
- `Wsh_image_ball`: `W` moves the first disk rigidly onto the second, since its profile is `1/4` on the corner
  column. Hence `Wsh_image_Kfull`: `W '' (π '' Kfull) = torSurf`.
- **`Achart kW h : Page s ≃ₜ torSurf`** is `A = W ∘ A'`.
- `Achart_lamN`: on `refPants`, `A ∘ pageStr θF ∘ Λ_n = floorChart ∘ levelNormal θF⁻¹`.

## Not claimed

None of the following is proved here:
- that `A⁻¹ ∘ Θ` is the actual floor correspondence of the window (the E1 floor and the coface band);
- the choice of `kW`;
- the source isotopies and the torus chain;
- the window, E2, CP2 and ψ.
