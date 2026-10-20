# Compile and axiom receipt 85 — E2.9e: page isotopies carried to the torus by the full chart, rel the corner disk

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation. Builds on receipts 78 (`Achart`), 80 (`strIso`)
  and 83 (`IsoRel`, `extS`, `twIso`), and receipt 74 (the outer marking `gK_corner`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiIsoLift.lean`, 184 lines, sha256
  `d607c106c4f3b0d315f802b4320b89298e1f7b714fe5fd119f1f21083ce86c23`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3a-IsoLift.txt`).
- Owned audit (`AuditIsoLift.lean.txt`): `AUDIT-ISOLIFT owned declarations=14 nonstandard=0` (`audit-psi-e3a.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e3a.lean.txt`, `control-psi-e3a.txt`; exit 1). All three fail semantically:
  1. A corner circle point is claimed to go to a chart point under `A⁻¹`. Type mismatch against the proved `∉`.
  2. The stretch at time one is claimed to be the identity of the torus. The goal left is
     `A (pageStr θC (pageStr θF⁻¹ (A⁻¹ x))) = x`.
  3. The profile isotopy is claimed to be constant. The goal left compares `A (τ (A⁻¹ x))` with
     `A (twistBy aTw (A⁻¹ x))`.

## Proved

- **`IsoRel.ofSurf`**: an isotopy `B` of the model surface `torSurf` that fixes the corner circle at every time gives
  an isotopy of the torus rel the closed corner disk, from `extS (B 0)` to `extS (B 1)`. The proof pastes `B` on
  `I × torSurf` with the identity on `I × closedCorner`, for the map and for its inverse.
- `extS_refl_of`, `extS_trans`, `extS_symm`: the extension over the corner disk respects identity, composition and
  inverse.
- `Achart_symm_val`: `A⁻¹ = AfullHomeo ∘ W⁻¹`.
- **`Achart_symm_corner`**: `A⁻¹` sends every corner circle point to an outer page point, an outside point that is
  not a chart point. On the corner circle `W⁻¹` is the rigid shift to `c₀`, and `gK (c₀ + (5q)⁻¹)` with `|q| = 8`
  is the outer marking.
- `circFix_conj`: a page homeomorphism that fixes the outer page points, conjugated by `A`, fixes the corner circle.
- **`isoRel_str`**: the stretch isotopy gives `IsoRel id (ext (A (pageStr θC ∘ pageStr θF⁻¹) A⁻¹))`.
- **`isoRel_tw`**: the profile isotopy gives `IsoRel (ext (A τ A⁻¹)) (ext (A τ_a A⁻¹))`.

## Not claimed

None of the following is proved here:
- `A τ_a A⁻¹` in torus coordinates;
- the torus chain and `kW`;
- `mono ≃ id`, E2, the window and ψ.
