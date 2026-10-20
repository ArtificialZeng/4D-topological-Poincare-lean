# Compile and axiom receipt 82 — E2.8d: the ceiling chart `G₁` and the window monodromy `A ∘ G₁`

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 60 (window columns), 66 (`qrotTor`), 67
  (`windowCol_one_coface`, `levelNormal_sigmaPage`), 78 (`A`), 79, 80 (page homeomorphisms) and 81 (`Σ'_tor`).
  The target ceiling is Codex's `Φ (m, 1) = windowR (Θ⁻¹ (ρ m))` with `ρ = qrotTor (xor s true)` (contract
  `TargetWindowProduct`, read-only).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiCeilCorr.lean`, 221 lines, sha256
  `b457639462df60a275167d20c5c83e448eccc7833069c2513c2768d6e5055ff3`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2x-CeilCorr.txt`).
- Owned audit (`AuditCeilCorr.lean.txt`): `AUDIT-CEILCORR owned declarations=19 nonstandard=0`
  (`audit-psi-e2x.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2x.lean.txt`, `control-psi-e2x.txt`; exit 1). All three fail semantically:
  1. The pants ceiling is claimed at the floor level. The goal left is `slabPoint … thC (Rq q) = slabPoint … thF (Rq q)`.
  2. The pants ceiling is claimed without the window symmetry. The goal left is
     `slabPoint … thC (Rq q) = slabPoint … thC q`.
  3. The gauge-normal inverse is claimed to be the identity for `s = true`. `rfl` fails.

## Proved

- **`G1 : torSurf ≃ₜ Page`**, the ceiling chart `τ⁻¹ ∘ pageStr θC ∘ pageStr θF⁻¹ ∘ A⁻¹ ∘ Σ'_tor ∘ ρ`.
  `pageTau_G1` gives its return point.
- **`ceil_page`**: let `ρ m = floorChart q` with `q ∈ floorPage`. The window column top over `G1 m` is the E1 big
  slab point `slabPoint Λ_n θC (Rq q)` at the ceiling level, where `Rq q = bconj (xor s true) i · q` (`Rq_eq`) is the
  base of `windowR (thF', q)`. The chain is:
  - `sigmaTor_page`;
  - `Achart_symm_page` (receipt 79);
  - `levelNormal_sigmaPage`, `LN_F (sigmaPage q) = LN_C (Rq q)`;
  - `windowCol_one_kept`.
- **`ceil_band`**: let `ρ m = bandChart c (σ, ζ)`. The window column top over `G1 m` is the source coface
  `smallSourceCoface (σ + 3/8, zC)`, where `gaugeNormal s zC = e^{2i(σ + 3/8)} ζ`.
  - `Σ'_tor` gives `(σF σ, e^{i rotσ σ} ζ)`. As a floor coface parameter this is `bandPar zF (2π - σF σ)`.
  - `A⁻¹` gives the band page point `pageChart (loopOf zF, ρ cos (2π - σF σ))`.
  - `pageStr θF⁻¹` takes it to the strip middle. There `pageStr θC` is `aff⁻¹` (`cos_σF`), so the point lands on
    `ρ cos (σ + 3/8)`.
  - `windowCol_one_coface` applies, and `zF = zC` because `2(2π - σF σ) + rotσ σ = 2(σ + 3/8) + 4π`.
- **`mono = G1.trans A : torSurf ≃ₜ torSurf`**, the window monodromy `A ∘ G1`. The window map
  `windowCol (p, t) ↦ Φ (A_t p, t)` needs an isotopy from `mono` to the identity rel the corner circle.

## Not claimed

None of the following is proved here:
- the E2 mapping-class equation (`mono ≃ id` rel the corner circle), and `kW`;
- the identification of `windowR (Θ⁻¹ (ρ m))` with the actual target coface or slab point (the target-side seam
  bookkeeping, CP2);
- the window map, E2 and ψ.
