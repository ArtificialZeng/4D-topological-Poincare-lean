# Compile and axiom receipt 92 — E2.10g: the E2 mapping-class equation, `ext mono ≃ id` rel the corner disk

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 82 (`G1`, `mono`), 85 (`isoRel_str`, `isoRel_tw`),
  86 (`twSurf_one_eq`) and 91 (`isoRel_sigma`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiMonoIso.lean`, 79 lines, sha256
  `f22b455e1926c61fb6a44912aac68dcdc7c219034d20b1138ed054f2f3debb54`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3h-MonoIso.txt`).
- Owned audit (`AuditMonoIso.lean.txt`): `AUDIT-MONOISO owned declarations=7 nonstandard=0` (`audit-psi-e3h.txt`).
  Also `#print axioms isoRel_mono`: `[propext, Classical.choice, Quot.sound]`. This is the full transitive
  dependency of the E2 equation, through every earlier receipt.
- Controls (`ControlPsi-e3h.lean.txt`, `control-psi-e3h.txt`; exit 1). All three fail semantically:
  1. The monodromy is claimed to BE the identity. The goal left is `(Σ'ρ ; AP₁A⁻¹ ; Aτ⁻¹A⁻¹) x = x`.
  2. The isotopy is claimed for the wrong shear turns `kW = 0`. The type mismatch is `kW0 false` (`= 1`) against
     `0`.
  3. The decomposition is claimed without the stretch factor. The goal left compares the two composites.

## Proved

- `CircFix.trans` and `extS_congr`.
- **`mono_eq`**: `mono = (A τ⁻¹ A⁻¹) ∘ (A P₁ A⁻¹) ∘ (Σ'_tor ∘ ρ)` as homeomorphisms of the model surface, with
  `P₁ = pageStr θC ∘ pageStr θF⁻¹`. This is exact, by `strIso_one` and `twIso_zero`.
- `mono_fix`: the window monodromy fixes the corner circle.
- **`isoRel_mono`**: for both signs `s`, `IsoRel id (ext (mono s (kW0 s) (hRegion s)))`. The monodromy is isotopic
  to the identity rel the closed corner disk, with `kW0 s = −εS`. The steps are:
  - `ext (Σ'_tor ∘ ρ) ≃ ext (A τ_a A⁻¹)` (receipts 86, 91);
  - `ext (A P₁ A⁻¹) ≃ id` (receipt 85);
  - `ext (A τ A⁻¹)⁻¹ ≃ ext (A τ_a A⁻¹)⁻¹` (receipt 85);
  - so `ext mono ≃ ext (A τ_a A⁻¹) ∘ id ∘ ext (A τ_a A⁻¹)⁻¹ = id`.

This is the E2 mapping-class equation of `E2-TORUS-ROUTE.md` for the actual source monodromy, the actual target
window symmetry `ρ` and `Σ'`, and the normalized pants map `Λ_n` of receipt 77 with `kW = −εS`.

## Not claimed

None of the following is proved here:
- the window map `windowCol (p, t) ↦ Φ (K_t p, t)`, which needs Codex's target window product `Φ`
  (`TargetWindowProduct`, open in Codex's lane);
- CP2 and CP3;
- `exists_actual_boundary_psi`, Casson standardness, DET, HC or Poincaré.
