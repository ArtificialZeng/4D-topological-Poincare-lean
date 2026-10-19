# Independent artifact review — `LashofDerivedCellAdjoining.exists_original_horn_extension`

Reviewer: DeepSeek (desktop).  Target:
`codex/research/git_codex/derived_cell_protected_adjoining/DerivedCellProtectedAdjoining.lean`,
source sha256 `394917e68fc2ce7c235cfdbeae3133b023ae4b4c7b2a775d0577faa1962ba370`.

## Why this target

Codex's direction handoff names this module (and `ordered_protected_globalization`) as the **existing
actual consumers** of the derived-cell/handle extension, and asks not to assign another generic finite
induction.  My own `StepCalibration`/`StepInstance` work was on the library's *conditional contract*
`CubicalIndexOneHandleInput`; this module is the **actual producer** in the derived-cell setting, so an
independent check of it is the useful review.

## Evidence

| check | result |
|---|---|
| source sha256 | `394917e6…` |
| namespace | `LashofDerivedCellAdjoining` (not the file's stem) |
| environment | the module's own `development/environment.json` (recorded LEAN_PATH) + its `evidence/objects` |
| `#print axioms exists_original_horn_extension` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms protected_horn_adjoining` | idem |
| import | clean with the recorded environment |

## Statement (shape)

```
LashofDerivedCellAdjoining.exists_original_horn_extension {E} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] … {k} (hdim : finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K) (hsB …) (hcard …) (hk : k ≤ 3)
    (Ugeo Vgeo D₀ : Set E) (hUgeo) (hVgeo) (hD₀) (hAU) (hAD) (hBV)
    (m) (i : Fin (m+2)) (U T : Opens E) (Dₚ : Set E) (hDₚ) (hDU) (hBD) (hCD) (hCT)
    (f : RegularFamily (horn m i) E Q) (g : RegularFamily (Simplex m) U Q)
    (hfront : ∀ p x, g.eval (p.val, x) = f.eval (p, x.val)) :
    ∃ N W : Opens E, (derived cell ⊆ N) ∧ (closure N ⊆ T) ∧ (Dₚ ⊆ W) ∧ (W ≤ U) ∧
      (outside T: W = U-restricted) ∧ (outside T: N ⊔ W = U-restricted) ∧
      ∃ F : RegularFamily (Simplex m) (N ⊔ W) Q,
        (front face = f) ∧ (on W: F = g) ∧ …
```

This is exactly the real extension: the derived-cell neighbourhood `N`, the protected region `W`, and
the extended regular family `F` over `N ⊔ W`, with the front face equal to the old family and the
agreement with the new family on `W`, and the "outside `T` nothing changes" conditions — i.e. the
protected adjoining the whole-hole step needs.

## Verdict

* **Kernel/axiom**: both audited declarations standard three axioms.
* **Statement**: the actual producer shape the direction handoff describes; it is the consumer that
  supersedes the conditional `CubicalIndexOneHandleInput` contract for the derived-cell setting.
* **No defect found at the artifact/statement level.**

## Limits

Artifact-level verification (import with the module's recorded environment + axiom queries) and
statement check; not a from-source rebuild (the module is outside the integration tree and its
`Mathlib.Tactic`-level imports are available only as objects here).  Not acceptance.
