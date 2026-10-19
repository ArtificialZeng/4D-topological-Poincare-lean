# DS-081 — original adjunction end restrictions

Owner: DeepSeek, branch `agent/deepseek-4`, exclusive scope
`research/git_deepseek/DS-081-original-adjunction-end-restrictions/`.

Status: the saved producer compiles with the unchanged official Lean 4.35.0
toolchain, exit 0 and zero warnings.  `Audit.lean` also compiles with exit 0;
its axiom prints are exactly `propext`, `Classical.choice`, `Quot.sound`.
Nothing is committed or pushed by the worker; the root host commits.

## Source and task

`OriginalAdjunctionEndRestrictions.lean` imports the already compiled DS-080
`OriginalAllCellAdjunction` and works inside the unchanged DS4 scope.  It adds
no geometry, no compactness model, no new cell or trace hypothesis.  The final
theorem is

```lean
theorem exists_originalAdjunction_end_restrictions
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints ...)
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a, IsCompact {x | g x ≤ a})
    (hbottom : ∀ x : P, g (bottom (U:Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U:Set P) x) = f₁ x) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ∃ E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
        ∃ Φ : A.cut.adjunction ≃ₜ {w | g w ≤ c+A.b/4},
          ∃ eB eT, ... actual values and endpoint formulas ...
```

For the one actual `A`, `E`, `Φ` selected by DS-080 it retains:

- the exact bottom and top trace iff statements for the literal original
  `bottom (U : Set P)` and `top (U : Set P)` ranges;
- the actual lower-copy and whole-cell-copy values through `E` and
  `allStrataPastingHomeomorph A`;
- `eB : {z // originalBottomTrace A z} ≃ₜ {x : P // f₀ x ≤ c+A.b/4}` and
  `eT : {z // originalTopTrace A z} ≃ₜ {x : U // f₁ x ≤ c+A.b/4}`;
- both forward endpoint formulas
  `bottom U (eB z).val = (Φ z.val).val`,
  `top U (eT z).val = (Φ z.val).val`, and both inverse formulas
  `(Φ (eB.symm x).val).val = bottom U x.val`,
  `(Φ (eT.symm x).val).val = top U x.val`.

## Repairs from the first compiler diagnostics

1. `subtypeAndCommHomeomorph` now uses `exact and_comm` after `ext w`; the
   former `propext and_comm` produced an equality where an iff was expected.
2. `originalBottomTraceHomeomorph`, `originalTopTraceHomeomorph`,
   `originalBottomSublevelHomeomorph` and `originalTopSublevelHomeomorph` are
   data-valued homeomorphism constructors and are now declared
   `noncomputable def`, not `theorem`.  This removed the kernel unknown-constant
   cascade.
3. The trace predicates at the final composition are unfolded with
   `dsimp only [originalBottomTrace]` / `dsimp only [originalTopTrace]` and
   closed by the exact DS-080 trace statements, avoiding the prior `simpa`
   heartbeat timeout.
4. Unused section instances are omitted only on the declarations where the
   compiler reported them (`isEmbedding_originalBottom`,
   `isEmbedding_originalTop`, the two end-value lemmas, the two trace-value
   lemmas and the two sublevel-value lemmas).  All mathematical hypotheses of
   the final theorem are preserved.

No `sorry`, `admit`, new axiom or injected hypothesis is used.

## Builds

- Main source: `build/OriginalAdjunctionEndRestrictions-007.json` /
  `build/OriginalAdjunctionEndRestrictions-007.txt`, exit 0, zero-byte log.
  Source SHA-256:
  `56151793939b9d1d88243a69d3406f3eef4ceb740c0a7287b07304a5c7d9e374`.
- Audit: `build/Audit-001.json` / `build/Audit-001.txt`, exit 0.  Audit source
  SHA-256:
  `d65e6f36b1e41b284055f9927bbfb6bed87fe0b99b6751f486bcde4c22bea197`.

Earlier numbered logs are preserved as the actual diagnostic history.  Objects
and `.gitignore` are not part of the handoff.

## Not claimed

This completes the scoped DS-081 endpoint restrictions from the actual DS-080
adjunction.  It does not claim the original Freedman theorem or any new
geometric input.
