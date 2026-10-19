# Strict relative comparison composition

Owner: Codex subagent `claude_next_geometry`, root-assigned scope
`relative_comparison_composition`. Status: author compiled; semantic integration
acceptance is separate. The consumer is root's actual finite ordered manifold
cell comparison, not a new generic globalization framework.

`RelativeComparisonComposition.lean`, namespace
`LashofRelativeComparisonComposition`, proves:

- `trans p₂₁ p₁₀ q₂₁ q₁₀ d₂ d₁ d₀ h₂₁ h₁₀`: two original
  `StrictRelativeComparison` squares give the comparison for the two
  composite restriction arrows. It adds no Kan, fibration, closedness,
  inverse, or extension hypothesis.
- `refl d`: the exact zero-step comparison, with both restriction maps identities.
- `NestedComparison D K hDK`: an abbreviation using the EXISTING regular
  and formal simplicial sets over `M`, original differential, target/model
  `Poincare4D.Euclidean4`, and the original spatial restriction maps.
- `nested_sets_trans hDK hKL hDKcomp hKLcomp`: the original nested-set consumer,
  returning `NestedComparison D L (hDK.trans hKL)`.
- `nested_sets_refl D`: the original same-set restriction base case.

The generic proof first lifts the bottom data to the middle square using the
restriction of the final formal map, then lifts that result to the top square.
The homotopy in the first call has the SAME underlying map as the prescribed
original homotopy; only its endpoint association changes. The final equality is

`H₂.h ≫ (q₂₁ ≫ q₁₀) = (H₂.h ≫ q₂₁) ≫ q₁₀ = H₁.h ≫ q₁₀ = H₀.h`.

No time concatenation, homotopy-class replacement, or extra chosen comparison
is involved. The nested-set proof uses the already proved literal regular and
formal `restriction_comp` laws; the base case checks the existing representative
quotients directly. It needs only `[TopologicalSpace M]`,
`[TopologicalSpace.MetrizableSpace M]`, `[ChartedSpace Euclidean4 M]`.

Provenance: `RelativeComparisonContract.lean` (source commit `70601f1a`) is the
project's strict interpretation of the Lashof printed-p306 comparison with
the pp292–296 uniform spatial germ convention. `RegularClosedSSet.lean` and
`FormalClosedSSet.lean` (source commit `9f27734f`) supply restriction composition.
This elementary composition is derived here from those contracts; it is not
attributed to a separately quoted theorem.

Verification: official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Final source SHA256
`f87222832fd8b0117a86682becd4494df8f9be5c650b8e4623c16565c236ee4b`.
Actual final build exit 0, no diagnostics, all four public theorem axiom queries
exactly `[propext, Classical.choice, Quot.sound]`. The first compilation exposed
two endpoint-coercion elaboration errors; the final source explicitly unfolds
those endpoint equations and passes. Failed-run artifacts are diagnostics only.
No old module was rebuilt and no source outside this scope was changed.

Build command, run within this directory:

```sh
python3 compile.py RelativeComparisonComposition.lean RelativeComparisonComposition
```

Scope limits: this proves two-step composition and its original-set interface.
It does not establish any new geometric cell comparison, construct the ordered
sequence, realize simplicial homotopies as raw parameter families, close Lashof
B/S2, or prove the final topological Poincare theorem.
