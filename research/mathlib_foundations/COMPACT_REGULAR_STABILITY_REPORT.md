# CompactRegularStability — frozen author PASS

New Mathlib-only source `CompactRegularStability.lean`, SHA256
`56025743d4d1f4363ac34c9a656e83b012a42b3898c20139f3c1e3d20179e18a`.
There are two public theorems, no private geometric input, no special options,
no `sorry`, and no new axiom. Original frozen sources, canonical modules, and
reference files were not changed. `CompactRegularStability-freeze.json` records
the final source hash and all public queries.

`IsCompact.exists_pos_forall_injective_at_zero_of_norm_sub_lt` permits an
arbitrary topological parameter space `X`, a finite-dimensional real normed
linear source `E`, an arbitrary real normed target `F`, and a compact parameter
set `s`. Given continuous data `f : X → F` and `A : X → E →L[ℝ] F` on `s`, with
`f x = 0 → Injective (A x)` there, it constructs one `ε > 0`. For any fields
`g, B`, pointwise value and operator-norm errors below `ε` imply
`g x = 0 → Injective (B x)` throughout `s`. No continuity of either perturbation
is assumed. Empty compact sets and zero-dimensional linear sources need no
extra premises; `F` need not be finite-dimensional or complete.

The proof takes the actual compact image of `(f,A)` in
`F × (E →L[ℝ] F)`. It lies in the open set
`{(v,L) | v ≠ 0 ∨ Injective L}`, using native
`ContinuousLinearMap.isOpen_injective`. The native compact closed-thickening
lemma supplies one uniform neighborhood; the product maximum metric converts
the two pointwise error bounds to membership in it. At a zero of `g`, the
nonzero-value alternative is impossible. This is a proved stability statement,
not stability supplied as a field or hypothesis.

`IsCompact.exists_pos_forall_injective_fderiv_at_zero_of_norm_sub_lt` specializes
to `A = fderiv ℝ f` for a `C¹` map and `B = fderiv ℝ g`. It imposes no extra
continuity or differentiability condition on `g`; both the value and total
Fréchet-derivative error bounds must still hold on `s`. “Regular” here means
injectivity of the displayed derivative; no surjective-regular-value assertion
is intended. Value control is essential: derivative closeness alone would allow
a nonzero constant map to be replaced by the zero constant map with unchanged
zero derivative.

Same final source, freshly compiled and all two public declarations individually
queried on both versions:

| Toolchain / Mathlib pin | Whole-source log | Public axioms | Actual headers / tracked hashes |
|---|---|---|---|
| Lean 4.35.0 / `56a005855ea17e0b0958f73ec801ae140b0a1679` | exit 0, empty | 2, standard three only | 3945 / 3949, unchanged |
| Lean 4.36.0-rc1 / `fbc1661a327737928fe9d69b74f7deaa09eecfbc` | exit 0, empty | 2, standard three only | 4006 / 4010, unchanged |

The standard three are `propext`, `Classical.choice`, and `Quot.sound`.
Evidence is in `regular-stability-435/verification.json` and
`regular-stability-436/verification.json`, including the exact compiler commands,
full public types, source/recursive-import/configuration hashes, and logs.
`verify_compact_regular_stability.py` reproduces the author gate. Cached Mathlib
objects were reused; this does not claim an independent peer review or a full
fresh rebuild of Mathlib. The completed dual-version gate was session `44540`.

For a geometric pair-difference consumer, take the compact parameter set to be
the actual selected source-pair set. The conclusion controls all new zeros on
that set, including ones absent before perturbation. It does not control source
parameters outside the compact set or establish proper localization there.
No PR has been opened.
