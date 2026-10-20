# Actual finite native critical-value separation

Author: internal Codex subagent `progress_deepseek`, NOT external DeepSeek. This is a new finite proof producer, not another normal-frame review. The genuine local native perturbation, annular no-new-critical proof and original-MorseData rebuilding are reused from internal Codex `progress_claude`: base proof `370100b0df9e6451b2d715cf644e821e05d38340`, stronger support API proof `e76837b4f8e6c985e988bf7feca169b6a33f9261`, handoff `b92146d73d5b55eb2dbe47424f5859d62e8e0fce`. No model version or external-Claude contribution is inferred from the agent name.

**Actual author gate: three mathematical sources and Audit official Lean4.35.0 exit0, zero final warnings, all12 owned/private/generated declarations standard3 only; no owned axiom/unsafe/partial/implementedBy. Final matching-source compilation11.341810667seconds; Audit4.575015125seconds.** Independent milestone semantic review is not performed inside this author task. No architecture or project completion percentage is changed.

## Actual terminal and inputs

Entry import `ActualFiniteCriticalValueSeparation`; namespace `Poincare4D.ActualFiniteCriticalValueSeparation`. Primary theorem:

```lean
exists_actual_finite_critical_value_separation_with_support
    (D₀ : OriginalMorseData U g f₀ f₁)
    (hab : a < b)
    (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a)
    (hb : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) b)
```

On the SAME literal `CappedCylinder (U : Set P)` this produces an actual new function `g'`, its actual full `OriginalMorseData U g' f₀ f₁`, and a real compact interior support K with:

- `IsCompact K`, `K ⊆ g ⁻¹' Ioo a b`, every K-point native interior, and `EqOn g' g Kᶜ`.
- `ModifiedWithin g a b g'`, so ALL points outside the ORIGINAL g-open-slab are fixed and original endpoint/slab preimages have the actual inherited equalities.
- At EVERY W-point, new native criticality iff old native criticality; every old native critical point has the SAME true native Morse index.
- `g'` injective on BOTH the original slab-critical set and the actual new slab-critical set. Their point sets coincide by real ModifiedWithin preimage control and the critical equivalence.
- Original a/b remain regular on ALL THREE strata.
- Whole original physical-end restrictions remain exactly f₀ and f₁, not only at finitely many points or on an unspecified smaller end.
- `D'.neighborhood = D₀.neighborhood`; `D'.bottom_neighborhood = D₀.bottom_neighborhood \ K` and the analogous top relation.

The smaller original-name terminal merely projects this producer; it does not choose a second perturbation. Exact compiler-expanded types, including every typeclass, are in `EXACT_TERMINAL_TYPES.txt`. P is Type0 with its actual Euclidean4 smooth structure and T2; this is not a new arbitrary-universe theorem.

No already chosen perturbation, finite separated function, desired new MorseData, current chart, derivative/index certificate, or compact support is an input. Original D₀ and endpoint regularity are genuine prerequisites already supplied by the actual original realization/regular-level machinery. A new M/h/p realization for this NEW function is not silently asserted: later callers must lawfully rebuild its charts/families/controls where necessary.

## Construction and dependency trace

1. `exists_small_shift_avoiding` (module `FiniteShiftAvoidance`) takes the actual eventual small-parameter neighborhood and a finite forbidden set. A real positive open interval contained in that neighborhood is infinite; it cannot be contained in the finite translated bad-value set. Thus the output epsilon is genuinely sufficiently small AND avoids every bad output value. A desired successful epsilon is not assumed.
2. `exists_actual_shift_avoiding_finite_with_support` internally obtains the CURRENT function's Morse chart at p using `hasSeparatedHandleCharts_of_morse` on the compact singleton `{p}`. The chart center equality is used to identify p, criticality, the scalar value and the retained other-critical-value condition. This actual chart producer uses the physical-boundary manifold's genuine interior at the critical point, not a fake global Boundaryless instance.
3. The same theorem invokes the actual stronger native shift producer ONCE. That existing theorem supplies real smoothness, compact interior support inside the current original open band, no-new-critical equivalence, actual index equality, other critical values fixed, new full OriginalMorseData and exact end/neighborhood controls. None of its local bump/annulus/isolation/MorseData geometry is reproduced in this scope.
4. Finite induction first separates the earlier finite set for the CURRENT function; then it moves the new point's value away from the finite image of those points. All earlier values remain exactly fixed because they are other genuine critical points. Critical-location and actual Morse-index statements compose globally. The iteration uses a newly supplied chart for the newly produced function each time; old charts are not incorrectly assumed to retain their normal-form equation.
5. The actual supports combine as `K₁ ∪ K₂`. Compactness and native-interior membership follow from the two real supports. The second support's membership in the CURRENT function's open band is transported back to the ORIGINAL g-band by the first `ModifiedWithin.preimage_Ioo`. Outside the union, the two actual function equalities compose. The exact bottom/top-neighborhood equations are proved by set difference/union logic; no informal support estimate is substituted.
6. The original entire closed regular slab is genuinely compact by the existing actual-native MorseStrip producer. D₀.finite then supplies a finite original open-slab critical set. Its actual toFinset is fed to the induction. No finite critical-point enumeration is supplied as an extra endpoint input.
7. The new and original slab-critical point sets coincide. Native a/b regularity follows using the actual left/right singleton-preimage identities and global critical equivalence; original f₀/f₁ endpoint regularity is unchanged. Exact original end restrictions are extracted from the genuinely new D'.

The empty finite set takes the actual old g/D₀ and empty support. A nonempty step has a real p in the actual old critical set, a true original open-band condition, and a genuinely small positive perturbation. No inconsistent dimension inequality or manufactured adjacent inversion is introduced.

## Real successor consumer

The locally-finite global perturbation author consumes THIS theorem's generated pieces. Its compact supports lie in the same ORIGINAL g-level bands, and preserve the full original end functions and exact end neighborhoods. This is why the support certificate is retained, instead of being discarded after finite separation. Actual countable gluing/properness/global distinctness is a separate assigned successor and is not a theorem of this module.

## PASS / MISSING boundary

| Interface | Status | Exact boundary |
|---|---|---|
| Actual small-parameter neighborhood + finite bad values → successful positive amplitude | AUTHOR VERIFIED | Generated by finite avoidance, not an amplitude assumption |
| Current original MorseData + actual p → true current chart and local shift | AUTHOR VERIFIED | Genuine existing native producer; no whole-W Boundaryless |
| Finite original compact-slab critical set → actual finite distinct-value Morse function | AUTHOR VERIFIED | Genuine finite shift iteration, every critical location/index preserved |
| Every support → one compact interior K in ORIGINAL open band | AUTHOR VERIFIED | Finite union, true preimage-Ioo control, EqOn outside |
| Original full ends, protected neighborhood and a/b three-stratum regularity | AUTHOR VERIFIED | Complete original functions; exact N, BN/TN-minus-K equations |
| Arbitrary index ordering / adjacent inverted-value swap | MISSING | Distinct critical values do not order them by Morse index |
| Countable globally distinct Morse function / locally-finite smooth gluing and global proper controls | SEPARATE SUCCESSOR | Not proved by this finite theorem |
| Old exact charts/families and realization retained for changed g without reconstruction | NOT CLAIMED | Critical locations/indices are fixed, but an old normal-form equation is not automatically unchanged |
| Whitney disks/moves, corrected DET,2/3 cancellation, actual proper product, Poincare | MISSING | Not consequences of this finite prerequisite |

## Verification and preserved attempts

`verification.json` binds the stronger native-shift Git proof/source SHA256 and every successful current mathematical source hash/command/log. All12 new owned/private/generated declarations, including generated simp lemmas, have their transitive axioms checked; only `propext`, `Classical.choice`, `Quot.sound` are allowed. ModuleNames is cached outside the traversal. The source itself contains no sorry/admit/new mathematical axiom or desired-output premise.

Initial weak versions actually compiled first and are preserved exactly in `attempts/`, with their original successful logs. The true global successor required retaining compact support; the original local author exposed its already proved K-open-band fact with a strong API, while keeping the old public signature. This finite source then retained the real union support. One subsequent successful build emitted four deprecated Set-difference-name warnings; its exact source and log are preserved and the names were replaced by current official435 APIs. The final source/Audit is zero-warning. No old library was rebuilt, no author source outside this scope changed, no external session/account/task state or remote was operated.
