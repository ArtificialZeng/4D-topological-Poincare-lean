# Compact fixed-parameter selection

Task: `CX-COMPACT-FIXED-PARAMETER-SELECTION`.
Status: **proved**, author compiled; four modules, ALL5, exact raw and std3/safety pass. This is a compact-tube lemma application for the actual NDR-cylinder consumer, not a Freedman deep theorem.

## Actual API

Import `FixedParameterSelectionCore` from this scope's `objects/`.
Namespace: `Poincare4D.CompactFixedParameterSelection`.

```lean
theorem continuousAt_arbitrary_compact_selection
    {K : Type u} {B : Type v} {Z : Type w}
    [TopologicalSpace K] [TopologicalSpace B] [TopologicalSpace Z] [CompactSpace K]
    (h : C(K × B, B)) {b₀ : B} (hfix : ∀ k : K, h (k, b₀) = b₀)
    {g : Z → B} {z₀ : Z} (hg : ContinuousAt g z₀) (hg₀ : g z₀ = b₀)
    (a : Z → K) : ContinuousAt (fun z => h (a z, g z)) z₀
```

The parameter selection `a` is arbitrary, including at `z₀`. There is no continuity premise on `a`, no Hausdorff or metrizability premise on any space, and no extra nonemptiness premise on K. The joint continuity of h, compactness of K and common fixed-point property are genuine premises.

`compactFixedParameterSelectionTarget_holds` proves the frozen universally quantified Prop. `exactRaw` is its literal expanded consumer; `Poincare4D.CompactFixedParameterSelection.actual_compact_fixed_parameter_selection`, defined in the audit module, actually applies the proved producer to that raw consumer.

## Existing infrastructure and proof

The searched existing producer is Mathlib's `IsCompact.eventually_forall_of_forall_eventually` at
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Compactness/Compact.lean:459`.
It is the uniform-neighborhood form of the compact tube lemma. It is reused directly; this packet does not reprove finite subcovers or compact-product topology.

For every neighborhood V of b₀, continuity of `(b,k) ↦ h(k,b)` and `h(k,b₀)=b₀` give the neighborhood estimate at every `(b₀,k)`. Compactness makes it uniform: near b₀, all k satisfy `h(k,b)∈V`. Pull this estimate back along g, then instantiate k with the entirely arbitrary `a z`.

## Actual consumer and scope

The root NDR-cylinder proof uses a parameter such as `min(s*t/u(b),1)` at the zero set of u. The parameter itself need not be continuous there. Once the root supplies its actual compact parameter type (for example the unit interval), joint homotopy h, all-parameter fixed-point law at b₀ and the continuous base coordinate g, the theorem proves continuity of the composite. This packet neither defines nor proves the root's NDR formula, its interval-range obligations, or the mapping-cylinder assembly.

## Verification and provenance

- Frozen Target-001 passed before Core; frozen Raw-001 matches its stored byte hash.
- Core-002, Raw-001 and Audit-001 all exit 0, zero warnings on official Lean 4.35.0.
- The raw consumer type is definitionally equal to the frozen target; the actual producer supplies it.
- ALL5 checks every owned declaration including private/generated names (both counts zero), rejecting owned axioms/unsafe/partial/implementedBy. Transitive axioms are exactly within `propext`, `Classical.choice`, `Quot.sound`.
- Core-001 failed because `ContinuousAt` needed explicit unfolding before rewriting `g z₀=b₀`. Its source snapshot and failure receipt are retained. No statement was weakened.
- No supplier or full library rebuild was run. Only the own scope was written. This is author validation, not independent semantic review.

Run a single own module with `python3 environment/build.py MODULE` from this scope. `VERIFICATION.json` lists the final source-bound receipts. `objects/` is intentionally untracked and can be regenerated with the four module builds in the order Target, Core, Raw, Audit.
