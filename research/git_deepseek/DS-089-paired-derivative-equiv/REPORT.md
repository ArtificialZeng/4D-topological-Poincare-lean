# DS-089 Paired Derivative Equivalence — author report

## Scope and result

This bounded block proves the finite-dimensional real linear-algebra prerequisite
for the transverse embedded `S²` intersection consumer. It is **not** the
manifold/chart or inverse-function-theorem consumer, and it does not claim
Whitney, DET, or Poincaré completion.

Module: `PairedDerivativeEquiv`
Namespace: `Poincare4D.TransverseSphereIntersections`

For real normed spaces `E F G`, the module defines

```lean
pairedDerivative (A : E →L[ℝ] G) (B : F →L[ℝ] G) : E × F →L[ℝ] G
```

as the literal difference map `(x, y) ↦ A x - B y`, and proves the standalone
genuine bijective-difference lemma

```lean
pairedDerivative_bijective (A) (B)
  (hA : Injective A) (hB : Injective B)
  (hAB : IsCompl A.range B.range) : Bijective (pairedDerivative A B)
```

without assuming an inverse, rank, determinant, or the desired equivalence.
For finite-dimensional `E F G` it then constructs the actual continuous linear
equivalence

```lean
pairedDerivativeEquiv (A) (B) (hA) (hB) (hAB) : (E × F) ≃L[ℝ] G
```

with the exact application theorem

```lean
pairedDerivativeEquiv A B hA hB hAB p = A p.1 - B p.2
```

for every `p : E × F`.

## Proof architecture

1. `pairedDerivative` is `A.comp fst - B.comp snd`; application is definitional.
2. Injectivity: `pairedDerivative A B p = pairedDerivative A B q` rearranges to
   `A (p.1 - q.1) = B (p.2 - q.2)`. The left side lies in both `A.range` and
   `B.range`, hence is zero by `IsCompl.disjoint`; injectivity of `A` and `B`
   then forces `p.1 = q.1` and `p.2 = q.2`.
3. Surjectivity: `IsCompl.sup_eq_top` gives `G = A.range ⊔ B.range`.
   Decomposing `w = A x + B y` gives `w = A x - B (-y)`, i.e. the value at
   `(x, -y)`.
4. `LinearEquiv.ofBijective` turns the bijection into a linear equivalence, and
   `LinearEquiv.toContinuousLinearEquiv` (finite-dimensional source) upgrades it
   to `(E × F) ≃L[ℝ] G`; continuity of both directions comes from
   `LinearMap.continuous_of_finiteDimensional`.
5. The exact apply theorem is `rfl`.

Only `Mathlib.Topology.Algebra.Module.FiniteDimension` is imported. Explicit
dependencies on other project proofs are `[]`. There is no `sorry`, `admit`,
custom axiom, `unsafe`, `partial`, or `implementedBy`.

## Build and all-owned audit

The copied official environment is Lean 4.35.0 with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`; this scope's `objects/` directory is
prepended and all dependency caches are read-only.

`build.py` runs the exact source command and then `Audit.lean`, records exit
codes, UTC times, absolute log paths, log hashes, and source hashes under
`build/`, and writes logs under `logs/`.

`Audit.lean` imports the compiled module and, at elaboration time, enumerates
every constant owned by module `PairedDerivativeEquiv` using
`Environment.getModuleIdxFor?`. It covers public, private, and internal generated
details (`_proof_1` … `_proof_6` included), rejects any owned axiom,
unsafe/partial definition, or `implementedBy` substitution, and requires
`collectAxioms` of every owned declaration to be contained in
`{propext, Classical.choice, Quot.sound}`.

Actual result: **13 owned declarations audited, exit 0, all with exactly the
three standard axioms.** See `logs/Audit.txt`, `build/Audit.json`, and
`build/SUMMARY.json`.

The main source compile log is empty (exit 0, no diagnostics or warnings); the
apply theorem's signature explicitly carries `[FiniteDimensional ℝ G]`, so the
finite-dimensional `G` hypothesis is genuinely part of the declaration.

## Next actual consumer

Codex's independently owned manifold-chart/IFT consumer (not duplicated here):
at each actual transverse intersection of the two embedded `S²`s in the real
4D regular level, instantiate `pairedDerivativeEquiv` with the true derivatives
of the two sphere embeddings (injective, literal complementary ranges) and feed
the resulting `(E × F) ≃L[ℝ] G` difference-map equivalence to the
finite-dimensional inverse function theorem to obtain the local product chart.
