# Compact parameter-uniform native immersion separation

## Actual result

`Poincare4D.ParametricImmersionSeparation.parametric_uniform_separation`
proves, for the SAME given family `β : F → ℂ → X` and compact `S`,
that one OPEN parameter neighborhood `V` of zero and one `ε>0` satisfy

```lean
∀ v∈V, ∀ x∈S, ∀ y∈S, dist x y<ε → β v x=β v y → x=y
```

The only raw geometric inputs are joint `ContMDiffAt` at `(0,x)` for `x∈S`,
immersion of `β 0` on `S`, and genuine interior images of `β 0` there.
`F` is an arbitrary finite-dimensional real normed parameter space.
`X` is the original half-space-four smooth manifold; **no Boundaryless instance is assumed**.
No compactness/nonemptiness of all X, no global chart, no embedding family,
no desired separation certificate, and no global smoothness away from the working locus are input.
The empty working set is included.

Frozen target: `ParametricSeparationTarget-002`, actually compiled before Core work.
Main: `ParametricUniformSeparation-002`, exit 0.
Expanded unchanged raw consumer: `ParametricSeparationConsumer-001`, exit 0.
The latter also proves `eventually_parametric_uniform_separation`, retaining a single epsilon
before any subsequent small parameter is selected.

Import `ParametricUniformSeparation` or `ParametricSeparationConsumer` and prepend this scope's
`objects/` to the existing self-pair/native-interior environment.

## Genuine local injectivity proof

1. `exists_open_injOn_of_euclidean_rank` derives a continuous-linear left inverse of
   the actual injective derivative in finite dimensions. Applying the real inverse
   function theorem to the projected map supplies a TRUE open injectivity neighborhood.
2. `exists_parameter_source_injectivity_rectangle` obtains the actual native interior
   chart internally at `β 0 x` and forms the augmented Euclidean map
   `G(v,z) = (v, e(β v z))` on `F × ℂ`.
3. Its derivative is `(fst, D)` where `D` is the actual joint chart derivative.
   Its source-direction restriction is the original derivative of `e ∘ β 0`.
   A vector in the augmented derivative's kernel has parameter component zero;
   original source rank then forces its source component zero. Thus the ACTUAL full
   derivative is injective, not just the nearby source derivatives.
4. Apply the projected IFT to this augmented map. An open product rectangle inside its
   injectivity neighborhood gives simultaneous injectivity of all β-v slices there.
5. Take a finite source subcover of compact S, intersect the corresponding finite
   parameter neighborhoods, and apply the metric Lebesgue number lemma to that SAME
   finite source cover. This supplies the uniform epsilon excluding the near diagonal.

This proves the requested conclusion stronger than mere openness of rank.
The reference's private `eventually_uniform_embedding_dist` proves compact C0 closeness,
not the needed injectivity statement; it is not incorrectly substituted for this proof.
The original fixed-map IFT pattern from `LocalSelfPairGeometry` is generalized here to
an actual augmented family. Original supplier source pins are in `SUPPLIER_PINS.json`.

## Verification and limits

The all-owned std3 / safety gate is `AuditParametricSeparation`.
Exact receipt paths, declaration counts, source/log/olean hashes and standard axiom results
are in `VERIFICATION.json`. It includes private/generated owned declarations and rejects
owned axioms, unsafe, partial and implementedBy declarations. Native chart and original
chart-rank supplier module origins are checked. Official Lean 4.35.0 is used.
No dependency rebuild, Git operation, other-agent launch, or foreign source edit was performed.
All failed attempts and their logs remain in `build/`.

This module does NOT establish parametric self-transversality, genericity, no triples,
framing, global immersion existence, DET, or the original Freedman theorem.
Independent mathematical milestone acceptance is left to the parent; this record is an author gate.
