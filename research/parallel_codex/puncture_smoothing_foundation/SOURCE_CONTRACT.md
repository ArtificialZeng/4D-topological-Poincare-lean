# Source-grounded smoothing dependency contract

## Primary-source check

Freedman, *The topology of four-dimensional manifolds* (1982), printed p.366,
Corollary 1.2, uses the following sufficient condition: a connected noncompact
topological n-manifold admits a smoothing when the classifying map of its
topological tangent microbundle lifts along `BO(n) → BTop(n)`. The paragraph
explicitly includes every positive finite n and applies it at n = 4.
Contractibility removes the lifting obstruction. The original project PDF and
TXT were read without modification. The rendered page was visually checked;
local evidence is `sources/freedman_p366.{png,txt}`.

Freedman's reference [32] is Kirby–Siebenmann, *On the triangulation of
manifolds and the Hauptvermutung*, Bull. AMS 75 (1969), 742–749,
[DOI](https://doi.org/10.1090/S0002-9904-1969-12271-8).
Its printed p.742 classification theorem concerns stable PL reductions in
dimensions at least six, or at least five without boundary. That statement
is not applied in dimension four here.

Reference [33] is Kirby–Siebenmann, *Foundational Essays on Topological
Manifolds, Smoothings, and Triangulations*, Annals of Mathematics Studies 88
(1977). In its Annex C, printed pp.313–315, the tangent microbundle is
explicitly the diagonal/first-projection diagram. Theorem 4.1 uses open
metrizable manifolds with no compact components. Printed p.315, Theorem 4.4,
relates components of CAT structures to lifts to the **unstable** `BCAT(m)`.
Here CAT includes DIFF (smooth C∞), and the following paragraph explicitly
includes m = 4 and credits Lashof's proof. Essay V, p.222, Addendum 1.4.1
states a PL open-four-manifold result; pp.230–231, §1.6(A), explain the DIFF
quasi-space formulation. We use only the smoothing-existence implication,
not a dimension-four uniqueness or isotopy classification.

The complete 364-page primary book was downloaded from the
[Edinburgh mirror](https://www.maths.ed.ac.uk/~v1ranick/papers/ks.pdf).
The same book is linked from the
[author's site](https://math.berkeley.edu/~kirby/).
The p.315 statement was visually checked in `sources/ks1977_page_323.png`
(PDF page index 323). The full text extraction is
`sources/kirby_siebenmann1977.txt`.

## Constructed mathematical object

For a space M charted over an additive topological group E, the construction
`tangentMicrobundle` has:

```text
total space:       M × M, with its existing product topology
section:           x ↦ (x, x)
projection:        (x, y) ↦ x
chart at e:        (x, y) ↦ (x, e(y) − e(x))
chart inverse:     (x, v) ↦ (x, e⁻¹(v + e(x)))
source:            e.source × e.source
target:            {(x,v) | x ∈ e.source and v + e(x) ∈ e.target}
```

Both sets are open; both maps are continuous on their respective sets; both
inverse laws, projection preservation, and the zero equation for the entire
local diagonal are proved. The target is a neighbourhood of the zero section
over `e.source`. This is a representative with locally trivial germs; it is
not a claim that the whole total space is a globally trivial bundle.

`Microbundle.GermEquiv` means an open partial homeomorphism near the entire
section, preserving section and projection. Identity, inverse and composition
are implemented. `Microbundle.IsTrivial` requires such an equivalence with
the zero-section/first-projection product. No general tangent triviality is
inferred from the total-space notation `M × M`. The self-charted model E
does have a proved trivialization, specializing to Euclidean4.

`actualPunctureTangent p` is this construction on the literal subtype
`P = ({p}ᶜ : Set M)`, using the same open-submanifold atlas constructor as
`ActualProperCobordism`. The topology never changes. The representative is
proved equal to the one constructed using **any** other atlas on that same
topology, including a future smooth atlas.

## Explicit residual theorem inputs

For the actual puncture of the original Hausdorff topological homotopy
four-sphere, write `τP = actualPunctureTangent p`. The compiled reduction
`exists_actual_puncture_smoothing_of_microbundle_inputs` takes two ordinary
theorem arguments:

1. `MetrizableSpace P → ContractibleSpace P → τP.IsTrivial`.
2. `ConnectedSpace P → NoncompactSpace P → SecondCountableTopology P →`
   `MetrizableSpace P → τP.IsTrivial →` the displayed smoothing conclusion below.

Input 1 is the missing contractible-base microbundle trivialization theorem.
No microbundle homotopy theorem, numerable bundle classification, or
microbundle-to-bundle reduction has been proved in this deliverable.
Metrizability is explicit; no unrestricted theorem about arbitrary
contractible base spaces is asserted.

Input 2 is the **trivial-tangent special case** of the noncompact rank-four
lifting/smoothing criterion. A trivial tangent germ can be identified with
the microbundle underlying the trivial real rank-four vector bundle, giving
the required unstable reduction. The formal theorem realizing that bridge,
and the noncompact smoothing theorem itself, are still included in this
explicit residual input. No classifying spaces or lifting proofs are
pretended to have been formalized. Triviality is a sufficient condition here,
not a characterization of all smoothable manifolds.

The output is literally:

```lean
∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
  letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
  IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M)
```

The reduction reuses the exact existing project proofs of puncture
contractibility, second countability, and actual proper equivalence.
Noncompactness follows by pulling back a hypothetical compact whole
puncture under the existing proper map from Euclidean4. Connectedness and
metrizability then come from library results.

`ActualSmoothingConsumer.lean` calls the exact existing
`poincare_of_actual_smoothing_and_bare_proper_product` with that output and
the unchanged bare-product theorem argument. This is a compiled conditional
consumer, not a discharge of either smoothing input or the proper-product
input. No `axiom`, `sorry`, or structure field asserting a smoothing has
been introduced. The first deliverable stops here.
