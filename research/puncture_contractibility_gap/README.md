# Puncture contractibility: exact scope and remaining theory

> Resolved update, 2026-10-16: every original puncture is now proved contractible by the directly constructed retraction route in `stable435/formal/Poincare4D/PunctureContractibility.lean` (196-module official Lean 4.35.0 unified gate PASS). The historical CW/ANR search below is no longer a blocker for that conclusion. Final Euclidean recognition remains open in this formalization.


## Requested target

The benchmark assumptions are exactly

```lean
{M : Type u} [TopologicalSpace M] [T2Space M]
[ChartedSpace Poincare4D.Euclidean4 M]
(h : M ≃ₕ Poincare4D.Sphere4)
```

The desired new conclusion is

```lean
∃ p : M, ContractibleSpace ({p}ᶜ : Set M)
```

This target has **not** been proved in this pass. No contractibility,
CW homotopy type, ANR structure, triangulation, or smooth structure has
been inserted as an additional premise.

## Actual new Lean result

`formal435/Poincare4D/PunctureLowHomotopy.lean` proves under these exact
assumptions, for **every** `p : M` and **every** `q : ({p}ᶜ : Set M)`,

```lean
Subsingleton (HomotopyGroup (Fin 2) ({p}ᶜ : Set M) q) ∧
Subsingleton (HomotopyGroup (Fin 3) ({p}ᶜ : Set M) q)
```

It also proves that every continuous standard two-sphere or three-sphere
map into each puncture is null-homotopic. The generic intermediate theorem
applies to any simply connected space with the reference library's actual
integral singular acyclicity, with no manifold premise.

The proof uses `BasicTopology`'s already established simple connectivity
and acyclicity. `integerCoefficients` and `integralSingularCoefficients`
both unfold to `ModuleCat.of ℤ (ULift.{u} ℤ)`, and the two singular homology
definitions unfold to the same Mathlib chain complex homology. Thus the
vanishing fed to Hurewicz is the actual integral homology of the puncture.

## Positive API findings

* `DifferentialGeometry/Topology/Homology/HurewiczTwo.lean` has the actual
  unconditional injectivity/bijectivity theorems for a simply connected
  space. In particular,
  `injective_sphereHurewicz_triangleSphereFundamentalClass` injects π₂ into H₂.
* `DifferentialGeometry/Topology/Homology/HurewiczThree.lean` proves
  `bijective_sphereHurewicz_tetrahedronSphereFundamentalClass` for simply
  connected spaces with trivial π₂. This injects π₃ into H₃ and suffices
  for the second step above. Its extra π₂ hypothesis is discharged by the
  degree-two theorem, not assumed.
* `HurewiczSphereCriterion.lean` contains parameterized equivalences
  between Hurewicz injectivity and sphere nullity. These equivalences do
  **not** prove their injectivity/nullity sides in arbitrary degree.
* `HurewiczNullhomotopyCriterion.lean` identifies equality with the
  constant free homotopy class and genuine `ContinuousMap.Nullhomotopic`.
  The new sphere-map conclusions use this proved identification.
* `Topology/FundamentalGroup/FiniteGeneration/FiniteLocalCover.lean`
  proves `GC.Topology.normed_stronglyLocallyContractible` and
  `GC.Topology.charted_stronglyLocallyContractible`, so actual strong
  local contractibility of the charted manifold is available. Open
  embedding transport gives it on the puncture as well. This is useful
  local input, but does not assert CW homotopy type.

## Precisely missing bridges

Two independent parts of the usual Hurewicz/Whitehead route are absent
from the searched source API:

1. **Beyond degree three:** a theorem proving Hurewicz injectivity in
   degree `n ≥ 4` from lower homotopy-group vanishing, or another theorem
   turning simply connected integral acyclicity into vanishing of all
   homotopy groups. Low-degree vanishing is not a proof of weak
   contractibility. The existing generic `sphereHurewicz` is only a map;
   its generic criterion theorems require the injectivity/nullity input.
2. **Weak-to-actual contractibility for these manifolds:** a proved
   construction of CW homotopy type / suitable ANR domination for
   second-countable Hausdorff topological manifolds, together with an
   actual topological Whitehead theorem yielding a `HomotopyEquiv` to a
   point, hence `ContractibleSpace`. Alternatively one could develop an
   applicable homological Whitehead theorem for manifold CW type, which
   would bypass explicitly deriving all homotopy groups. Neither form
   was found.

A finite-dimensional domination/cellular extension route could replace
all-degree Hurewicz, but it would still require a proved domination and
extension theorem for topological four-manifolds. No such result is
available from the APIs inspected here. A cover by contractible chart
domains alone does not supply the higher intersection conditions of a
good cover, or a nerve homotopy equivalence.

## Why nearby search results do not close the target

* Mathlib `Topology/CWComplex/{Abstract,Classical}/Basic.lean` defines CW
  structures. The inspected CW files provide cells, finite structures,
  subcomplexes and a one-skeleton graph. They do not construct CW
  homotopy type for an arbitrary topological manifold, nor prove
  homological or topological Whitehead recognition.
* Mathlib `AlgebraicTopology/ModelCategory/Homotopy.lean` proves abstract
  `RightHomotopyClass.whitehead` and `LeftHomotopyClass.whitehead`. Their
  premises include a model category, cofibrant and fibrant source and
  target, and a categorical `WeakEquivalence`. The searched library has
  no TopCat model structure, no identification of its weak equivalences
  with homotopy-group isomorphisms, no required manifold cofibrancy, and
  no conversion of this abstract output to the needed continuous
  homotopy equivalence. Applying that theorem would require proving
  these bridges, not merely supplying an existing instance.
* Mathlib `Topology/Homotopy/LocallyContractible.lean` supplies the local
  contractibility notions and their open-embedding transport. It does
  not prove a CW-type, ANR, weak-Whitehead, or global contraction theorem.
* Reference smooth neighborhood retraction theorems, for example
  `Topology/Manifold/Embedding/CompactRetraction.lean`, require smooth
  manifold/embedding data. The benchmark supplies a topological
  `ChartedSpace`, with no smooth structure. They cannot be used here
  without proving that extra data.
* Reference simplicial vertex-star/face-star contraction results assume
  an already given Euclidean simplicial complex. They do not triangulate
  the benchmark manifold. `OrderedSimplicialSet` constructs the ordered
  simplicial set of an existing complex, not a good-cover nerve
  equivalence for an arbitrary manifold.
* `GC.Topology.exists_finite_pairwise_simplyConnected_cover` in the same
  `FiniteLocalCover.lean` chooses finite path-connected open sets such
  that each intersecting pair has its union contained in some simply
  connected larger set. It does not show that their intersections are
  contractible, and does not produce a homotopy equivalence with a
  nerve. This weaker pairwise property is enough for its consumer's
  fundamental-group finite generation, not for the requested global
  contraction.
* `Topology/Homology/Punctures/PuncturedAcyclic.lean` proves
  `acyclic.of_contractible`; its implication goes from contractibility
  to homology vanishing, so it cannot be reversed here.
* `Topology/Cobordism/Filling/HomotopySpherePuncture.lean` has
  `exists_smoothSpherePuncture`, but it assumes a smooth `IsManifold` and
  outputs simple connectivity plus acyclicity of the base. It does not
  output a contraction.

## Search scope and conclusion

Searches covered the complete reference `DifferentialGeometry/Topology`,
its `External/CanonicalTopology/Topology` source, Mathlib `Topology`,
`Geometry/Manifold`, and `AlgebraicTopology`, including declaration names,
uses of `ContractibleSpace`, `HomotopyGroup`, `sphereHurewicz`, weak
contractibility, CW approximation/type, ANR/ENR/retractions, and nerve /
contractible-cover terminology. The key candidate declarations were
read with their complete hypotheses. This is a repository API audit,
not a claim that the mathematical bridges do not exist.

The result delivered here is strictly low-degree homotopy vanishing.
The exact benchmark's puncture-contractibility conclusion and the
overall topological Poincare identification remain unproved by this
module.
