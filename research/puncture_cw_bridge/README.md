# Puncture CW/ANR/Whitehead bridge: checked boundary and actual first step

The complete implication from the benchmark hypotheses to a contractible puncture is **not yet formalized**. This directory supplies a proved local/metrization start and a source-grounded account of the remaining bridge. No CW structure, CW homotopy type, ANR, global contraction, triangulation, or smooth structure is inserted as a hypothesis.

## New actual Lean result

`PunctureLocalPrerequisites.lean` is frozen at
`c51c568f71c56fa2170ad4cd5d69aceb9ebbdd2c6e9447156dd27cc212d41b60`.
Official Lean **4.35.0** recompiled the complete 122-line source and produced its `.olean`, with exit 0 and no diagnostics. All **10 public declarations** have standard-three-only axiom audits; eight source/dependency hashes were unchanged. Evidence: `verification.json`, `source.log`, `axioms.log`, the hash manifests, and reproducible `run_verification.py`.

Namespace: `Poincare4D.PunctureCWBridge`.

- `metrizableSpace_of_homotopyEquiv_sphere4`: under the literal benchmark `T2Space M`, `ChartedSpace Euclidean4 M`, and `h : M ≃ₕ Sphere4`, the original manifold is metrizable. It uses the already proved compactness and second countability in `Poincare4D.BasicTopology`, then genuine Urysohn metrization.
- `secondCountable_puncture`, `metrizable_puncture`, `separable_puncture`: these properties are inherited by the actual subtype `({p}ᶜ : Set M)`; separability uses its second countability.
- `punctureChartedSpace`, `locallyCompact_puncture`: the actual open-complement atlas and its actual locally compact topology.
- `exists_precompact_contractible_chart_neighborhood`: for **any dimension n**, any Hausdorff Euclidean-charted `X`, any open `U` containing `x`, constructs an actual open embedding `φ : E_n → X` centered at `x`, with range in `U`. Its actual image `V = φ '' ball 0 1` is open and contractible, contains `x`, and has **compact closure still contained in U**. The proof composes the reference whole-Euclidean chart embedding into the actual open subtype `U` with the subtype embedding. Compactness of the larger closed chart ball proves closure containment. The actual image homeomorphism transports the convex-ball contraction.
- `stronglyLocallyContractible_of_euclidean_atlas`, `stronglyLocallyContractible_puncture`: derive the Mathlib SLC class from this proved basis.
- `exists_puncture_contractible_open_neighborhood`: the precise actual puncture specialization, valid throughout each prescribed relative-open neighborhood, without any global homotopy or smooth assumption.

The archived `InterfaceProbe.lean.txt` is an exploratory interface check, not an imported Lean module or a claimed successful proof. The final `.lean` and the audit copy are fully checked. Building the newly needed Mathlib metrization dependency succeeded; replayed reference traces emitted their existing module-system advisory warnings. The final new source and its complete axiom check emit **zero warnings**. No frozen main157, original reference, or RC3 source was edited.

## Exact existing-library contracts

All paths below are relative to the project root. `library-source-inventory.json` records hashes and the read-only search boundary. The negative search is a library inventory finding, not a mathematical nonexistence claim.

1. `stable435/formal/Poincare4D/BasicTopology.lean:33–41` derives compactness and second countability from the original benchmark; `:100–118` derives actual puncture simple connectivity and acyclicity. No metric, smooth, or CW assumption is added there.
2. Mathlib `Topology/Metrizable/Urysohn.lean:118–129` supplies `metrizableSpace_of_t3_secondCountable`. Compact Hausdorff `M` is regular/T3, so this applies. The new Lean source verifies the actual class inference; it does not infer separability of an arbitrary subset merely from separability of its ambient space.
3. Reference `Topology/Manifold/EuclideanCellCover.lean:12–32` gives a genuine centered whole-Euclidean open embedding at every point of a Euclidean-charted space. We reuse it in the actual open subtype `U`. Reference `FundamentalGroup/FiniteGeneration/FiniteLocalCover.lean:14–33` already gives normed/charted SLC, but its class alone does not state that the contractible neighborhoods are open with compact closure. Mathlib `Topology/Homotopy/LocallyContractible.lean:43–64,96–99` distinguishes precisely these notions.
4. Mathlib `Topology/CWComplex/Classical/Basic.lean:99,135` defines actual relative and absolute CW structures, including weak topology and characteristic disks. The five files under `Topology/CWComplex` provide structure/subcomplex/finite/graph results. The search found no theorem there deriving CW homotopy type from arbitrary topological manifold charts, nor the needed topological Whitehead/weak-contractibility conclusion.
5. The named Mathlib `RightHomotopyClass.whitehead` / `LeftHomotopyClass.whitehead` in `AlgebraicTopology/ModelCategory/Homotopy.lean:212–231` assume a model category, both objects cofibrant and fibrant, and the morphism a weak equivalence. No `ModelCategory TopCat` instance or bridge making this puncture cofibrant was found. This is not a ready-to-apply topological manifold Whitehead theorem.
6. No general CW or ANR definition/local-to-global theorem was found in the pinned qinz reference. The relevant reference `Geometry/Metric/NeighborhoodRetraction.lean:23–35,75–84` assumes an **∞-smooth** manifold (and for its main compact theorem compactness); its retraction uses smooth local collapse/derivative hypotheses. Mathlib `Geometry/Manifold/WhitneyEmbedding.lean:35–38,107–132` likewise assumes an ∞-smooth manifold. These contracts do not apply to the original topological four-manifold.
7. The new repository's `Topology/Manifold/ThreeDimensional/Homotopy.lean:74–84` gets a CW structure from a finite triangulation of an **∞-smooth three-manifold**. Its CW result is genuinely dimension-specific. `Topology/CWComplex/ThreeDimensional/CWThreeHomotopyEquivalence.lean:29–45` explicitly assumes `skeletonLT C (3+1) = C` plus π₁/π₂ and a π₃ map-level bijection. It cannot be reused as an unproved 4D triangulation or Whitehead bridge.
8. There is useful general source in that repository: `Topology/CWComplex/Construction/CWRelativeHomotopy.lean:25–39` extends an actual homotopy to the next skeleton at arbitrary `n`, assuming the corresponding target homotopy group vanishes. `CWCellExtension.lean:26–35` proves continuity from actual characteristic disks and the relative base; `:81–89` gives arbitrary-dimensional cell extension. These are candidates for a general weakly-contractible-target argument. This read-only audit does **not** claim to have compiled the full CW construction closure on stable Lean.
9. Mathlib `Topology/TietzeExtension.lean:53–59` explicitly leaves absolute retracts as a TODO, while `:69–80` already proves real/product Tietze extension contracts. Euclidean neighborhood extension can start from these and actual chart coordinates, but the global ANR local-to-global and domination theorems are still missing.

## Classical theorem route, with precise premises

[Milnor, *On spaces having the homotopy type of a CW-complex* (1959), Theorem 1 and Corollary 1, pp. 272–273](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/milnorcw.pdf) identifies countable CW homotopy type with countable CW domination and with the homotopy type of a separable metrizable ANR. Its manifold corollary uses the metrizable manifold convention. The new actual metrizability/separability results above address that premise; separability alone would not suffice for a potentially nonmetrizable manifold. This route requires no triangulation or smoothing of the given four-manifold.

[Hanner, *Some theorems on absolute neighborhood retracts* (1951), §2, Theorems 3.2/3.3 and 6.1](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hanner.pdf) works with separable metrizable spaces. Theorems 3.2/3.3 establish the local ANR/open-union passage; Theorem 6.1 supplies domination by a countable locally finite polyhedron. These are classical source obligations, not imported Lean facts. The existing smooth retraction theorem cannot discharge them for topological charts.

The shortest sufficient formal target is **actual CW domination**, rather than first proving the full Whitehead theorem: construct actual maps

```
a : P → K,     b : K → P,     b ∘ a ≃ id_P,
```

where `P` is the actual puncture and `K` has an actual countable CW structure. Given vanishing of every positive homotopy group of `P` and path connectivity, the general skeleton-extension lemmas can recursively construct compatible contractions of `b` on every skeleton. Curry into `C(I,P)` and use the actual CW weak topology to prove global continuity. Then `b` is null-homotopic, so `b ∘ a`, and hence `id_P`, is null-homotopic. This would yield `ContractibleSpace P` without a general map-level Whitehead inverse.

**Remaining unproved work:** construct the above domination from the actual metrizable manifold charts (for example by formalizing Euclidean neighborhood extension, Hanner local-to-global, and the locally finite polyhedral domination construction), and finish the all-skeleton homotopy assembly. A field called `hasCWtype`, an assumed domination or retraction, or vanishing homotopy groups alone is not this missing proof.

The companion general-Hurewicz migration belongs to another agent. Its actual consumer `research/general_hurewicz_puncture/GeneralPunctureHomotopy.lean` has reported a first official-stable full-source success for all positive puncture homotopy groups. Its final freeze/audit status is tracked in that directory; this report does not replace that independent gate. These algebraic consequences and the local results above remain distinct from global contractibility.
