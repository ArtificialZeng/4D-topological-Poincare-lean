# Next actual cell comparison — bounded source specification

The next missing result is **the differential on the entire closed Euclidean disk**, followed by the attaching-trace comparison. Consume the proved `LashofActualSourcePointEquivalence.actual_point_differential_homotopy_equivalence`; no canonical disk inverse is required.

**Original argument.** Lashof, printed pp.298–299, Step 1(a), calls regular disk→center restriction a homotopy equivalence, proved by surjectivity/injectivity on all homotopy groups using shrinking and nullhomotopy concatenation. Step 1(b), p.299, uses microbundle covering homotopy for formal disk→**fixed center-fibre** restriction. Steps 1(c–d), pp.299–300, identify the point differential and use the commuting square. Our spatial formal point germ is not literally that fixed-fibre object; the proved point HE supplies the bridge. The handle induction is pp.301–303; pp.305–306 require preservation of the complete previously specified boundary homotopy. Reference: local `lashof_aarhus1970_pp282_355.txt`, these printed-page blocks.

**Exact proposed disk terminal (specification, not a newly proved declaration).** Under the existing assumptions `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]`, set `D := Metric.closedBall (0 : E) 1`. The target uses the existing carriers verbatim:

```lean
∃ r : LashofFormalGermSSet.formal (E := E) E Q D ⟶
      LashofRegularGermSSet.regular E Q D,
  Nonempty (SSet.Homotopy
    (LashofFormalGermSSet.differential (E := E) E Q D ≫ r)
    (𝟙 (LashofRegularGermSSet.regular E Q D))) ∧
  Nonempty (SSet.Homotopy
    (r ≫ LashofFormalGermSSet.differential (E := E) E Q D)
    (𝟙 (LashofFormalGermSSet.formal (E := E) E Q D)))
```

No realization, inverse or desired equivalence is input. `D` is nonempty; `E = EuclideanSpace ℝ (Fin 4)` is the intended case.

Existing `LashofRegularSourceChart.chartIso`, `LashofFormalSourceChart.sourceIsoTo` and the differential square transport this result to a genuine chart image of `D`. Its chart must contain the **whole original cell**; a centered point chart alone does not establish that fact.

**Shortest route.** Prove weak equivalence of the literal regular and formal `restriction (X := {0}) (K := D) h0D`. `DiskPointCompression.exists_point_germ_disk_extension` supplies regular surjectivity geometry; `exists_disk_point_comparison` supplies the actual disk homotopy and point-relative agreement for injectivity. Still required: turn arbitrary-dimensional sphere/disk or simplicial-boundary input into common representatives, preserve its boundary agreement, and obtain the SSet homotopy-group conclusion. Individual-simplex surjectivity or an existential path is insufficient.

The formal half needs a whole-disk conclusion in **ambient `τE`**. `FormalDiskContraction` uses `τU`; `AmbientFormalContraction.contractionMap` already fixes this and gives endpoint `(a,0;0,y−x)`, but its representative/quotient consumers are point-indexed. Construct a convex neighborhood containing the entire original compact disk inside the original domain, retain the whole diagonal and original open source, and prove agreement on the disk. Point-only shrinking does not supply this.

**Pinned-library correction.** The pinned `Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations` explicitly leaves the full Quillen model-category structure TODO (lines 72/77); its scoped cofibration/fibration structures do not supply an instantiated SSet `WeakEquivalence`/`ModelCategory`. The preceding weak-equivalence route is mathematical motivation, not a callable generic Whitehead route in this environment. The concrete replacement is to construct **full boundary `I.rlp`** for each actual disk→point restriction. Mathlib's `SSet.rlp_monomorphisms` identifies this with RLP against all monomorphisms; an empty-domain lift gives a section and a cylinder-boundary lift gives an actual inverse homotopy. Root assigned that abstract conversion to DS031. The geometric boundary-RLP producer remains unproved and cannot be assumed. `GeneralComparison` still requires genuine inverse/homotopy data, but no canonical inverse is needed.

**Isotopy boundary.** DS027 `ds027_final` preserves the entire cell set and fixes an open trace neighborhood. It produces an actual formal path, but cannot squeeze that entire cell into a point neighborhood. Thus it is a relative shell tool, not already a disk restriction weak-equivalence proof. Formal concatenation supplies joining, not this missing equivalence.

**Exact subsequent trace consumer.** For an actual index `<4` handle `H` and its original attaching set `T ⊆ H`, instantiate the two vertical maps with the literal regular/formal restrictions. Inputs are `K : SSet`, `fT : K ⟶ regular M Q T`, `ΦH : K ⟶ formal M Q H`, and the original `hT : SSet.Homotopy (fT ≫ differential … T) (ΦH ≫ formalRestriction)`. Output must be `fH` and `hH` with `fH ≫ regularRestriction = fT` **and** `hH.h ≫ formalRestriction = hT.h`. Existing `index_zero/one/two/three_restriction_fibration` and `formal_restriction_fibration` provide the vertical properties for their actual sets (formal: metrizable source, closed trace). The disk result alone does not yet give horizontal HE on a non-disk attaching trace: Lashof's handle/fibre induction remains to be realized on those original sets. No hypothetical `HandleData` or assumed horizontal equivalence should replace that production.

This note is a bounded specification read, not a proof or compilation receipt. No Lean source or frozen concatenation artifact was changed.
