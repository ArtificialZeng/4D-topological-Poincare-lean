# Actual simultaneous three-stratum cell attachment

Owner: Codex subagent `/root/progress_claude` (not external Claude).
Scope: `actual_all_strata_pair_pasting/` only.

The main actual construction is

```lean
allStrataPastingHomeomorph (A : JointRoundings F c η) :
  (A.cut.lowerSet ∪ Set.range A.cut.allCellMap :
    Set (CappedCylinder (U : Set P))) ≃ₜ
  ({w | normalizedFamily A (w,0) ≤ 0} : Set _)
```

The index is exactly the original
`Index F c = InteriorAt c ⊕ (BottomAt c ⊕ TopAt c)`.
All original complete cells appear through the **literal existing**
`A.cut.cellMap`/`allCellMap`; no stratum is deleted and no alternative cell
union is substituted. Empty strata and multiple same-value points are
automatically supported.

`exists_actual_all_cell_upper_transport` then uses the already-proved actual
upper transport `198393cc4927b09df1f5c07f64f9c979880b96ab` to construct a
homeomorphism from this complete original low-cut/cell union to the entire
original sublevel `{g ≤ c+A.b/4}`. Its only inputs are the original finite
three-stratum Morse data, regular endpoints, a positive tolerance, actual
smoothness and compact sublevels of `g`, the two original end-baseline
identities, and the actual manifold/T2 properties of P. The choice of A,
local maps, regions, support separation, pasting, spatial fields, suspension
and flow are all supplied internally by proved results.

## Proof dependencies and exact geometry

* `AllRegions.lean` combines the existing native end regions with the new
  actual native interior regions. Every region is compact/closed and lies
  in its original old-map range. The original all-strata old-map separation
  therefore gives **all-index** disjointness, including mixed strata.
* Every actual correction kernel and every entire original cell lies
  **strictly inside** its own region. The end inputs are root's
  `6b8e18cd7` and DS078's actual frontier/energy producers; the interior
  input is `ef3649436c8e43eb4605c0ffd7e14e6cd2f47cb7`.
* `allSource_inter_region_eq_local` proves that the restriction of the full
  literal global source is exactly the selected original local source.
  Other cells cannot enter the region by actual old-map disjointness.
* `AllLocalPairs.lean` uses the **real original** interior/bottom/top pair
  homeomorphisms. At an interior point the complete joint normalized family
  equals `g + selected original correction - c + b/4`; this follows from
  `jointFunction_eventually_selected_on_oldMap` at the point. It is not a
  caller-supplied equality or discarded correction assumption.
* All three actual local maps fix their original outer seam. Outside all
  region interiors, no correction kernel and no cell can occur; the joint
  function is the original g. These facts are the precise hypotheses of
  the proved finite closed-region gluing theorem `205a32e2…`.

The proof needs no global `BoundarylessManifold` instance for W, no assumed
global pair map, and no assumption that interior critical points are absent.

## Scope boundary

This closes the finite **initial-set comparison and whole-upper sublevel
transport for one common critical value**. It does not prove lower-cut
pointwise fixing, preservation of each original end by the entire final
sublevel map, distinct-value iteration, infinite proper handle assembly,
Whitney moves or 2/3 cancellation, proper h-cobordism product, smoothing,
Casson standardness, DET, or the original Poincaré theorem.

The returned ambient endpoint map E does preserve each original end in
both directions, inherited from the actual upper transport. The final
sublevel map is explicitly E composed with the actual all-strata pasting;
the type does not silently assign E's endpoint property to that composition.

The existing `A.cut.unionHomeomorph` can compose the original adjunction
quotient onto this literal cell union. That quotient consumer is assigned
separately to DS080 and is intentionally not duplicated here.

Mathematical source: ordinary Morse handle attachment (Milnor, *Morse
Theory*, Theorem 3.2), realized by the existing original native local Morse
pair constructions and finite closed-set pasting. No unproved Freedman
theorem is introduced.

## Validation

Run `python3 compile.py AllRegions AllLocalPairs AllPasting ActualAllCellUpperTransport Audit`.
Official release Lean 4.35.0, exact source hashes, successful command
receipts, full terminal types and all-owned transitive-axiom results are in
`environment.json`, `verification.json`, and its selected build logs.
This is author verification; independent mathematical milestone acceptance
is recorded separately by the coordinator.
