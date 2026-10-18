# Actual whole-image normal double chart

`WholeDoubleChart.exists_whole_double_chart` proves a genuine normal chart at a double value for arbitrary topological source `N` and ambient `M`, using actual source and ambient charts and an actual differential criterion.

Inputs are a continuous map `f : C(N,M)` with `IsClosedMap f` (hence applicable to a proper map), two source charts `a,b : OpenPartialHomeomorph ℂ N`, and an ambient chart `c : OpenPartialHomeomorph (ℂ × ℂ) M`, all centered at zero. The two displayed source centers map to `c 0`, and the **entire central fiber** is contained in those two source points. In these actual charts, both written branch functions `Fi = c.symm ∘ f ∘ ai` are `C¹` at zero and the coproduct of their actual derivatives is bijective.

The proof forms the actual sum map `H(z,w)=F1(z)+F2(w)`, derives its derivative as the true coproduct, and applies the inverse function theorem. On its axes the actual chart maps exactly to the original two branches. The neighborhoods on each source branch are chosen from this actual IFT chart. The closed set `f '' (Ua ∪ Ub)ᶜ` avoids the central value by the full central-fiber condition; deleting it therefore gives a true ambient neighborhood with no remote source sheet.

The output is stronger than a tangent-plane or displayed-family claim. For the final chart `d`, on its **entire** source:

```
d p = f x ↔ (p.2 = 0 ∧ x = a p.1) ∨ (p.1 = 0 ∧ x = b p.2)
d p ∈ range f ↔ p.1 = 0 ∨ p.2 = 0
```

Thus this directly supplies the double-point entry required by `NormalImmersionComplement`'s whole-image atlas, with `crossing=true`. The same representative formula recovers each actual source parameter. The finite central-fiber condition and coordinate differential transversality still have to be derived from a chosen definition of a normal-crossing immersion; no complete normal atlas or fundamental-group conclusion is assumed here. The ordinary one-preimage regular chart is not asserted in this source.

## Verification

`verify.py` freshly builds the entire source with official Lean 4.35.0 into its own `objects/` and queries all **5** public declarations. Both source compilation and axiom queries pass; the whole-source log is empty, all axioms are among `propext`, `Classical.choice`, and `Quot.sound`, and the source hash is fixed. `verification.json` and `source-freeze.json` record this author-level scope. No independent peer or full recursive dependency-hash gate is claimed. Only Mathlib modules are imported; no canonical or frozen research source was edited.

## Whole regular charts and differential complement consumer

`WholeRegularChart.exists_whole_regular_chart` constructs the complementary derivative direction by finite-dimensional linear algebra, applies the actual sum-map inverse function theorem, and removes the closed image of every remote source point. Its full representative formula is `d p = f x ↔ p.2 = 0 ∧ x = a p.1` on the entire chart source.

`DifferentialNormalComplement` packages only actual coordinate differentials and central-fiber data. Its `whole_normal_atlas` derives the regular/double whole-image chart entries and its complement theorem genuinely consumes the complement-meridian proofs. These are source/ambient coordinate hypotheses, not a desired normal form or a fundamental-group conclusion.

## Transverse geometric-dual seed

`TransverseDualSeed.good_of_transverse_dual` needs only an actual local source chart on each surface, a common ambient chart, C¹ coordinate branches with bijective derivative coproduct, the original surface's unique central preimage, and the dual sphere's unique whole intersection with the original surface. It applies the proved whole double chart to the disjoint sum of the original source and the dual sphere. The full source-representative formula distinguishes the two summands. An actual small closed disk in the dual then gives the exact normal disk patch and local-nullity seed; neither that patch nor a whole normal chart is an input. The dual is allowed to be singular away from this local coordinate neighborhood.

`TransverseDualSeed.complement_bijective_of_transverse_dual` combines this seed with a proper map's regular/double differential data outside/at a finite exceptional source set. For a connected boundaryless source modeled on ℂ and a connected locally path-connected Hausdorff ambient space, it proves bijectivity of the actual complement-inclusion map on π₁ at every complement basepoint. The designated dual intersection must be a regular source point. This does not construct a geometric dual from an algebraic dual, and does not assert arbitrary proper-boundary collar compatibility.

`verify_transverse.py` freshly compiled all four complete sources into `objects_transverse/` and checked all **15** public declarations with official Lean 4.35.0. Every whole-source log is empty, all queried axioms belong to the standard three, and all four source hashes are unchanged. Final author evidence is `verification-transverse.json` and `source-freeze-transverse.json`; previous source-freeze and verification files are preserved. This is an author source/axiom check, not an independent peer or full recursive dependency-hash audit.
