# Actual given-family relative microbundle homotopy lifting

The new proof body `RelativeMapHomotopyLift.lean` is frozen at SHA256 `f9fbf2d43e7fa74d559ecb4311f855a570027d0df6e350d730ff7abc99591f01`. Official Lean4.35.0 complete-source development compilation returned exit0 with an empty diagnostic log (session73608). The final five-source author fresh integration is PASS, with66 compiled constants/public14. No earlier frozen proof body was edited.

## Precise input and output

The one-parameter actual consumer is `PunctureSmoothing.Microbundle.exists_relative_map_homotopyLift`. Its inputs are:

* finite-dimensional real normed model E, Hausdorff paracompact A, and arbitrary topological representative total spaces;
* ξ over A, η over A×I, and an actual initial `F0 : BundleMapRepresentative ξ η (a↦(a,0))`;
* closed C⊂open V⊂A;
* a given local whole-family GermEquiv e from the **literal constant family of ξ|V** to η|V×I;
* exact initial compatibility: for every p in the local e.chart.source at time0, its original physical ξ-point belongs to F0.source, and e's physical η-value equals F0 at that point.

This initial compatibility is an actual representative/germ-domain condition. Mere equality at the section is insufficient and is not used. The theorem does not itself produce this given compatibility from weaker data. The source and target refer to actual pullback subtypes throughout.

The output is a real `F : BundleMapRepresentative (pullback ξ fst) η (id(A×I))` with all three controls:

1. Every z∈F.source at time0 satisfies F(z)=F0(z.physicalPoint).
2. A produced open W in the original ξ-total space contains the **entire original section**, is contained in F0.source, and has initialTotalMap(W)⊂F.source; the actual map equals F0 there. The theorem does not claim all of F0.source is contained in its initial domain.
3. A produced open U with C⊂U⊂V has, for every z∈F.source with spatial base in U and every time, its literal `localConstantFamilyPoint ξ V z` in **e.chart.source**, and F(z) equals the original given e at that point, after forgetting only the restriction's redundant base tag.

The third assertion is now the **unnormalized given-family value and its real source membership**. It is not merely e0 et-inverse or a pointwise section equation. The target η is kept unchanged. If η is the literal pullback of a target microbundle along a prescribed H, this is the same H; physical projection can be performed by the parent's separate pullback-representative bridge. That further bridge is not duplicated or assumed in this source.

## Actual proof of the normalization cancellation

The accepted normalized0 producer gives R on η with genuine domain and local formula. Pull R back along its base map and compose with the literal identity-pullback equivalence. This gives an actual identity-base representative P:η→pullbackη(time0). Controlled Milnor6.4 constructs a germ equivalence g whose actual source is contained in P.source and whose chart equals P there. Its inverse is composed with the true square pullback of F0.

For every resulting F-source point z, let w=F(z). The proof tracks g's inverse domain and proves the actual graph relation

```text
w ∈ R.source,   R(w)=F0(z.physicalPoint).
```

No compatibility property of an opaque chosen equivalence is asserted. At time0, R fixes w, giving exact initial agreement. The common original open W is then constructed by taking F0.source intersect the preimage of F.source under the continuous initialTotalMap; whole-section membership is proved using the actual section formula.

For base in U, set p to the literal restriction point of w and q=e.inverse(p). The normalized0 source controls prove p∈e.target and setTime0(q)∈e.source. Initial compatibility applied at this **actual setTime0 point** gives F0(u), where u is q's original physical ξ-point. The normalized formula and the graph relation yield F0(u)=F0(z.physicalPoint).

Both points are proved to lie in F0.source and in the same ξ-fibre, using all literal pullback membership equations. Fibre injectivity of the **same given F0** therefore gives u=z.physicalPoint. The redundant base coordinates and time are also checked, so q equals localConstantFamilyPoint(z). Actual e-inverse source membership and e's right-inverse law finally give the displayed literal source and value formula.

## Limits

The given local family and its initial compatibility are the original relative extension data, not hidden final global outputs. This proves the actual one-parameter neighbourhood-relative map extension. It still does not construct parameter-simplex horn deformation/compatible representatives, the full Kan fibration of Lees Theorem A, immersion Theorem B or open smoothing. It does not assert agreement outside the actual F.source or containment of the entire original F0.source.

## Verification

`relative-map-evidence/verification.json`: **FINAL PASS**, session30492 DONE0. All5 complete new sources were freshly rebuilt in a previously empty own-object tree, with zero diagnostics or warnings for each source. Native ownership-based census audits all66 compiled constants including private/generated, public14 split6+3+1+2+2. Every transitive axiom is in `{Classical.choice, propext, Quot.sound}`.

Actual recursive import headers include implicit Init:5076. The51774 tracked SHA256 entries are unchanged before and after. Actual loaded module paths are checked against the evidence overlay; all available selected-object loader sidecars, source/config/cache provenance, exact official compiler identity/commands, complete compile logs and the native public/all-constant inventories are retained in that directory. Normal new author objects were excluded, and all5 new objects were built fresh. Accepted canonical/native prerequisite caches were reused read only. This is author integration verification, not independent review and not a whole-library rebuild.

Frozen source order and body hashes are in `RELATIVE_MAP_SOURCE_FREEZE.json`: ConstantFamilyRaise, SupportedConstantFamilyRaise, RelativeConstantFamilyTransport, RelativeInitialTransport, RelativeMapHomotopyLift. The five-source gate also binds earlier freeze manifests; no Lean body changed during or after the gate. Existing normalized1 and normalized0 independent reviews are parent's separate evidence and are not counted here as independent acceptance of the new literal consumer.
