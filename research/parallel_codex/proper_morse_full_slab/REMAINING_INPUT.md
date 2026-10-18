# Exact remaining original-W input after the full boundary model crossing

This report is a source-contract analysis of the published-proof formalization. It does not question the original theorem, and it does not define an unproved certificate as a completed result.

## 1. The reference really has original full-sublevel attachment

All reference paths below are inside `stable435/differential-geometry/DifferentialGeometry/Topology/Morse/`.

`Attachment/SublevelTransport.lean:1033`:

`exists_morseHandleAdjunction_diffeomorph_upperSublevel_of_morseChart hk c a data hf ha haR hRR' hcompact hunique`

actually constructs positive ε,r, a native attaching quotient and a diffeomorphism onto `SublevelSpace f (c+ε)`. It includes smoothness of the entire lower and cell branches and identity on a deeper lower sublevel. It does not require a caller-supplied global flow. The important hypotheses are:

* `[I.Boundaryless]`, sigma-compact smooth Hausdorff M;
* one actual nondegenerate Morse chart `data` at value c;
* a compact original-function band `[c-a,c+a]`;
* `hunique : ∀x, f x∈Icc(c-a)(c+a) → x=data.p ∨ ¬IsCriticalPointAt I f x`;
* numeric chart-radius bounds, and nonzero negative/positive indices for this particular entry. The zero/top entries at lines1172/1309 address the index endpoints.

Its proof first uses the actual rounded attaching quotient and then the regular family `(1-s)*(rounded-c)+s*(f-c-ε)`. Thus its final target genuinely is original f. The rounded-to-original engine is `Attachment/SublevelTransport.lean:52`; the regular-family source is `RegularLevel/Isotopy.lean:2571`.

This is different from `Attachment/ManifoldHandle.lean:2828 morse_smooth_handle_attachment`, whose whole-strip original-f unit-descent premise includes the actual critical point. The previously proved obstruction applies to that premise, not to the real SublevelTransport engine.

`RelativeHandleAttachment.lean:194 exists_morseHandleAdjunction_homeomorph_roundedSublevel_on_set` gives an actual relative attaching quotient for a selected set, but its target is explicitly the rounded function. It does not close rounded-to-original comparison on native W.

`BoundaryHandle.lean:112 exists_boundaryMorsePerturbation_with_cocore_collar_in_interior` is about an interior Morse point and cocore collar. Its section at lines13–15 already assumes a boundaryless ambient. It is not a native boundary-critical crossing theorem for W.

## 2. What the new four-source batch actually closes

The reference `CellAttachment.modelSharpUnionToUpperHomeo` in `Attachment/ModelCell.lean:6282` is an actual complete-set homeomorphism

`{quadratic≤c-ε} ∪ modelHandle  ≃ₜ  {original quadratic≤c+r²/2}`.

Its forward map is `modelAttachedUnstretch ∘ modelSharpUnionRound`. Both maps fix the negative component and multiply the positive component by strictly positive scalar functions. `BoundaryModelCrossing.lean` proves that each positive-coordinate halfspace, including its entire zero boundary, is preserved in both directions, and restricts the complete homeomorphism.

`BoundarySquareCoordinates.lean` takes the final positive coordinate s≥0 to the actual inward height `t=s²/2`, with inverse `s=√(2t)`. It proves the entire-space identity

`Q₅(squareLift(x,t)) = Q₄(x)+t`.

This is a Homeomorph, not a Diffeomorph at t=0. The final original linear-normal model is `boundaryValue hk c (x,t)=Q₄(x)+t`. Its full closed half-handle has the exact set equation

`‖pos x‖²+2t≤r²  ∧  ‖neg x‖²≤‖pos x‖²+2t+2ε`.

`BoundaryHandleAttachment.lean` proves that this entire half-handle is compact, computes its whole lower intersection as the exact c−ε level face, and actually invokes `Topology.adjunctionHomeomorphUnionImage`. `boundaryHalfHandleAttachment` therefore gives a genuine attaching quotient homeomorphism to the **entire original Q₄+t upper sublevel**. Its lower/cell formulas retain every parameter; they apply the specified crossing, and do not falsely fix the whole lower branch.

The old full `bentParameters` are read pointwise in `BentModelRead.lean`, including actual chart/time values and the complete attaching-face iff. They are contained in the specified round half-handle with ε=E/2 and radius `√(r_old²+d)`. This is **containment**, not equality: the old normal block is a disk×interval cylinder, while the reference model half-handle has round normal section. No full replacement of one marked domain by the other is asserted.

## 3. Why this cannot yet be pasted to all of actual W

The full model homeomorphism is not supported in the Morse chart. For large negative coordinate norm A, its net positive radial scale is `√((A+r²)/max(r²,A-2ε))`, generally not 1. A small chart does not contain the entire model image. Extending this map by identity outside the chart is consequently unjustified.

The reference library solves precisely that localization problem for an interior critical point by compact regular-family isotopy, not by identifying a chosen handle union with the original upper sublevel. Both the local unit-family-field producer `RegularLevel/Isotopy.lean:1703 exists_unitSpeedFamilyVectorField_on_compact` and the complete regular-family transport at line2571 require `[I.Boundaryless]`. The actual capped W fails that requirement. The standard double API `Topology/Double/SmoothAtlas.lean:13` also requires a compact ambient and an already constructed global collar/diffeomorphism, so it cannot simply be specialized to this noncompact W without further proof.

Previous native horizontal transport is critical-free on an entire end band and only proves a thin bottom collar. It neither applies across an end critical value nor controls g in its cutoff transition zone. It cannot fill this gap by itself.

## 4. Smallest concrete missing analytic producer

A suitable next proof is a **native capped regular-family isotopy**, not an assumed slab homeomorphism or supplied flow. Its raw data would be:

* the literal `W=CappedCylinder U`, with its already constructed native atlas;
* an actually smooth family F:W×ℝ→ℝ;
* ε₀>0 and compact `K={(z,s) | |F(z,s)|≤2ε₀ ∧ s∈Icc01}`;
* noncriticality of F_s at native interior points of K;
* noncriticality of the two **end restrictions** `p↦F(bottom p,s)` and `u↦F(top u,s)` at every corresponding point of K;
* a closed fixed set separated from this family strip, with matching endpoint signs, as in the existing relative theorem.

The theorem must CONSTRUCT a compactly supported native boundary-tangent family field, integrate it into actual reciprocal maps of the same W, prove both complete zero-sublevel images and deep fixed-set formulas, and prove invariance of both end faces. A final flow/whole-sublevel certificate is not an input. Native noncriticality alone is insufficient at boundary points: e.g. the actual product g=f_bottom+t is natively noncritical even when df_bottom=0.

The exact first source point to adapt is Isotopy.lean:1703, followed by the actual ODE construction in its line2571 theorem. Copying the statement without producing a tangent field and proving its invariant flow would not close this producer.

## 5. Actual finite critical data still to feed that producer

For a single boundary critical point, a constructive family can start from the existing end `morseRoundedFunction` and extend its compactly supported correction into a true product collar. Subtract the baseline constant ε first: `rounded_end - f_end - ε` vanishes outside the chosen end chart. An actual height cutoff then installs it in g+ε. The normal cutoff-transition derivative must be bounded explicitly; one can first choose a uniform collar over a fixed compact end-chart block and only then shrink the free Morse parameters so the correction amplitude times the cutoff derivative is <1/2. Near the boundary the product normal slope is exactly +1 inward, and on the transition this bound keeps it positive. Tangential boundary regularity is the existing end-model family regularity, not an assumption about the unknown final map.

This family, its compact strip, and the native/end noncriticality inequalities have **not** been formalized in the present batch. The two full ends and interior critical neighborhoods must be chosen jointly disjoint. Equal critical values across strata must be grouped into finite simultaneous blocks; common regular levels do not imply distinct critical values or the single-point `hunique` premise. The finite three-stratum sets already proved in `ActualThreeStrataHandles.lean` provide the actual starting data, but not those missing analytic inequalities or global maps.

After proving this capped-family producer and constructing its combined finite rounded family, the existing union/quotient realization plus the new complete halfspace model can supply the desired original-W upper sublevel. Until then, the complete actual W slab attachment and proper h-cobordism product remain unproved. No field with Dg(v)=−1 at an original critical point, boundaryless W instance, or rounded/original substitution is used or proposed.
