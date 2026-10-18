# Resume006 — actual entire original native regular-slab product

**Author-complete, frozen pending independent review.** The exact requested
regular-slab producer is closed. Full critical-level handle crossing and the
original Poincare formalization remain incomplete. Root retains route selection,
acceptance and integration. Model/effort: gpt-6-astra / ultra.

## Exact terminal consumer

`Poincare4D.NativeRegularSlabProduct.exists_actual_joint_handles_and_native_regular_slab_products`
(`ActualNativeSlabProducts.lean`) consumes the frozen resume005
`exists_actual_joint_handles_and_native_complete_dynamics h p c hc`.
It retains the SAME original h,p,c,hc,U,W,g,f₀,f₁,K,ℓ,D,R,S witnesses,
nonempty cap, contractibility/SC/SCI, proper end retractions/homotopies,
all five original controls, original boundary product formulas and the same
joint handles with their full attaching equations. No homeomorphism, global
continuity, slab-confinement or additional smoothing certificate is an input.
The original compatible puncture smoothing c/hc is still explicit.

For EVERY real a<b regular throughout [a,b] in all THREE original strata,
`HasAllNativeRegularSlabProducts U g f₀ f₁` now gives
`HasNativeRegularSlabProduct U g a b`. This keeps every existing field and
native dynamics condition on one identical V and appends
`NativeSlabProductRealization U g V a b`.

That output contains an actual complete family Φ for V and an actual
homeomorphism

```
H : ({x : W // g x = a} × {t : ℝ // t ∈ Icc a b})
      ≃ₜ {z : W // g z ∈ Icc a b}.
```

Its proved underlying formulas are

```
H(x,t)     = Φ x (a-t)
H⁻¹(z)     = (Φ z (g z-a), g z)
g(H(x,t))  = t.
```

Both inverse laws and both continuity directions are proved. Membership in
the original bottom and top is preserved separately in both directions.
The family also retains its original native integral-curve equation, identity,
flow law, support membership iff and stationarity outside support.
This is literally the ENTIRE original closed g-slab, including both level
faces, not a lower sublevel plus one handle.

## Proof chain and assumptions

1. `continuous_compact_solution_family` takes the already proved local
   full-W continuity of the complete family. A finite open cover of the EXACT
   compact support gives one positive time strip. On its open complement,
   stationarity identifies the family with projection. The flow law and a
   finite subdivision prove continuity of every time map, and translating the
   joint strip proves arbitrary-time joint continuity.
   `exists_continuous_native_complete_family` actually supplies every one of
   these hypotheses from the frozen same-V family and compact support.
   No new flow-continuity input is passed to the original consumer.
2. `native_integralCurve_slab_rate` reuses the real native-valid reference
   `f_rate_bounds_of_integralCurve`, `f_rate_bounds_of_integralCurve_back`,
   `f_eq_sub_of_integralCurve_on_strip`, and `f_add_of_integralCurve_back` from
   `Analysis/ODE/Flow/IntegralCurveTransport.lean`. These specific declarations
   require no Boundaryless assumption. The new proof FIRST derives actual
   confinement on `uIcc 0 t` from the original global -1≤dg(V)≤0, in both time
   directions. It THEN applies the original dg(V)=-1 equation on the entire
   original closed band to obtain the exact scalar rate.
3. `native_slab_product_of_complete_family` obtains that same actual Φ,
   derives its rate and constructs the literal subtype homeomorphism, not a
   product predicate supplied by a caller. The group law proves both inverse
   equations. Joint continuity and smooth g prove both continuity obligations.
   The actual end iff clauses prove the separate end conditions.
4. `has_native_regular_slab_product` destructures the frozen field/completeness
   witness and reuses the SAME V and every original condition. The terminal
   all-witness theorem applies this producer to each original regular band.

The native model remains `J=(𝓘(ℝ,Euclidean4)).prod(𝓡∂1)` with the original
`CappedBoundary.cappedChartedSpace U`. No Boundaryless W instance or replacement
atlas/manifold/field was introduced. Nonvacuity is explicit: a<b, the original
nonempty cap and original witnesses survive, and the a-level/slab are literal
original subtypes. No empty-band substitution or homeomorphism premise is used.

## Verification

Official Lean 4.35.0, arm64-apple-darwin24.6.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

Eight fresh whole-source compilations succeeded: six mathematical modules
and two auditor modules. All exit codes are 0 and all warning counts are 0.
The six mathematical compile logs are empty. An unused-section-variable
warning seen during development was removed before the final fresh gate;
development logs are not the final verification evidence.

Native `Lean.collectAxioms` and safety inspection cover every one of the 15
newly owned mathematical declarations, including 1 private and 6 internal/
generated declarations (categories overlap). Only propext, Classical.choice
and Quot.sound occur. No own axiom, sorry/admit, unsafe, partial or
implemented_by is allowed. The two compiled auditor modules are also loaded
and inspected by a native stdin reader; both export zero declarations.

Native `findOLean` checks all 7,187 actual imported loader paths against exact
source/object provenance; 7,189 source headers are resolved. Development target
objects are excluded from every fallback. The 61,441 tracked source/object/
tool/config/prior-evidence hashes are identical before and after the build.
Prior mathematical closure was reused read-only, not independently re-reviewed.
No reference or canonical source/object, earlier author evidence, toolchain or
configuration was edited. No child agent or external message/submission was used.

Evidence/reuse locations:

- `verification.json`, `verification-run.log`, `evidence/runs.json` and native
  audit logs: author gate; independent review remains pending.
- `evidence/environment.json`: exact official binary, native cwd and LEAN_PATH.
- `evidence/objects/`: fresh reusable task objects.
- `source-sha256.json` and `.txt`: exact compiled own-source hashes.
- `evidence/actual-loader-provenance.json`: every reused source/object pair,
  its actual loader path, physical object and exact hashes.
- `evidence/all-compiled-declarations-axioms.json`: exhaustive owned census.
- `evidence/compiled-artifacts-sha256.json`: compiled task object hashes.
- `evidence/hashes-before.json`, `hashes-after.json`: unchanged frozen closure.
- `final-freeze.json`: final task source/control/evidence manifest.

## Remaining work

`GAP.md` distinguishes the CLOSED regular-slab obligation from the remaining
critical-level ambient crossing/attachment maps. Regularity is required
throughout the band in all three strata, not just at its endpoints. Thus this
theorem does not declare a product across original critical levels. Joint
handles and attaching formulas still need to be connected by actual controlled
critical-level crossing maps before full handle crossing and the later original
theorem obligations can be claimed.

Latest STEERING was read at handoff. It still describes the older resume005
assignment; the current explicit user instruction and resume006/RESUME.md
assign this exact entire-slab continuation and restrict new writes to resume006.
The older acceptance note is retained as read-only information. No independent
acceptance is claimed for resume005 or this resume006 author batch.
