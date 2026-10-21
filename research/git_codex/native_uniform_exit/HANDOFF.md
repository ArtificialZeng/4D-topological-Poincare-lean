# Actual native uniform exit

Official435 main001 and unique Audit001 both PASS on the first attempt. One math module/188 lines; ALL7 owned/std3, three public full types and axiom sets, four private declarations. One harmless private unused-IsManifold lint is retained without another compile. No source changed after main001.

## Exact completed consumer-facing theorem

In the original actual CappedCylinder W, fiveModel, original g and the SAME real D/F:

```lean
theorem exists_uniform_exit (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hrm : 8*ε < D.rm r hr ^ 2)
    {O : Set (CappedCylinder (U:Set P))} (hO : IsOpen O)
    (hSO : F.leftSphere r hr ε (g r-ε) ⊆ O) :
    ∃ ρ > 0, ∀ y : Fin 5 → ℝ, morseNorm 5 y < ρ →
      negPart (D.chart r hr).hk y ≠ 0 →
      ∃ t, 0 ≤ t ∧ F.flow t ((D.chart r hr).χ y) ∈ O ∧
        g (F.flow t ((D.chart r hr).χ y)) = g r-ε
```

Uniform means one common INITIAL NEIGHBORHOOD RADIUS. Exit times are individual, not a uniformly bounded time for all points near the stable slice. No desired exit/tube/certificate, SC/Boundaryless instance, changed field/flow, or new terminal classification is supplied.

## Actual endpoint geometry, not an assumed tube

The public `exists_exit_mem_leftTube` first invokes the existing native `F.exists_exit_desc`, retaining its whole controlled coordinate trajectory and its exact exit value g q-epsilon. Because the whole trajectory remains in the original rm model region, `F.hasDerivAt_symm_flow_Icc` supplies the TRUE native coordinate ODE on that trajectory. The already loaded pure-model `ModelField.normSq_negPart_mul_posPart_const` then proves equality of negNorm²*posNorm² at the actual start/end coordinates. The normal-form identity supplies the actual endpoint layer, and together they prove membership in the ORIGINAL leftTube. Only an INITIAL coordinate-product bound is an input to this helper; no endpoint membership is an input.

For the uniform theorem that initial product bound is internally produced. At tube width w, choose delta=w²/sqrt(8epsilon). Initial morseNorm²<2epsilon implies posNorm²≤2epsilon, and negNorm<delta gives `4*negNorm²*posNorm²≤w⁴`. Thus the actual exit endpoint lies in the thin original leftTube. The actual zero-width leftTube equals a subset of the real left sphere. Existing `F.exists_leftThick_subset` supplies a positive width whose true compact thick tube lies in the prescribed open set O. At the original self level g r-epsilon, the native flow time is zero, so this actual leftThick is exactly the original chart image of leftTube. No old/new boundary homeomorphism or product-cobordism claim is involved.

The final small-ball radius is min(delta,sqrt(2epsilon)). It simultaneously gives the required initial product bound and chart/model validity; every initial point with nonzero negative part has a real nonnegative-time exit into O on the exact original level. Both actual physical ends remain those of the same F supplied by the native flow constructor.

## Exact next Bridge consumption

Reference Cancellation/Setup/Bridge.lean IsClassFun.extend: define the actual open set O where the newly extended class function is locally equal to its intended value v. The previous-height classifier and real leftSphere_terminal provide that O contains the actual left sphere. The current `F.exists_uniform_exit` gives a small ball where every NON-stable coordinate point has an actual exit into O. Real flow-invariance of the constructed class function transports its value back to the initial point.

For stable coordinates (negPart=0), membership in the actual captured set gives the intended class value directly. General captured_eventually_small then moves EACH actual captured point into this small constant-class ball, and continuity of the SAME actual F.flow T pulls the open constant-class neighborhood back. That latter captured-shrinking theorem is a separate independent root/DS task, fully specified in DS_STABLE_SLICE_SPEC.md. It is NOT implemented or imported here, and the already proved index-zero attraction is NOT substituted for arbitrary-index captured shrinking.

## Frozen provenance and scope

Direct dependencies were recorded before math source implementation in DIRECT_DEPENDENCIES.json and compared to fixed Git blobs: NativeModelFlowExits `ff37ddebe2440f0f11897ca7529f34c79ab7acb8`; NativeThickFlowRegions `4852636ff04237b0797f7ca9b058712eaa1f99bf`. Existing compiled official435 objects are reused. The inherited environment is terminal package `f36309cd911f2b0d21e12b3fd5b6855eb1fe2f5d`; terminal/bottom/basin are not redefined or reproved by this module.

This package proves actual uniform exit geometry only. General captured shrinking, actual classifier extension/armsAgree, a real index-one bridge, isolation, cancellation, strip connectivity, working-level SC, relative0/1 elimination, and the full Freedman/Casson/DET/Whitney/2–3 work remain OPEN. No integration-L2 or global percentage change is claimed. Root owns Git/integration; no other scope was edited.
