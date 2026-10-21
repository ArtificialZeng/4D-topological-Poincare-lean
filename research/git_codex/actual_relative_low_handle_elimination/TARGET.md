# Actual relative low-handle elimination: first native geometric input

Status: the local geometric producer passed official Lean 4.35 main003, and all 16 owned declarations passed the sole successful audit002. This scope does not assert a completed 0/1 elimination, connected working cut, or simply connected working cut.

## Same-original consumer and exact inputs

Let `R′` be the literal SAME-W realization returned by `OriginalSlabOrderedRealization.exists_original_slab_ordered_realization` (fixed author commit `41478c13e633e020f05e23921c32e1b86ea420ad`). Put `W := CappedCylinder (U : Set P)` and `g := R′.function`. Its sorted regular `FullLevel U g t` is compact and smooth with its real physical boundary, and the altered function retains all old critical points/indices. In particular sorting has NOT removed indices 0 or 1.

The directly reusable dynamics supplier is `NativeRelativeCriticalSwap.exists_original_relative_gradient_flow`, in `native_relative_critical_swap/NativeRelativeGradientFlow.lean:66`, with the original `R′.data`, actual regular endpoints, and physical-end noncriticality on the WHOLE closed window. It outputs the real finite critical set, `D : GradientLikeStrip fiveModel g a b crit`, `F : RelativeGradientFlow D`, and original normal-chart images in native interior. `F` has actual integral curves, smooth joint flow, flow composition/inverses, and preservation of BOTH actual physical ends. These outputs are already proved; they are not new assumptions invented to bypass the gap. Gradient/flow initial producer fixed author commit is `bb3bbbfac392f32aabcfef9e6622dc47235b5e3f`; native confinement/general-position source package is `ff37ddebe2440f0f11897ca7529f34c79ab7acb8`.

The high-window level-resident producer at `96d561ec2b63dae96578d261cb3cc759745f8bd6` can supply genuine lower-level nonemptiness when the actual window lies above the specified original physical basepoint. It does NOT supply connectedness of the entire closed strip, connectedness of the lower level, or their π1 groups.

The first reference cancellation consumer is `LowHandles.exists_cancel_index_zero_step` (line 13), which invokes `exists_bridge`, then `exists_isolated_pair`, then `exists_cancel_pair_strip`. Index-one partner/trade in `Handle/IndexOne.lean:14,33` is subsequent: it additionally needs no extremal critical indices, SC of the ACTUAL closed strip and connectedness of the ACTUAL lower level. Those remain OPEN, and ambient W SC cannot substitute for them.

## Exact reference bridge obligation

The reference context before this theorem contains `[IsManifold I ∞ M] [T2Space M] [I.Boundaryless]` and `D : GradientLikeStrip I f a b crit`.

```lean
theorem exists_bridge (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {ε r' : ℝ} (hε : 0 < ε)
    (hεr : ∀ p hp, (D.chart p hp).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm p hp ^ 2)
    (hr' : 0 < r') (hidx : ∀ p hp q hq, (D.chart p hp).k < (D.chart q hq).k → f p < f q)
    (harm : ∀ p hp q hq, (D.chart p hp).k = 1 → (D.chart q hq).k = 1 → f p < f q →
      ∀ x ∈ (D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε, ∀ t, 0 ≤ t →
        D.flow t x ∉ (D.chart p hp).χ '' {y | morseNorm n y < r'})
    (hinj : InjOn f (crit : Set M)) (hconn : ConnectedSpace (f ⁻¹' Icc a b))
    (ha : (f ⁻¹' {a}).Nonempty) {p₀ : M} (hp₀ : p₀ ∈ crit) (hk₀ : (D.chart p₀ hp₀).k = 0) :
    ∃ p q hp hq, goodPair D ε p q hp hq
```

`goodPair D ε p q hp hq` expands to index(p)=0 and an actual index(q)=1 pair of arms, exactly one of which lies in p's forward basin. The basin is an actual finite-time entry into p's normal model ball. This is a geometric condition on the real vector-field trajectories, not algebraic incidence or an abstract pair certificate.

The real Boundaryless dependency is present at `Bridge.lean:127`: its `bottom`, `basin`, `captured`, and `goodPair` use the reference `D.flow`. The terminal existence/uniqueness package for this accessor requires `I.Boundaryless`. The bridge proof then calls terminal classification and a locally constant component classifier. `Isolate.lean:2179` and `CancelPair.lean:33` continue to use that accessor and boundaryless cancellation geometry. `fiveModel` retains the literal physical ends and cannot receive a false Boundaryless instance. Restricting to open native interior would lose compactness of the original entire Morse strip and is not used.

A future native bridge must prove the same expanded conclusion using the already produced `F.flow` and `F.indexZeroBasin`, preserving all actual W/end parameters. Real strip connectedness and real lower-level nonemptiness may be explicit future inputs, but the desired bridge/cancellingPair may not be an input.

## New concrete geometric producer

`source/NativeIndexZeroBasinTube.lean` works directly on original `CappedCylinder`, actual `fiveModel`, actual `D` and its proved physical-end-preserving `F`. Its terminal statement is:

```lean
theorem exists_index_zero_basin_tube
    (hint : ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hk : (D.chart p hp).k = 0)
    {x : CappedCylinder (U:Set P)} {T : ℝ} (hT : 0 ≤ T)
    (hentry : F.flow T x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) :
    ∃ O K : Set (CappedCylinder (U:Set P)),
      IsOpen O ∧ x ∈ O ∧ IsCompact K ∧ K ⊆ nativeModel.interior _ ∧ O ⊆ K ∧
      (∀ y ∈ O, ∀ t, 0 ≤ t → F.flow t y ∈ K) ∧
      ∀ ρ > 0, ∃ S, 0 ≤ S ∧ ∀ y ∈ O, ∀ t, S ≤ t →
        F.flow t y ∈ (D.chart p hp).χ '' {z | morseNorm 5 z < ρ}
```

The input is just ONE actual nonnegative-time entry of x into the original index-zero normal ball, together with the already available chart-interior output. No all-positive-time bound, attraction, successful bridge, cancelling pair, trace, or desired SC certificate is assumed.

Internally choose an intermediate radius r with `morseNorm z < r < D.rm p hp`. The open set O is the inverse image of the open r model ball under the actual entry-time flow. The compact set K is the image of `[-T,0] × (χ '' {w | morseNorm w ≤ r})` under the actual joint flow. Thus K includes the finite entry trajectories and the entire closed trapping ball. Every later positive-time trajectory remains in that ball by the actual index-zero model ODE. Each point of K is in the original native interior by `F.flow_interior_iff` and the original chart-interior supplier, hence K is disjoint from both physical ends.

The added uniform-attraction theorem is stronger than prior confinement: for ALL initial points of the closed r model ball, one common time works for each target radius ρ>0. Set `θ=(r²+r₀²)⁻¹`; the model ODE proves `morseNorm(z(t))²*(1+2θt) ≤ morseNorm(z(0))²`. A sufficient time is `r²/(2θρ²)`. Combined with the entry time, this proves uniform attraction for the WHOLE returned O. The private scalar calculation follows DG `Strip/Terminal.lean:22`; that pure-model proof is included locally because the inherited bank has no compiled Terminal object. No reference module or library was rebuilt.

`isOpen_indexZeroBasin` and `flow_mem_indexZeroBasin_iff` expose the natural open/invariant basin interface consumed by the native bridge's component-classification proof. They are not counted as a completed bridge. The substantive producer is the controlled compact tube with uniform attraction.

## Remaining real geometry

This producer supplies the robust basin side once the actual index-one arm enters it. It does not prove that such an arm exists. The earliest remaining native bridge work is terminal classification for the actual complete F and the connected-strip component argument, including separation of distinct zero-index basins and the once-entering/other-nonentering pair of actual index-one arms. The still-open isolated-pair and cancellation stages must then preserve compact support away from both physical ends. For index-one trading, the later real circle has one transverse belt-sphere intersection, freely descending actual flow tracks, and a same-level nullhomotopy before an actual compactly supported 2/3 birth; no such circle/trace is fabricated here.

## Verified primary literature locators

- [Freedman 1982, printed p.439, PDF p.83](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=83): compact five-dimensional h-cobordism proof uses low-index trading before its middle level. It explicitly cites reference [37], Milnor's book.
- [Freedman, printed pp.440–442, PDF pp.84–86](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=84): proper proof performs actual paired (5,4) 1-handle and 2-handle exchanges to improve end component and relative π1 control.
- [Freedman, printed pp.443–446, PDF pp.87–90](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=87): compact pieces with relative slabs precede the required 2/3 presentation. Our TOP shell-frontier atlas is not itself this smooth relative presentation.
- [Milnor 1965, §8, printed pp.100–106, PDF pp.105–111](https://webhomes.maths.ed.ac.uk/~v1ranick/surgery/hcobord.pdf#page=105): Theorem 8.1 and Lemma 8.3 give zero/one elimination, the once-transverse embedded circle, auxiliary 2/3 birth and the subsequent first cancellation. This is a primary text page locator, not a new theorem asserted by this scope. The older Freedman phrase “Appendix of [37]” is reported as his citation wording; the verified Milnor scan locates the relevant proof in §8.

The whole Freedman goal still requires the remaining proper controls, infinite Casson construction, DET/Whitney work and true 2/3 cancellation. This finite local input closes none of those by itself.
