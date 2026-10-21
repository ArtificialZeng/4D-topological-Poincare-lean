# Exact whole-window obstruction and original compact-triad consumer

This is a formalization/interface gap for the original proper proof, not a claim that the standard mathematical result is open. The completed local native flow, basin, terminal, classifier and bridge statements retain their genuine proved scopes. No frozen source is changed.

## 1. Exact current field/flow producer

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap/ActualChartBackground.lean:50–56`:

```lean
theorem exists_original_chart_background (D : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (_hab : a<b)
    (ha : ∀x,g x=a → ¬IsCriticalPointAt nativeModel g x)
    (hb : ∀x,g x=b → ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P,f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U,f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (NativeChartBackground U g a b)
```

Source: same scope `NativeRelativeGradientStrip.lean:208–220`:

```lean
theorem exists_original_relative_gradient_strip
    (D₀ : OriginalMorseData U g f₀ f₁) {a b : ℝ} (hab:a<b)
    (ha : ∀x,g x=a→¬IsCriticalPointAt nativeModel g x)
    (hb : ∀x,g x=b→¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃ (crit:Finset (CappedCylinder (U:Set P)))
      (D : GradientLikeStrip fiveModel g a b crit),
      (∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x) ∧
      (∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
        nativeModel.IsInteriorPoint x) ∧
      TangentToEnds U (toNativeField D.V) ∧
      HasNativeCompleteSolutionFamily U (toNativeField D.V)
```

The actual smooth dynamics theorem `ActualNativeGradientDynamics.lean:38–61` consumes exactly these same whole-window hB/hT. At the first real consumption, `ActualChartBackground.lean:96–97` calls `exists_native_regular_background` with them. `NativeRegularBackground.lean:41–46` requires both whole Icc premises, and lines59–76 use them at the physical boundary points of the regular complement to construct the boundary-tangent local descent field. `OriginalSlabOrderedRealization.exists_original_slab_ordered_realization` also explicitly requires hB/hT across its original [a,b]. It is not an unconditional constructor on every pair of cofinal cuts.

## 2. What original cofinal cuts actually supply

`OriginalRealization.inputs` is definitionally `MorseInputs U R.function R.bottom_function R.top_function` (OriginalCountableMorseDecomposition.lean:57). In ActualCountableTower.lean:19ff, `cofinal c` supplies n with c<level n. The fields regular/bottom_regular/top_regular give regularity on the small buffer [level n,buffer n], hence at its single endpoint level n. They do NOT say that [a,level n] is free of physical boundary critical values.

This scope genuinely proves a path in the SAME actual W from any p to `top (originalTopSeed R)`, using R.simply_connected, and a finite upper bound for R'.function on its compact image. It then chooses an original cofinal regular cut above that bound. No D or upper cut is fixed in that production step. This removes the proposed path/whole-strip connectedness input only once a suitable actual field/flow for that chosen upper cut is available. It does not construct that wide-window field.

## 3. Why deleting hB/hT is not a one-line repair

For a vector field tangent to the physical bottom, the derivative of g along the field at bottom(x) equals the derivative of its actual restriction f₀ along a tangent vector in P. At an f₀-critical point this derivative is zero. The same applies to the actual top f₁. Yet the present regular-background contract requires derivative -1 on the regular complement K; all ambient critical chart balls are proved strictly inside W and cannot absorb a physical boundary critical point. If such a physical critical height lies inside [a,b], global end tangency and this strict unit descent at that point are incompatible. This is the geometric reason hB/hT occur at the exact local-field consumer. Endpoint regularity does not remove interior boundary critical heights.

This does not assert that every large chosen interval necessarily contains a boundary critical value. It records that current R/R' outputs and cofinality do not rule them out, and the existing constructor's stronger condition cannot be inferred. Likewise simple connectivity of W does not imply compactstrip connectedness or four-dimensional level SC. The cap-Euclidean origin is a concrete physical point, not a proved global minimum or automatically below each index0 critical value. Consuming its path as a lower resident still requires its unchanged physical height <=a; this comparison is not produced from cap Euclideanity or W simple connectivity. If a is chosen above that seed height it follows from the actual baseline, but compatibility with a<g p0 remains an honest selection condition.

## 4. Primary-source comparison: proper triples and compact triads

Read-only primary source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`. In this exact local text, Theorem10.3 is line3271 (printed435), while the detailed proof begins line3447 (printed440). The bounded passages read were3447–3549,3585–3602,3633–3669, also crosschecked against the already saved original PDF/excerpt in actual_relative_low_handle_elimination/literature.

Printed440–442 first choose the proper exhaustion and successively change the actual triples (Wn,Vn,V'n), using proper deformation retractions and simple connectivity at infinity. The component correction uses back-and-forth exchanges of actual (5,4)-dimensional index1 handle pairs, then relative-pi1 correction uses index2 exchanges. The proof classifies the incoming/outgoing faces asymmetrically, by combining a frontier with a physical-end piece; it does not identify this relative cobordism presentation with a globally tangent gradient of the unmodified proper exhaustion.

Printed443–445 then introduce actual relative collars/slabs and compact pieces Y between distant improved neighborhoods. Their incoming and outgoing faces include specific physical-end pieces and frontier pieces. Extra slabs produce Y+ with the needed relative connectivity; the subsequent 2/3 handle presentation is for the compact pair (Y+,∂-Y+). Vertical product sides and incoming/outgoing faces have different roles. Thus this source does not supply the missing assertion that the OLD exhaustion restrictions to both whole physical ends have no critical values across every enlarged [a,b].

## 5. Next real mathematical production node

Before treating the wide-window actual bridge as an instance, construct one actual smooth compact relative triad carrying the chosen finite path/critical data, with correctly marked incoming, outgoing and vertical faces and compatibility with the original W. Then either produce an admissible relative cobordism Morse function on that triad (regular on its vertical side; incoming/outgoing faces treated as such), or provide a boundary-Morse/half-handle interface that explicitly handles the original physical boundary critical levels. Its gradient/trace must satisfy the precise relative geometry and end preservation required by the actual 0/1 elimination consumer. A changed admissible function must have proved comparison and support data; it cannot silently replace the original g.

The present actual shell frontier/atlas is a genuine finite topological carrier, but its compatible smooth triad/rounding and relative handle trace are separate uncompleted producers. No architecture change or assertion of a ready 2/3 presentation is made here. DS172 finite uniform-radius shrink and Claude one-pair equal-index perturbation remain valid conditional local infrastructure; they do not settle this global window/triad production node.
