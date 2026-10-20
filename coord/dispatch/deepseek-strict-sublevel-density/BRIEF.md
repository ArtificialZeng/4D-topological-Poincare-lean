# DS117: density of the actual strict regular sublevel

Prove the native and original-R theorem types in TASK_STATEMENT.lean.txt. Its Prop definitions are specifications only; they are not proofs or allowed new assumptions. Suggested one mathematical module `ActualStrictSublevelDensity.lean` plus all-owned Audit, namespace `Poincare4D.StrictSublevelDensity`. Required exports are `closed_sublevel_eq_closure_strict_of_actual_regular_band` and `original_closed_sublevel_eq_closure_strict`.

The native input telescope is EXACTLY the root's `exists_actual_regular_tail_push`: same original g/f0/f1, native smoothness, compact sublevels, both baseline equalities, a<b, and all THREE ambient/bottom/top noncriticality conditions on the CLOSED band [a,b]. Prove in the SAME original capped cylinder:

    {x | g x <= a} = closure {x | g x < a}.

Then specialize with R alone at a=R.inputs.level n and b=R.inputs.buffer n. The conclusion concerns the sublevel at level n; buffer n is the upper regular-band endpoint. No field, flow, density, interior, submersion, component, SC or target-map certificate may be a public input. Do not replace the original physical-boundary topology by a boundaryless manifold or an arbitrary model.

## Environment/imports: use the existing ORIGINAL wrapper environment

Inherit `codex/research/git_codex/actual_regular_tail_instant_push/original_environment.json`, prepending only your own objects. `TASK_STATEMENT.lean.txt` imports `OriginalRegularTailPush` and the exact ODE/slope modules. The root's shorter `environment.json` is sufficient for native-only source but lacks the OriginalCountableMorseDecomposition prefix required by the original-R import. Do not search/rebuild that module: use `original_environment.json` (the successful root wrapper receipt is OriginalRegularTailPush-002).

Exact source references (read only the indicated API if necessary):

- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_regular_tail_instant_push/ActualRegularTailPush.lean`, factory block beginning line 42; reuse its three calls below.
- Its `OriginalRegularTailPush.lean` gives the exact R specialization telescope.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Analysis/ODE/Flow/IntegralCurveTransport.lean`, `DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve` at the start.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_joint_handles/resume-006/NativeCompleteFlowContinuity.lean`, `Poincare4D.NativeRegularSlabProduct.exists_continuous_native_complete_family`.

## Actual field/flow route

Use the same opens/namespaces/instances as the root factory. The following are existing APIs, not desired inputs:

```lean
obtain ⟨V,hV,hcompact,hrate,hbounds,htangent,_⟩ :=
  exists_actual_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
    a b hreg hBreg hTreg
have hfamily := exists_capped_complete_solution_family U V hV htangent hcompact
obtain ⟨Φ,hzero,hcurve,_hadd,hcont,hends,_hstationary⟩ :=
  exists_continuous_native_complete_family U V hcompact hfamily
```

The fully qualified names were checked under official435:

- `Poincare4D.ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field`;
- `Poincare4D.NativeBoundaryFlow.exists_capped_complete_solution_family`;
- `Poincare4D.NativeRegularSlabProduct.exists_continuous_native_complete_family`.

The first internally constructs the compact smooth field, rate, bounds and `TangentToEnds`. The second constructs actual complete integral curves of that SAME field. The third provides Φ, hzero, hcurve and actual joint continuity `Continuous (fun q : R × W => Φ q.2 q.1)`, as well as both physical-end laws. Preserve these real boundary-tangency hypotheses; ambient noncriticality alone would not justify a curve that stays in the original space at a physical boundary.

For density use POSITIVE time of the negative-height-rate field. The root InstantTailPush instead uses nonpositive time to push a closed upper tail UP; its deformation alone is not the desired downward approximating curve.

## Short proof route and exact derivative API

1. The closed sublevel is closed because g is continuous. Thus closure(strict sublevel) is contained in it by `closure_minimal` and lt->le.
2. For x with g x<a, use `subset_closure`. For x with g x=a, set gamma(t)=Φ x t; hzero gives gamma(0)=x.
3. Use ONLY the derivative at time ZERO:

```lean
have hd := DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve
  g hg V (hcurve x) 0
```

Its exact output is `HasDerivAt (g ∘ gamma) ((mfderiv nativeModel I_R g (gamma 0)) (V (gamma 0))) 0`. Rewrite hzero and the ACTUAL hrate at x (g x=a puts x in [a,b]) to obtain derivative -1. Keep the real `NormedSpace.fromTangentSpace` scalar identification if it appears in hrate; follow the source's `simpa using!` treatment of that identification. Do NOT use `hasDerivAt_f_comp_integralCurve` with a fabricated GLOBAL rate -1: the compact field only has rate -1 on the regular band.
4. A negative derivative at 0 gives `eventually (g(gamma t)<g(gamma 0))` in `nhdsWithin 0 (Ioi 0)`. This needs no claim that gamma stays in [a,b] after time 0. In fact it immediately leaves that band through its LOWER edge, so do not apply a slab-rate equality whose endpoint/stay hypotheses would forbid that.
5. hcont gives continuity of gamma by composing with `t ↦ (t,x)`. Restrict its zero-time limit to `nhdsWithin 0 (Ioi 0)` using `nhdsWithin_le_nhds`, rewrite hzero, and combine with eventual strict sublevel membership via `mem_closure_of_tendsto`. This filter on R is nontrivial. Conclude x is in the ambient closure, then finish set extensionality.

The following pure scalar auxiliary was ACTUALLY checked in a read-only official435 stdin probe (exit 0), together with the three factory signatures and the actual ODE derivative API. It is an API guide, not the requested native proof:

```lean
example (f : ℝ→ℝ) (hd : HasDerivAt f (-1) 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f t<f 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,t⁻¹*(f t-f 0)<0 := by
    simpa only [zero_add,smul_eq_mul] using
      hd.tendsto_slope_zero_right.eventually_lt_const
        (show (-1 : ℝ)<0 by norm_num)
  filter_upwards [he,eventually_mem_nhdsWithin] with t hn (ht : 0<t)
  have hm := mul_neg_of_pos_of_neg ht hn
  rw [←mul_assoc,mul_inv_cancel₀ (ne_of_gt ht),one_mul] at hm
  exact sub_neg.mp hm
```

Relevant exact APIs: `HasDerivAt.tendsto_slope_zero_right`, `Filter.Tendsto.eventually_lt_const`, `eventually_mem_nhdsWithin`, `mem_closure_of_tendsto`, `closure_minimal`, `isClosed_le`, `ContinuousAt.tendsto`, and `nhdsWithin_le_nhds`. The closure API takes `(hf : Tendsto f filter (nhds x))` then eventual membership, under `[filter.NeBot]`.

## Original-R consumer and scope

Instantiate the proved native theorem with `R.function`, `R.bottom_function`, `R.top_function`, `R.data.smooth`, `R.data.sublevels`, `R.bottom_baseline`, `R.top_baseline`, `R.inputs.level n`, `R.inputs.buffer n`, `R.inputs.lower n`, `R.inputs.regular n`, `R.inputs.bottom_regular n`, and `R.inputs.top_regular n`, exactly as the existing original regular-tail wrapper does. The output must retain the same R.function and original stage level. No extra density premise is allowed. Compactness of the closed sublevel is already R.data.sublevels; this new density prevents treating an empty-interior boundary face as a filled compact deletion.

No root producer/source edits, dependency rebuild, boundaryless shortcut, general submersion claim, closed-tail cleanup completion or Poincare claim. Begin the actual proof from this bounded packet; do not perform another repository/API census. Deliver source-bound actual official435 math plus all-owned standard3/safety Audit receipts. This packet implements no target theorem.
