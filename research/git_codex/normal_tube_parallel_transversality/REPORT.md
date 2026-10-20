# CX-NORMAL-TUBE-PARALLEL-TRANSVERSALITY — author result

Status: **AUTHOR_KERNEL_AND_ALL_OWNED_PASS**. This author report does not
stand for an independent mathematical semantic acceptance.

## Real terminal

Namespace `Poincare4D.NormalTubeParallelTransversality`.
Entry `ActualBandParallelSlices`; generic entry `TransverseParallelSlices`.

```lean
-- X is the actual T2 four-dimensional halfspace C∞ manifold.
(T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
(f : CellBoundary 3 → X)
(hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
(hr : 0 < r) (hε : 0 < ε)
⊢ ∃a : NormalBall r, ‖a.val‖ < ε ∧
    ∀u v (h : normalSlice O T a u = f v),
      MeetTransverseAt (normalSlice O T a) f u v h
```

This is `exists_small_transverse_parallel_slice`. The actual new map is
literally `u ↦ (T (a,u)).val` on the ENTIRE old original S2. It is a parallel
slice of the SAME genuine input tube, not a desired transverse map assumed
by the caller. The point equality explicitly synchronizes the two actual
tangent fibers, as in the frozen finite-intersections definition.

There is no caller-supplied regular normal value, transversality, paired rank,
invertible normal reading, desired new frame, or finite intersection set.
The actual T is genuine geometry supplied by the previously verified tube
producer. Source f is the original unmodified smooth sphere map.

`exists_small_finite_transverse_parallel_slice` additionally consumes the
original f's existing actual `ContinuousNormalFrame f`, constructs the new
slice's true smoothness/closed embedding/normal frame internally, and proves
both literal parameter meetings and literal point intersection finite.

## Actual original-D/B specialization

`exists_actual_band_transverse_belt_slice` supplies the input tube internally
as the already proved `bandBeltTube D₂ h₂ B t ht`, and f internally as the
unchanged `bandAttachingSphere D₃ h₃ B t ht`. Its original attaching frame is
also supplied internally. It uses exactly the same actual original D₂/D₃,
the same produced regular band family B, and the same canonical actual
`FullLevel U g t` atlas. It produces one arbitrary-small normal coordinate
and the true transverse/finite-meeting conclusions.

The actual new map is `actualBandParallelBeltSphere ... a`. The proved exact
point formula is

```lean
actualBandParallelBeltSphere D₂ h₂ B t ht a u =
  B.maps _ h₂ t ht (beltTubeMap D₂ (a,u))
```

At normal zero, `actualBandParallelBeltSphere_zero` proves equality of the
ENTIRE map with the OLD original transported belt sphere. For general a this
is honestly a new parallel sphere; it is not falsely identified with the old
zero section. Existing regular-band membership and B remain explicit geometry
inputs; this theorem does not by itself construct a global ordered middle
level or arbitrary common band for all original handles.

## Proof bodies and exact dependency chain

1. `TubeNormalReading`: Ω is exactly the original open preimage f⁻¹O.
   The actual lift to O and N(v)=(T.symm⟨f v,_⟩).1.val are proved C∞ using
   the actual T inverse, product projection and true open-ball inclusion.
2. `CompactNormalReadingCore`: for δ<r, the complete old S2 times the closed
   normal δ-ball is genuinely compact inside the old normal product. Its
   image under the actual whole tube is compact and closed in T2 X.
   The image under Ω's actual inclusion of `{v | ‖N(v)‖≤δ}` is proved
   EXACTLY the inverse image of this compact tube core by original f.
   Therefore that normal-reading core is compact IN Ω. Ω itself is not
   assumed compact. The new parallel slice's actual closed embedding is also
   proved from its genuine product/diffeomorphism injectivity and compact S2.
3. `SmallNormalRegularValues`: set δ=r/2 and use the existing genuine generic
   `ContMDiff.sard_of_isCompact` on this real compact core. Its bad normal
   values have Haar volume zero in actual E2. A positive ball of radius
   min(ε,δ) supplies ONE value a outside that bad set. Every point of Ω
   with N(v)=a lies in the core, so this SAME value is genuinely regular at
   EVERY relevant point of Ω. There is no chart-by-chart incompatible choice
   and no assumed regular-value certificate.
4. `ParallelSliceDifferentials`: actual dT followed by actual open-inclusion
   derivative supplies a genuine continuous linear equivalence at every
   (a,u). The literal parallel slice derivative is dT(0,v), and is injective.
5. `ParallelSliceNormalFrame`: the actual normal quotient is by the literal
   new sphere derivative range. Real quotient isomorphism to E2, explicit
   dT(e_i,0) representatives, genuine quotient basis and actual tangent-bundle
   continuity are proved. This constructs the new `parallelSliceFrame`.
   Sections are certified CONTINUOUS; no C∞-section or full quotient-bundle
   trivialization claim is made.
6. `NormalReadingDifferentials`: the true reading chain rule retains the
   genuine normal-ball inclusion derivative and its actual chart Jacobian.
   Sard regularity implies surjectivity of the actual first normal projection
   of the original f derivative, represented in the real source/product
   chart Jacobians. No arbitrary tangent-space topology or normal identity
   is assumed. A local explicit tangent-space topology instance is inferred
   from the actual normal-ball chart, not declared axiomatically.
7. `NormalCoordinateChainRule` and `TubeMeetingChainRule`: the literal meeting
   identifies the ENTIRE old product point with (a,u). Chain rule uses both
   the actual source Ω→S2 inclusion derivative AND equality-certified source
   PRODUCT tangent transport, as well as equality-certified target physical
   tangent transport. The coordinate expressions are obtained from actual
   preferred chart Jacobians at the same points. An equality-certified fiber
   transport's model representative is reduced only with its actual equality
   supplied. No unrelated physical fibers are identified by a chosen model.
8. **External DeepSeek DS091** supplies the real pure linear lemma
   `surjective_fst_comp_iff_isCompl_inr_range`: for B:E→L(E×F), E finite,
   surjectivity of fst∘B iff the actual inr range complements B.range.
   No injective-B, desired rank, or complement premise is added.
9. `TransverseParallelSlices`: map this proved complement through the genuine
   coordinate tube derivative; the actual source inclusion is an equivalence,
   so it preserves the original f derivative range. Reflect through the real
   common target-chart Jacobian. The result is EXACTLY `MeetTransverseAt`,
   with the actual original derivative and actual equality-based fiber cast.
10. Construct the real slice frame, and consume the already proved actual
    IFT/compact finite-intersections theorem. `ActualBandParallelSlices`
    supplies the concrete existing original D/B tube and original f frame.

## Compiler and ownership evidence

Ten mathematical modules + Audit actually compile in official Lean 4.35.0,
exit 0, zero warnings, with final matching-source receipts and source SHA256s
in `verification.json`. All **88 newly owned Codex declarations**, including
private/generated constants, use at most `propext`, `Classical.choice`,
`Quot.sound`, and reject unsafe/partial/implementedBy/owned axioms.

The **one external DeepSeek DS091 declaration** is separately audited and NOT
counted as Codex-owned. Its frozen proof commit is
`b64a1f459ca4852c3581aefb8b2e3ccf4f109b49` on agent/deepseek-4, module
`NormalProjectionComplement`. The original DeepSeek mathematical bytes were
unchanged; root recovered actual compilation/receipt/host Git after the tool
step limit. This is retained as external DeepSeek mathematical provenance.

The prior finite-intersection chain is dependency
`69c6db22f6f603a90f2a98a233f0980ba4a39bb4`, with its earlier separately
credited DS089 dependency. Those old declarations are not new progress here.
The reference Sard objects were reused unchanged, not rebuilt or credited as
new mathematics. A tiny development-check `.txt` is not a production Lean
source and is not staged as a theorem.

## Explicit limitations

- This is one original tube slice against ONE original sphere map. It is not
  an unconditional global finite-family general-position theorem.
- It does not prove a compactly supported ambient isotopy/diffeomorphism,
  handle-attachment invariance, or simultaneous protection of other transported
  sphere families. The new slice is explicitly distinguished from the old one.
- It is not general position of the full gradient-flow trajectory system,
  not a trajectory-invariant cutoff, and not critical-value swapping.
- No oriented signs, algebraic intersection pairing, dual spheres, Whitney
  boundary framing extension, Whitney disk/move, working-group assertion,
  Casson/DET, 2/3 cancellation, proper product or Poincaré conclusion.
- No global Boundaryless X or W. Only the genuine original S2/open-subset
  source has a boundaryless Euclidean model in the Sard argument.
