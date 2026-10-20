# DS122 finite components of a proper closed subset

DeepSeek proved the requested literal finiteness theorem in
`Poincare4D.FiniteClosedComponents`:

```lean
theorem finite_connectedComponents {S : Set X} (hS : IsClosed S)
    (hproper : S ≠ Set.univ) (hopen : ∀ x : S, IsOpen (connectedComponent x))
    [Finite (ConnectedComponents (frontier S))] :
    Finite (ConnectedComponents S)
```

The `#check` in `source/Audit.lean` confirms the exact binder order and type:
`IsClosed S → S ≠ Set.univ → (∀ x : ↑S, IsOpen (connectedComponent x)) →
[Finite (ConnectedComponents ↑(frontier S))] → Finite (ConnectedComponents ↑S)`.
There is no `LocalConnectedSpace S` hypothesis, no supplied surjection or
frontier witness, and no `S = Set.univ` or actual-`R` application.

## Proof route

1. `frontier S ⊆ S` is obtained from `frontier_subset_closure` and
   `hS.closure_eq`, giving the actual inclusion `i : frontier S → S`.  It is
   continuous by `Continuous.subtype_mk continuous_subtype_val`.
2. The quotient map `f : ConnectedComponents (frontier S) →
   ConnectedComponents S` is built by `Quotient.lift` of
   `ConnectedComponents.mk ∘ i`.  For two frontier points in the same
   connected component, continuity of `i` and
   `Continuous.image_connectedComponent_subset` put their images in the same
   intrinsic component; `ConnectedComponents.coe_eq_coe'.mpr` gives the
   required quotient equality.  No `ConnectedComponents.map` API is assumed.
3. Surjectivity is produced, not assumed.  Given `q = mk x` for `x : S`
   (using `ConnectedComponents.surjective_coe`), DS121's
   `closed_component_meets_frontier` supplies `y ∈ connectedComponentIn S x ∩
   frontier S`.  Then `y ∈ S`; `connectedComponentIn_eq_image` writes the
   ambient intrinsic component as the image of the intrinsic component of
   `x`; and `Subtype.ext` identifies `i ⟨y, hyfront⟩` with `⟨y, hyS⟩`.
   Hence `f (mk ⟨y, hyfront⟩) = mk x`.
4. `Finite.of_surjective f hsurj` transports the given finiteness of the
   frontier component set to `ConnectedComponents S`.

DS121 is consumed from its compiled object; its source was not copied into
this task or recompiled.

## Build and audit receipts

- Primary mathematics receipt: `build/FiniteClosedComponents-002.json`,
  exit code `0`, source SHA-256
  `18515243cdd13dae21475b715f8fe365f9e7af6cda6dce3a53e65ee55cdd2295`,
  stable before/after, olean SHA-256
  `8f1d605e8328344b6d609ce6d959adb51d52de303fe5af0851910d07d48fdce0`,
  log SHA-256
  `2bf8653ba5f8f1f63e977d818ab73531d3ffe350e5fa97a862f5237ee74ce436`.
- The first math attempt (`FiniteClosedComponents-001`) failed at the two
  `frontier_subset_closure ... ▸ ...` sites with invalid `▸` motive errors.
  The fixed proof introduces the inclusion `hf_sub` explicitly and compiled
  on attempt 002.  Both the failed and successful receipts/logs are retained;
  the primary successful receipt is 002 and it is source-bound to the final
  source hash above.
- All-owned transitive axiom audit: `build/Audit-001.json`, exit code `0`.
  One owned declaration, `finite_connectedComponents`, depends only on
  `[propext, Classical.choice, Quot.sound]`; no owned axiom,
  `sorry`/`admit`, unsafe, partial, or `implementedBy` declaration was found.

## Scope, nonvacuity, and next step

Only `research/git_deepseek/DS-122-finite-closed-components/` was written.
No dependency rebuild or download was performed: the tested DS121
`environment.json` is copied with this task's own `objects` directory
prepended (the copied path already begins with DS121's `objects`).  No root
mathematical source or other task/source directory was edited.  No Git commit
was made; Git remains for the guarded host.  No parallel or model subprocess
was run.

The statement is nonvacuous: for example, `X = ℝ` and `S = (-∞, 0] ∪ {1}` is
proper closed; its intrinsic components are `(-∞, 0]` and `{1}`, both open in
`S`, and `frontier S = {0, 1}` has finitely many components.  The formal
source does not formalize that example.

Next step: the root consumer instantiates `finite_connectedComponents` with
the original closed tail set `S`, its intrinsic open components, and the
DS119/120 actual-frontier finiteness facts.  This closes only the finite
component count of the retained closed tail; it is not a handle exchange,
Whitney/DET step, proper product, or original Poincare theorem.
