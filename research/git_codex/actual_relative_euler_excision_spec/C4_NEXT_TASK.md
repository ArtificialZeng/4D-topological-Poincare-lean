# Exact C4 continuation: native patch boundary index at SAME τ

Proposed exclusive NEW proof scope: `codex-4/research/git_codex/actual_native_patch_boundary_index/`.

This is a substantive local producer. Do not edit the sealed transition scope `cb7baa143a175b5b0c1daba9bb97d2cde782d780`, duplicate C1's relative smooth matching, or prove root's whole-circle ratio/excision. No actual old/new framing difference, prescribed-section transport, zero-framing, DET or cancellation is claimed.

## Frozen raw contract to compile before proof

Retain the full native X manifold/actual original A/E/W/F/N/B telescope from `TransitionTarget.lean`. The intermediate theorem inputs are:

- SAME `room : NativeRoom A E W F N B`, real τ and ε, sign sg;
- `1/4<τ`, `τ<3/4`, `flatTime τ=1/4`, `0<deriv flatTime τ`;
- actual globally smooth d, native rank and target-interiority on complexLens;
- `G : PatchDisk room τ ε sg d` (the genuine point/source/chart/derivative data, not a successful index);
- actual `e : Trivialization ℂ (π ℂ (NormalFiber d complexLens))`, `he : e.baseSet=univ`, `hlin : e.IsLinear ℝ`.

Output an actual `b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle` and `c : C(Circle,Punctured)` with:

```
∀ z, (b z).val = RectangleRadialExcision.boundaryPoint τ z
∀ z, (c z).val = nativeValue G e
  ⟨ActualTwistWholeBoundaryIndex.planeOf (b z).val, actual_membership⟩
  ClosedBoundaryTwistPatch.e1
∃ hq : (τ,(1/4:ℝ)) ∈ ClosedBoundaryTwistPatch.rectangle,
  integerWinding c =
    orientationSign (actualTransition G e he hlin ⟨(τ,1/4),hq⟩) * modelIndex sg
```

Use the **already defined actualTransition** from `PointwiseTransition.lean:70`, not a newly chosen/favorable L. No transition, desired sign, successful loop nonvanishing, model index or winding equality is a raw input. ε>0 is already in G. The actual membership proof is obtained from frontier⊂closed rectangle and `planeOf_mem`.

The strongest final original-data consumer should start from the existing A/γL/γR/E/W/F/N/B and open U containing the original left midpoint, internally produce the same inserted maps/parameters, retain the full fitting/insertion laws and τ-crossing facts, and then apply the local theorem for every genuine linear e and both signs. Use `selected_original_native_transition` (`SelectedTransitionConsumer.lean:36`) as the precise original interface: unlike the shorter original target it explicitly retains τ bounds, flatTime value and positive derivative. Its source and all old outputs remain unchanged.

## Exact proof route and reusable sources

1. **SAME τ uniqueness.** `EndpointFlatTwistStrip.crossing_parameter` in `codex/research/git_codex/actual_endpoint_flat_twist_strip/source/FlatScalar.lean:51` gives unique crossing. Derive `∀u, flatTime u=1/4 ↔ u=τ` from the supplied SAME `flatTime τ=1/4`; do not select a different τ for the conclusion.
2. **Literal model reading.** Assemble `WholeCoordinates τ ActualWholePatchQuotient.globalReading` from the named lemmas in `codex/research/git_codex/actual_whole_patch_quotient/source/WholePatchMain.lean:11–20`. The existing all-τ theorem only exposes an existential R, so obtaining it and silently equating R with globalReading is invalid. The original tuple is explicit and all its proofs already exist; no local quotient algebra needs reproving.
3. **Fixed-τ model boundary index.** Reuse the exact radial b from `RectangleExcisionTakeover.rectangleBoundaryHomeomorph` and unconditional `ActualTwistWholeBoundaryIndex.scalarInput_produced`. Adapt the short composition in `WholeBoundaryIndexCore.lean:30–68` to the fixed tuple from step 2. This yields actual boundary reading loop −1. `mirroredReading_e1` and `integerWinding_conjugateLoop` yield +1 for the literal plus reading. Existing selected `twistWholeBoundaryIndexTarget_holds` is background, not a SAME-witness theorem by itself.
4. **True native loop.** Use `actualTransition_value G e he hlin` and `actualTransition_continuous`. Model nonvanishing on frontier and each actualTransition's injectivity prove nonvanishing. Construct the actual c and prove its pointwise formula, not merely an unspecified homotopic loop.
5. **Variable-to-constant GL homotopy.** For q=b(z), set q_t=(1-t)q+t(τ,1/4), inside the SAME convex rectangle. Apply `actualTransition ... q_t` to the FIXED boundary model vector at q. This is continuous and never zero at every t. At t=0 it is c; at t=1 it is `linearLoop (actualTransition ... q₀)` of the actual model boundary loop. This is the concrete `DiskTransitionHomotopy.lean` pattern on a rectangle; do not ask for determinant-sign constancy as an extra premise.
6. `integerWinding_homotopy` then `linearWindingNaturalityTarget_holds` produces the displayed formula. The coordinate orientation sign is computed from the genuine actualTransition at q₀ and is not forced to +1.

Sources: C4 transition author `cb7baa143a175b5b0c1daba9bb97d2cde782d780`; CD actual whole-boundary model index `8ff17a806`; CD framing-coordinate naturality; C1 actual whole-patch quotient; CD rectangle excision + proved DS210 gauge supplier. All are read-only imports. No repeated whole dependency audit or bank rebuild.

Freeze the exact raw target first; prove the fixed-τ model and native result, then an expanded raw consumer and the original-data consumer retaining τ facts. Use the existing official 4.35 bounded environment and source/object/log receipts; all owned declarations, private/generated, std3/safety must be included. Preserve failures. Stop with honest partial leaves if not closed; a model-only result is not the requested native theorem.
