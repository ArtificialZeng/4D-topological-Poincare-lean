# Collar endpoint: admissibility and the elementary common-quotient consumer

LEAD-CX-COLLAR, 2026-11-11. **The original theorem remains INCOMPLETE.** This package supplies conditional interfaces and elementary algebra, not a geometric collar-extension theorem, actual α/β quotient, Casson standardness, reembedding or Whitney action.

The independent threading review was read completely before other substantive work. Its interfaces PASS_WITH_SCOPE and transport PASS are the starting point. Documentation corrections are applied in the **new** `DOCUMENTATION_CORRECTIONS.md`; all committed threading files are left unchanged. No Git commands/state changes, installs, environment/configuration edits or sub-agents were used. All writes are confined to this scope.

## Frozen statements and exact distinction

`source/CollarEndpointTarget.lean` defines the full and smaller-collar equations for the literal `H = ThreadingContract.OpenHandle Q`, one fixed `F`, the same `P : OpenCassonPlacement F X` and its same `P.collar`.

The full criterion, for a supplied initial recognition `e₀ : X ≃ₜ H`, is

```text
RelativeCollarNormalization P e₀
  = ∃ A : H ≃ₜ H, ∀ x : OpenCollar Q F.cut,
      A x.val = e₀ (P.collar x).
```

It is an **unproved per-instance producer output obligation**. No theorem claims an arbitrary collar transition extends. The whole-H homeomorphism A must be proved to exist for the actual transition, including its normal-coordinate/framing meaning. The actual sheet-to-frame and zero-framed model comparisons are still required; the equality preserves prescribed coordinates but cannot certify their geometric origin by a name.

A `CollarWindow F ρ` has radial cut b and normal bound σ with

```text
F.cut ≤ b < outerRadius(rootKinks Q),   0 < σ,   ρ < σ < normalRadius.
```

Its domain is exactly `{z : H | b < ‖z.1‖ ∧ ‖z.2‖ < σ}`. `windowInCollar` includes it in the original collar, and `ShrunkCollarEquation` uses the restriction of the original P.collar along that inclusion. `RelativeOnWindow` is still a whole-X-to-H homeomorphism, but only the smaller equation is demanded. `WindowAdmissible` requires a whole-H transition extension on this fixed domain. `ShrunkRelativeCollarNormalization P e₀ ρ hρ` asks the producer to select a window **and prove** its admissibility; it is not proved here.

No result upgrades smaller-window equality to the original full collar. In particular a smaller-window output is not silently passed to the old full-collar `RelativeOpenStandard` or `ChosenHandle F` interfaces. A future local consumer must retain its explicit window/restricted framing (and any justified rescaling). The minimal §10 move consumer is the compatible compact chart/open normal neighborhood and prescribed framing; full-X/full-collar recognition is a useful sufficient row-10 endpoint, not an equivalence with that minimal consumer.

## One common quotient input

`source/CommonQuotientTarget.lean` freezes `CommonQuotientInput P Y`, where Y has one fixed metric topology. There is no new abstract H parameter: the α domain is literally `OpenHandle Q`. The β domain is exactly the X of that P. The fields are:

- continuous maps `qα : H → Y` and `qβ : X → Y`;
- `IsQuotientMap` certificates on both maps (including surjectivity and the quotient topology);
- `qα x.val = qβ (P.collar x)` for every point of the original full collar;
- relative positive-continuous-source-majorant approximation by homeomorphisms, fixing qα on the image of the collar inclusion into H and qβ on `range P.collar`.

`RelativeMajorantApproximation` uses

```text
∀ η continuous and everywhere positive,
  ∃ h, (∀ z, dist (q z) (h z) < η z) ∧ (∀ z ∈ A, h z = q z).
```

This is the same source-majorant formula as the inspected whole-Ambient interface, generalized to a merely topological source since only Y needs a metric for this formula. That adjacent module is not added to the environment or imported/rebuilt here. Actual producers already carrying metric sources can supply this interface directly. `AlignedApproximants D` retains two chosen homeomorphisms a:H≃ₜY and b:X≃ₜY and their exact agreement with those specified q maps on the collar images.

The record does not certify that the fibres are the actual four-dimensional design and gaps decompositions. Their geometric identification and the literal-H/type-III completion are still missing producers. IsQuotientMap certificates alone must not be mistaken for those geometric identifications. `commonQuotientProducer P Y` remains an unproved definition, not an existence theorem for arbitrary P or Y.

## Proved elementary declarations

All new mathematical names are in `Poincare4D.CollarEndpoint`. `source/CollarEndpoint.lean` contains only the following elementary conditional constructions/lemmas:

| Declaration | Exact result and limit |
|---|---|
| `normalizeByExtension` | Given e₀ and a **supplied** whole-H A with the full transition equation, returns `e := e₀.trans A.symm : RelativeOpenStandard P`. It constructs no A. |
| `normalization_iff` | `Nonempty (RelativeOpenStandard P) ↔ RelativeCollarNormalization P e₀`. The reverse direction uses the supplied extension; the forward direction sets A=`s.e.symm.trans e₀`. No setwise-pair hypothesis is needed for this algebraic equivalence. |
| `restrictToWindow`, `full_extension_on_window` | Restrict an already full solution or transition equation to the selected window, retaining the same maps. |
| `normalizeOnWindow`, `window_normalization_iff` | The same algebra for a fixed smaller window, yielding only `RelativeOnWindow`. |
| `compactCollarInWindow`, `window_compact_equation` | The radial part of the entire closed compact normal disk lies in the open window, because norm≤ρ<σ; its normalization equation is the restriction of the same chosen e. |
| `chooseAlignedApproximants` | Chooses one homeomorphism from each relative approximation with η constantly one. No quotient map is inverted; approximation error is not used to infer exact equality. |
| `ofAlignedApproximants` | Uses b(P.collar x)=qβ(P.collar x)=qα(x)=a(x) to return `b.trans a.symm` with the full prescribed collar equation. |
| `ofCommonQuotient` | Takes the whole new `CommonQuotientInput P Y` record, extracts those a,b, and returns `RelativeOpenStandard P`. This is the official elementary consumer requested by the review. |
| `commonQuotientConsumerStatement_holds`, `ofCommonQuotient_formula` | The conditional existence statement and the explicit formula `a.symm (b x)` for the same selected approximants. |

This makes the review's scratch normalization/common-Y prototypes official in final form. An actual common-quotient record is still a deep missing input. If its relative clauses already give exact matching collar agreement, no second geometric normalization step is required. If a producer supplies only setwise pair recognition, extension/admissibility is still owed.

## Named unproved geometric producers

1. **`RelativeCollarNormalization` / `ShrunkRelativeCollarNormalization`** (Lean definitions): prove the ambient transition extension for the actual full collar, or select a uniformly adequate smaller collar with an extendable transition. Actual Whitney framing, boundary compatibility and any collar-uniqueness/isotopy-extension application require geometric proof. Addendum A does not normalize an arbitrary entire noncompact prescribed collar.
2. **`ActualCommonQuotientProducer`** (prose geometric name): provide the literal whole H, actual retained X of the same P, actual design/gaps fibres, one actual Y, its correct maps and topology, and the two relative approximation applications agreeing on that same collar. Its generic conditional projection target is the Lean `commonQuotientProducer P Y`. An annular Ambient, a root end quotient or unrelated homeomorphic Y maps do not discharge this requirement.
3. **`WhitneyAttachmentFromSheets`, `ControlledSBPlacement`, `GeometricCassonModelComparison`** (existing prose names): actual sheets/Whitney framing, genuine smooth six-stage geometric tower, controlled K/frontier/first-four-spine data, infinitely extendable zero-framed Casson geometry, and marked comparison to the relevant model/placement. The finite tower tree Q need not equal the reembedded infinite tree T.
4. **`OriginalMorseReturnTube` and H2/H3/H5**: actual relative-height/level/pushed-original tower comparison, selected flow and protected return, then ambient Whitney action and support extension. The selected relative height need not equal R.function. This package changes none of those return interfaces and proves none of their existence claims.

## Applied documentation corrections and adjacent status

`DOCUMENTATION_CORRECTIONS.md` is the authoritative addendum for this package. It distinguishes the full standardness endpoint from minimal §10 threading, separates full from compact-window normalization, keeps framing provenance explicit, and updates the stale adapter paragraph.

Dated author-compiled status on 2026-11-11: the adapter exports `oneStepAdapter_holds`, `treePathDesign_holds`, `treeTubeAdapter_holds`, `decompositionAdapter_holds`, `actualIdealRootComparison_holds` are reported complete. Current source hashes match exit0 author receipts for the three later suppliers and their gate. This is **source/receipt inspection**, not independent recompilation here. None supplies the four-dimensional height/disks/holes/common-quotient bridge.

| Author receipt | Receipt SHA-256 |
|---|---|
| IdealRootAdapter-001.json | `9e455a31ab9ab90b74fbf02da8b85efbfc28ca3f07cc8b384e825c3b93654d0e` |
| IdealDecompositionAdapter-001.json | `44c823493e3d5c2d537e87988d291de9b79d91ce81f9713752b173636c3b92ab` |
| ActualIdealRootComparison-001.json | `3b37372e72599e63159a2a6b5300f3d665c9a7ad529a5bf9b006fad97261f676` |
| AuditIdealAdapter-001.json | `ffdd1c2d59de2a44ee75c9fd415ffbba5a25efa660f7001885b1bafdff451d05` |

The adapter HANDOFF snapshot sha256 is `f168a6994005f1a6b5a11a93e832d6c65b7e0699a7d9a27727f0a0323fa7fa7d`. INPUT_PROVENANCE.sha256 binds these inspected sources/receipts and the read-only threading/review inputs.

## Official validation

All commands: `python3 environment/build.py <Module>` from this scope, with the provided Lean4.35.0 runner/environment unchanged, caps240s/8GiB. All official modules passed on attempt001, with **zero failed official builds and zero failed probes**.

| Module | Accepted receipt | Exit | Seconds | Peak RSS KiB |
|---|---|---:|---:|---:|
| `CollarEndpointTarget` | `build/CollarEndpointTarget-001.json` | 0 | 21.0 | 4,062,336 |
| `CommonQuotientTarget` | `build/CommonQuotientTarget-001.json` | 0 | 26.2 | 4,053,296 |
| `CollarEndpoint` | `build/CollarEndpoint-001.json` | 0 | 33.0 | 4,076,544 |
| `AuditCollarEndpoint` | `build/AuditCollarEndpoint-001.json` | 0 | 57.4 | 4,377,216 |

The command-only throwing audit enumerated **119 owned declarations**, including generated/private declarations, across the three mathematical modules. It rejects owned axioms, unsafe/partial/implementedBy constants and transitive axioms outside `propext`, `Classical.choice`, `Quot.sound`; checks target kinds/modules and supplier provenance through owned helpers; and prints all thirteen proved constructors/lemmas and the common-Y field types. The three requested names' axiom lists contain exactly those three standard axioms.

Pass markers: `COLLAR_ENDPOINT_SAFE_STD3_PASS` and `ELEMENTARY_CONDITIONAL_CONSUMERS_ONLY; GEOMETRIC_PRODUCERS_OPEN; ORIGINAL_THEOREM_INCOMPLETE`.

The current source, source-after and archived snapshot hashes match accepted receipts; final object/log hashes also verify. The two statement modules are frozen in TARGET_FREEZE.sha256 before official proof/audit compilation. No watchdog killed any run. Scratch snapshots under `dev/probe/runs/001-CollarEndpointTarget`, `002-CommonQuotientTarget`, `003-CollarEndpoint` all report exit0, but scratch is not official evidence.

Both original threading manifests, TARGET_FREEZE.sha256 and ARTIFACTS.sha256, verified again at completion. Those frozen documentation/mathematical files remain byte-identical. No original threading file was edited.


Compilation checks type correctness and the conditional constructions only. The safety audit is not a proof of admissibility, geometric fibre identification, actual standardness, actual returned handles or the original theorem. No fresh historical dependency-closure rebuild is claimed.
