# Canonical smooth component lift: author-complete practical packet

Status: **AUTHOR_COMPILED**, both frozen targets proved, exact raw consumer compiled, all-owned std3/safety passed. No Git/model invocation, dependency rebuild or writes outside this scope. Original Freedman/Poincaré theorem remains incomplete.

## Result and reuse

The bounded initial search found that pinned Mathlib already proves `ContMDiff.subtypeVal_comp_iff` for the canonical `Opens.instChartedSpace` at smoothness ∞. This packet consumes that theorem; it does not claim a new general smooth-factor theory. It also consumes the existing C3 component openness/lift and the actual full-level smooth-factor theorem. Their source module origins are checked by the audit.

Namespace: `Poincare4D.SmoothComponentLift`.

- `componentOpens` and reducible `componentChartedSpace`: the literal connected-component subtype with its unchanged topology and canonical Opens atlas.
- `component_contMDiff_iff`, `component_contMDiffAt_iff`: iff against the original map followed by literal subtype inclusion.
- `componentLift_contMDiff_iff`: the **existing** `ActualDETLevelComponent.componentLift` of a connected source is genuinely smooth in that atlas iff the original map is smooth.
- `mfderiv_component_eq`, `componentLift_mfderiv_eq`: exact equality of derivatives in the same model tangent coordinates, using the existing `DifferentialGeometry.mfderiv_subtype_val = id`, not merely a rank assertion.
- `injective_mfderiv_component`, `component_isClosedEmbedding`: differential injectivity and actual closed embedding persist.

## Same original W, full level and canonical component atlas

`actualComponentChartedSpace U g hg c hrI hrB hrT v₀` is defined by first installing **the specified** `actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT`, then canonically restricting it to the actual component. It does not pick an unrelated existential atlas from `ComponentEnvironment`.

`actualComponent_isManifold` proves smooth manifold structure under that specific atlas. `actualComponent_contMDiff_iff` proves:

```lean
let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
ContMDiff J (𝓡∂ 4) ∞ f ↔
  ContMDiff J nativeModel ∞ (fun x => (f x).val.val)
```

Its only geometric data are the original smooth g and the existing three-stratum regularity conditions. Native component openness is consumed from C3; no extra openness/atlas/factor certificate is requested.

`actualComponent_mfderiv_eq` is the exact component/full-level equality. `actualComponent_ambient_mfderiv` supplies the dimensionally correct chain formula on original W:

```lean
mfderiv J nativeModel (fun x => (f x).val.val) x =
  (mfderiv (𝓡∂ 4) nativeModel
    (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) (f x).val).comp
    (mfderiv J (𝓡∂ 4) f x)
```

The 4D and 5D derivatives are **not** incorrectly identified. Injectivity of the original ambient derivative implies injectivity of the component derivative by this chain formula.

## Practical whole sheet / whole normal-tube consumer

`actualAmbientComponentLift U g c a hlevel x₀` takes any actual whole original-W continuous map `a : C(X,CappedCylinder U)` from a preconnected charted source, with the original equation `∀ x, g (a x)=c`. It reuses the old continuous `componentLift`, with basepoint `⟨a x₀,hlevel x₀⟩`. Its ambient value is literally `a x` by `rfl`.

- `actualAmbientComponentLift_smooth` derives C∞ smoothness from original ambient `ContMDiff J nativeModel ∞ a`.
- `actualAmbientComponentLift_isClosedEmbedding` retains a supplied actual closed embedding.
- `actualAmbientComponentLift_injective_mfderiv` retains a supplied injective original ambient differential at every source point.
- `original_whole_map_smooth_component_consumer` actually packages one smooth lift, all ambient point values, the closed-embedding implication and pointwise differential-injectivity implication under **one specified canonical atlas**.

This applies uniformly to the original smooth sheet maps or entire normal-tube maps when their existing source-atlas/ambient smoothness producers are supplied. It does **not** claim that every historical merely continuous sphere/tube map has now been proved smooth, nor construct its missing source manifold atlas. The old `beltTube_ambient_smooth`/`attachingTube_ambient_smooth` local extension results remain their actual supplier statements; no extra global smoothness is inferred from their names. Native source universe is `Type`, matching the existing full-level factor API; the generic Opens packet remains universe-polymorphic.

No boundaryless assumption on original W, interior placement, transversality, working-group condition, Whitney disks, DET, handle cancellation or product recognition is added/proved here.

## Frozen targets and actual receipts

`SmoothComponentLiftTarget.lean` was successfully compiled as Target002 before proving either target. Its SHA is frozen in `TARGET_FREEZE.sha256` and unchanged. `smoothComponentLiftTarget_holds` and `actualSmoothComponentFactorTarget_holds` prove the original frozen Props; the latter retains the original T2/second-countable hypotheses although the practical native proofs need neither extra hypothesis.

| Selected source-matching receipt | Exit | Warnings |
|---|---:|---:|
| `build/SmoothComponentLiftTarget-002.json` | 0 | 0 |
| `build/SmoothComponentLift-002.json` | 0 | 0 |
| `build/ActualSmoothComponentFactor-003.json` | 0 | 0 |
| `build/RawSmoothComponentConsumer-001.json` | 0 | 0 |
| `build/AuditSmoothComponentLift-002.json` | 0 | 0 |

Official Lean4.35.0 throughout. Final audit runs **after** exact consumers and covers all 28 owned declarations (private/generated included) in four producer/consumer modules, rejects owned axioms/unsafe/partial/implementedBy, and checks transitive axiom sets are subsets of `propext`, `Classical.choice`, `Quot.sound`. Six imported origin checks prevent supplier shadowing. Selected `#print axioms` outputs and both frozen-target examples are compiled. Full receipt summary: `RECEIPT.json`; source pins: `PROVENANCE.json`.

Early failed logs are preserved: Target001 had out-of-section namespace resolution errors; Main001 needed the target let-instance exposed before rewriting; Native001 needed the old supplier's Type universe and explicit f/J arguments. Native002 passed with unused-section warnings; Native003 removes those unused hypotheses. No failed elaboration or warning receipt is selected as final evidence. Audit001 passed; Audit002 moves the same gate after the exact consumers.

Reproduce only an owned module with `python3 environment/build.py MODULE`. The environment inherits the existing C4 runtime, prepends this scope and the already compiled full-level factor objects, and rebuilds no dependency. Parent owns integration/commit and any further concrete original-map specialization.
