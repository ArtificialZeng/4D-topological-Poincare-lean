# Actual finite whole protected-curve avoidance — author checkpoint

**Full frozen raw target and literal consumer proved; ALL86 owned declarations PASS.**
Official Lean 4.35.0. No Git/new model/foreign edit/dependency rebuild by this author.

## Exact result

`Poincare4D.ActualFiniteProtectedCurveAvoidance.finiteProtectedCurveAvoidanceTarget_holds`
starts with the SAME original globally smooth `d : ℂ → X`, compact `S`, open permitted `U`,
native rank/interiority on `S`, actual `NativeSelfTransverse d S`, `selfTriples d S = ∅`,
and protected injectivity `InjOn d (S \ U)`.
It accepts any finite collection of globally smooth ORIGINAL curves `c : Fin m → ℝ → ℂ`
with `c i ([0,1]) ⊆ S \ U`. **No curve injectivity or finite-fibre assumption is present.**

It produces a globally smooth map `β : ℂ → X`, retaining native rank/interiority,
self-transversality/no-triple on `S`, finite actual self-pairs, their actual involution and finite
double-point images, and full `RelativeReplacement d β U`. In addition it proves

```lean
∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S,
  β (c i t) = β z → c i t = z
```

This is **whole** protected-curve cleanup for every original parameter and disk source point,
not just finitely many centres. No desired finite cover, chart/bump family, successful parameter,
curve-clean map, whole-image chart, or `Boundaryless X` is assumed.
`FiniteProtectedCurveConsumer` independently elaborates the exact full raw quantifier body.

## Actual proof path and noncircularity

1. `originalCurvePairs d (c i) S` is the original off-diagonal curve/disk coincidence set:
   the intersection of compact `[0,1] × S` with the preimage of the actual old `selfPairs d S`
   under `(t,z) ↦ (c i t,z)`. The old pair set is actually compact/closed, so this set is compact.
   The argument does not claim the curve parameter preimages are finite.
2. Every original off-diagonal coincidence has its disk source in `U`: otherwise BOTH distinct
   sources are protected and original protected injectivity contradicts their equal images.
3. The actual local producer constructs the canonical chart and genuine compact bump, with zero
   on the protected curve near its original parameter and one near the movable disk point.
   We construct compact cores inside open pair buffers, and compact source buffers containing
   both bump support and **the curve image of the first projection plus the disk projection**
   of the WHOLE closed buffer. All chart-safe and plateau conditions are actually derived.
4. Compactness supplies a genuine finite open subcover of ALL original coincidences for each curve.
   A finite sigma type records the original curve labels and selected packets; it is reindexed by
   `Fin n`. This does not require finite curve fibres, nor does it assume a successful cover.
5. Fix ONE actual ordered master family with one coordinate per packet. Only AFTER this finite
   family is fixed, root's actual `genericMasterStabilityTarget_holds` supplies a common small ball
   retaining native rank/interiority/self-transversality/no-triple, future chart conditions, and
   one uniform near-diagonal scale. No circular cover/epsilon choice occurs.
6. At that scale, define each curve's actual compact separated region
   `{(t,z) ∈ [0,1] × S | ε ≤ dist (c i t) z}` and residual outside all labelled original core
   interiors. It has no old coincidence, proved from the actual cover of ALL original zeros.
7. A genuine finite same-coordinate Sard induction clears every compact core. The exact old
   `master_after_coordinate_update` identity makes each new master literally the local one-bump
   patch of the actual current map. No current centre-coincidence hypothesis is required.
8. Each update's open parameter gate preserves old compact processed regions for **ALL finite
   curves**, using actual master-update joint continuity and the closed diagonal in the actual
   T2 target. Other curves are never incorrectly passed as regions of the current curve.
   Only the current curve's open buffer is cleared by the actual local real3→real4 Sard step.
9. Uniform near-diagonal injectivity deals with excluded near-diagonal source pairs. The actual
   compact residual/core partition handles the remainder, proving the literal full curve cleanup.
   Actual compact support union and radial master homotopy give full relative replacement.

The mathematical source is finite relative general position via Sard in `3 < 4` together with
compactness and the actual finite-parameter chart-patch construction. Immediate original patch,
compact-pair, local curve, exact master-update, and root common-ball source/object/receipt pins are
recorded in `SUPPLIER_PINS.json`. No missing geometric theorem is inserted as an axiom.

## Actual builds

| Module | Current successful receipt |
|---|---|
| `FiniteProtectedCurveTarget` — unchanged frozen raw target | `build/FiniteProtectedCurveTarget-003.json` |
| `OriginalCurvePairs` — true compactness and movable disk source | `build/OriginalCurvePairs-002.json` |
| `CurveCoverPacket` — genuine compact buffer/core packet | `build/CurveCoverPacket-001.json` |
| `FiniteOriginalCurveCover` — genuine compact finite subcovers, retained curve labels | `build/FiniteOriginalCurveCover-001.json` |
| `CurveMasterRegions` — post-family compact residual and processed regions | `build/CurveMasterRegions-002.json` |
| `FiniteCurveChoice` — actual finite same-master selector with cross-curve gates | `build/FiniteCurveChoice-002.json` |
| `CurveCleanConclusion` — full original-parameter equality implication | `build/CurveCleanConclusion-001.json` |
| `FiniteProtectedCurveFinal` — exact full raw result | `build/FiniteProtectedCurveFinal-002.json` |
| `FiniteProtectedCurveConsumer` — full literal raw consumer | `build/FiniteProtectedCurveConsumer-001.json` |
| `AuditFiniteProtectedCurve` — ALL86/std3/safety/origins | `build/AuditFiniteProtectedCurve-001.json` |

All current successful receipts have actual exit 0, zero warnings and current source/log/object
hashes checked. All **86** declarations from the nine mathematical modules, including every
private/generated declaration, pass the standard three-axiom and safety audit:
`propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial, or implementedBy.
Actual original supplier module origins are independently checked by Lean. Earlier syntax/compiler
attempts remain preserved with their real failed receipts; they are not acceptance evidence.

## Downstream meaning and honest limits

The precise next consumer is C4's new `original_boundary_clean_whitney_filling`, applying this theorem
to the actual original polynomial lens edges inside the embedded protected collar of the original
raw A/D filling. This scope does not duplicate that source-coordinate application or claim it is
already integrated. Once the literal curve images cover the actual source boundary, the proved
equality implication excludes every nontrivial self-pair meeting it. Full relative germs preserve
the original protected collar.

No curve image is claimed fixed from merely a single protected point: the finite raw theorem
requires the WHOLE `[0,1]` image in `S \ U`, and actual relative replacement fixes that protected set.
The theorem concerns the specified compact disk source `S`, not all of `ℂ`.
No framed immersed Whitney disk, global normal framing, embedded disk, DET, geometric Whitney move,
handle product structure, or final four-dimensional Poincaré theorem is asserted.

There are no remaining obligations in this bounded raw target. Root owns the host commit and
substantive milestone review. `READY_FOR_COMMIT.json` is the exact source/evidence manifest;
`VERIFICATION.json`, `TARGET_FREEZE.json` and `OWNED_DECLARATIONS.json` bind the actual proof state.
