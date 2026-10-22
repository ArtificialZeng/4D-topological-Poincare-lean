# Actual collar-to-immersion bridge

Task `CX-CODEX4-ACTUAL-COLLAR-IMMERSION-BRIDGE`, reported root contract
`0f90fb0f3c4ee27f527838a082daef9ba75f7dbe`. New exclusive scope only:
`research/git_codex/actual_collar_immersion_bridge/`. No Git, models, push,
foreign writes or dependency rebuilds. The preceding insertion ALL36 packet
(reported host commit `0e0bac38f094e9fb6c9969e0736e568d6ae13e98`) is preserved.

## Exact original-data result

`actualCollarBridgeFinal` combines both unchanged frozen raw targets. Its
original inputs are the actual `TubeArcData A`, honest supplied
`WholeCollar C`, actual original `F : C(Lens,X)`, and actual open `N`
containing the complete frontier, contained in `C.neighborhood`, with
`F=C.map` on `Lens∩N`. The additional original-image condition is explicit:

```lean
∀ z : Lens, JFour.IsInteriorPoint (F z)
```

That condition is not inferred from a component nullhomotopy. Its producer is
the remaining upstream **interior-filling obligation**. Neither a desired
global extension nor desired smoothing/immersion, successful chain, whole
image chart, section or framing is a raw hypothesis. There is no
`Boundaryless X` assumption or invented component manifold structure.

## CP1: the global extension is constructed

`LensSourceRetraction.lean` constructs a genuine continuous clamp onto the
actual polynomial lens. First clamp the first coordinate into `[0,1]`, then
clamp the second into `[0,x(1-x)]`. This map fixes every original lens point.
The norm bound and compactness of the actual lens are proved.

`LensGlobalExtension.lean` proves an arbitrary-target topological extension
lemma, retaining any open target-image condition. Shrink the given source
collar to `M=N∩c⁻¹'I`, where `I` is the open target condition. It still
contains the complete frontier. Compactness supplies `ε>0` with
`cthickening ε lens ⊆ interior lens ∪ M`.

For `p(z)=lensClamp(z)` and `r=‖z-p(z)‖`, the actual near retraction is

```
θ(r) = min 1 (ε / max (ε/2) r)
R(z) = p(z) + θ(r) • (z-p(z))
```

It is globally continuous, has image in that verified closed thickening,
and equals the identity wherever `r≤ε`, in particular on an open
neighborhood of the complete lens. Paste `F(p(z))` on the closed lens with
`c(z)` on the outer part of the thickening. Actual complete-boundary
agreement supplies continuity at the frontier. Compose this pasted map with
`R` and with the source fold
`z ↦ min 1 (max 0 (3-‖z‖)) • z`. The latter is the identity for `‖z‖≤2`
and zero for `‖z‖≥3`. All interpolation occurs in the source plane, never
in the manifold target.

`actualGlobalCollarExtensionTarget_holds` applies this construction with
`c=C.map` and `I={x | JFour.IsInteriorPoint x}`. Openness of the manifold
interior and the explicit original interior-filling condition give the
verified collar room. The resulting actual global continuous `δ` equals
`F` on **all** lens points, equals the same `C.map` on an actual open full
frontier neighborhood, has interior image everywhere, and is constant
outside radius three. Its protected collar germs and its constant outer
germs prove smoothness off a compact bad region. No smoothness of the clamp,
near retraction or topological comparison is asserted.

CP1's expanded raw consumer and ALL38 std3/safety audit compile. `CP1.json`
binds this completed construction to the source/log/object receipts.

## CP2: separate smoothing and immersion

`SourceCoordinates.lean` uses the actual real continuous linear equivalence
`Complex.equivRealProdCLM : ℂ ≃L[ℝ] (ℝ×ℝ)`. Actual chain-rule derivatives
and injectivity in both directions are proved. Compact source sets are
transported through this CLE. The topological `Lens≃ₜClosedDisk` comparison
is not used as an analytic chart.

`ActualCollarBridge.lean` first calls the genuine CP1 producer internally.
In complex coordinates choose a protected closed neighborhood of the actual
frontier and an unsmooth compact bad set avoiding a slightly larger open
frontier neighborhood. The **large** working compact is the coordinate
preimage of `closedBall 0 (R+1)`. Apply C2's actual
`finiteSmoothingTarget_holds` there. The original image is genuinely interior
on that large compact by CP1. No rank hypothesis on its constant outer region
is asserted or needed.

The smoothing replacement has actual compact support. Outside that support,
its source germs are the original `δ` germs. Near the original frontier,
those are the same `C.map` germs. The genuine CLE derivative calculation
therefore recovers rank from `C.rank`. Choose a smaller protected closed
neighborhood there. Now apply C2's actual `finiteImmersionTarget_holds`
with the **small** working compact exactly the coordinate preimage of
`lens`, and repair open set inside `interior lens`, excluding that protected
neighborhood. Its required old rank on `S\U` follows from the actual collar,
and its working interior image comes from the preceding smoothing step.

Concatenate the actual two relative homotopies, restrict them to the original
lens through the CLE, and transport the resulting smooth map back to
`Plane`. This produces globally smooth `d`, rank two at **all** lens points,
the exact old left/right edge parameters, and an actual continuous homotopy
`F→d|Lens`. Both homotopies, hence their concatenation, are fixed on a smaller
actual open plane collar containing the complete frontier. On that same
collar `d=C.map` exactly, including both original corners.

## Verification and residual scope

Both frozen raw contracts precede implementation compilation and remain
unchanged. Both consumers spell their complete raw statements literally.
Official Lean 4.35.0 Release, its binary SHA, actual bounded executions,
source snapshots, environment snapshots, logs and object hashes are recorded.
All failed attempts remain present. The final all-owned/private/generated
audit rejects owned axioms, unsafe/partial/implementedBy declarations and
transitive axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
`CP2.json` and `verification.json` record ALL49, including 14 generated
declarations (zero private declarations). All eleven final modules compile;
four failed attempts are preserved and no watchdog kill occurred. The two
checkpoints are ALL38 → ALL49.

The named C2 producers, their true raw definitions and relative homotopy
composition, and the authoritative original lens/frontier APIs are pinned
by actual source/object/receipt hashes and snapshots. Nothing in another
author's scope was altered or rebuilt. The verifier checks source bindings,
import resolution, dependency chronology, frozen raw types, checkpoints and
the complete preceding manifest. `MANIFEST.json` seals all delivered evidence.
This is author verification, not a claim of independent semantic review.

The bounded extension/immersion bridge is closed under its explicit original
inputs. Remaining DAG: actual C3 whole collar and original interior-filling
producer; actual global orientation/whiskered group-ring comparison and
vanishing; C2's genuine immersed-map selfpair geometry/genericity; relative
framing and embedded/disjoint Whitney disks; DET and Whitney moves; actual
geometric handle cancellation, same-W product and the original theorem.
This packet neither removes selfintersections nor proves framing or embedding.
