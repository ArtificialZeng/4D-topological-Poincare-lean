# Conditional SAME-original boundary isolation assembly

Raw freeze `b21022a0167cc35413201a624f147312f28ce2d7` was compiled before any producer was authored. `OriginalBoundaryIsolationReady` copies the entire latest `OriginalMarkedBoundarySolidTorusReady`, retaining its old marker nonemptiness. At the same terminal tail it appends a callback for **every caller's** `S : MarkedBoundarySolidTorus cap (ieMarkedChart ...) beta (a/2)`, producing `MarkedBoundaryRefinement cap g (closedBall 0 r) ... S`. The source `r` is the SAME existing opposing cut radius bound inside the old ledger. No cap, cut, normalization, marker, comparison D, SDR U, or original F/g witness is reselected.

The sole conditional producer input is `hRefine : markedBoundaryRefinementTarget`. The from-ready raw additionally takes the already-existing original `F/g/hFull`; this supplies g continuity rather than incorrectly assuming it follows from the old Ready alone. The full original pair still has ONLY `T/hT/w` inputs and selects the already proved old pair once.

`andMapKeepingLeft : (P → Q → R) → (P ∧ Q → P ∧ R)` preserves each old left fact while bringing its proof into the context. Alongside `Exists.imp`, it transports the complete ledger while retaining the actual radius bound, `BoundarySelfClean cap`, and open collar avoidance required by the new callback. The proof does not brute-force unpack/repack the full ledger and does not discard these left facts using only `And.imp_right`.

`refinementAtCut` uses the same `r<R` to prove `closedBall 0 r ⊆ closedBall 0 R`. The old collar avoidance, restricted to norm exactly 1 using positive `a/2`, proves disjointness of the cap circle from the image of the **whole** old opposing closed ball. Its compactness is the ordinary compact closed-ball theorem. Cap continuity comes from the retained global `hcap`; g continuity is exactly `hFull.2.2.2.2.2.2.1` after unfolding `OriginalImmersionWitness`. The retained boundary-cleanliness proof supplies the remaining structural premise. These are internally derived original inputs, not new successful isolating-room assumptions.

Module/API namespace: `Poincare4D.ActualOriginalBoundaryIsolationAssembly`. Import `OriginalBoundaryIsolationMain` and use:

```lean
originalBoundaryIsolationFromReady_of_refinement
  (hRefine : markedBoundaryRefinementTarget) : originalBoundaryIsolationFromReadyTarget
originalBoundaryIsolationPair_of_refinement
  (hRefine : markedBoundaryRefinementTarget) : originalBoundaryIsolationPairTarget
originalBoundaryIsolationForget : originalBoundaryIsolationForgetTarget
originalBoundaryIsolationPairForget : originalBoundaryIsolationPairForgetTarget
```

The from-ready parameters are `T/hT/w/F/g/hFull/oldReady`. The pair parameters after `hRefine` are only `T/hT/w`. Forget removes only the appended callback, preserving the entire old package including old `Nonempty S`.

The fixed generic raw is `2a2a0b9cdd00fe0281f64bfc4700aeff7e3980de`; parent solid-torus proof is `29e82d5ce6765dcb5dede5b608f3b995ad21b9ac`. The root's compact obstacle and room leaves are already proved, and the geometry author separately proves the generic refinement factory; they are not re-proved or claimed supplied by this scope. The root environment/wrapper is cloned with only the unique own objects prefix added, preserving aliases and 240-second/8-GiB/8-million-heartbeat guards. No old author scope, root source, checkpoint/queue, or project reference file is edited. No other model or push is used.

The final gate checks every declaration in all four owned modules, standard-three-axiom closure and unsafe rejection, four exact conditional/forget raw types, and 14 actual supplier edges. `environment/verify_receipts.py` binds the owned final sources, snapshots, objects, logs, environment and wrapper, checks the raw freeze, and checks that the full old Ready is literally unchanged apart from the new name and terminal callback. It also binds actual reused providers. Results are recorded in `VERIFICATION.json`; historical compile attempts are retained.

Final results: Target001, Core001, and Main001 pass on their first attempts with zero warnings. Audit002 passes **ALL22/private0/generated9/closure99503/std3/no_unsafe**, four exact raw checks, and 14 actual supplier checks. Audit001's only failure was the administrative supplier name `Metric.isCompact_closedBall`; the actual exported class field is `ProperSpace.isCompact_closedBall`. Audit002 corrects that name without modifying mathematical sources or deleting the compactness criterion. The source-bound verifier passes all four owned final modules and nine reused providers, all warning-free. Three reused physical-marking objects already resolve through the validated parent's borrowed-provider entries; their effective bytes are checked against the recorded original objects and sources, and no new object is copied here. Peak final audit RSS was 5211 MiB and its duration was 103.24 seconds; no guard or counter was raised/reset.

This is conditional original assembly, not an unconditional original isolation producer. Root must discharge `hRefine` using the genuine generic geometric factory. Independent semantic review remains pending. No zero obstruction, prescribed Whitney-framing identification, relative finite standard block, DET/Casson, or complete-theorem conclusion follows here.
