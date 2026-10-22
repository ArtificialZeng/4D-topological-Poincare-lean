# Whole Whitney collar: exact next geometric leaf

Static source analysis; no recompilation, Git operation, gate rerun, or modification of C3's scope.
All names below are in `Poincare4D.WholeWhitneyCollar` unless qualified.
Source root **C3W** = `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whole_whitney_collar/`.

## Actual writer state

`integration/coord/lead/runs/CX-CODEX3-WHOLE-WHITNEY-COLLAR-20261021T233224Z/state.json`
records `RETURNED_timeout`, 1800.043s, process-group killed, ended **2026-10-22 00:02:24.290745 UTC**.
PID 21070 is absent on direct process inspection; the scope-name process search found no live writer.
`proof_accepted=false`. This report does not claim final author acceptance or an all-owned gate.

## What is actually proved

| Item | Exact declaration / source | Actual scope |
|---|---|---|
| Uniform actual sheet ribbon | `uniformTubeRibbonTarget_holds`, `source/NormalTubeRibbon.lean` | `∀ γ, ContMDiff γ → (∀t, Injective (mfderiv γ t)) → ∃δ>0,n, ‖n‖=1 ∧ Nonempty (UniformTubeRibbon O T a γ δ n)`; map is the SAME `T (a+σ•n,γ t)`, rank2 proved. |
| Retained C4 source | `retained_C4_extension_tube_ribbon`, `exists_C4_network_with_actual_tube_ribbons`, `source/C4TubeRibbonConsumer.lean` | Same actual network extension, not a substituted arc; source curve regularity follows via `retained_source_regular`. |
| Same-band instances | `actual_same_band_belt_ribbon`, `actual_same_band_attaching_ribbon`, `source/ActualBandRibbonConsumer.lean` | Actual belt / attaching normal tubes on the same band. |
| Actual two corner patches | `twoCornerPiecesTarget_holds`, `retained_C4_two_corner_pieces`, `source/ActualCornerPieces.lean` | Both old `PrescribedPatchData` records, actual transverse charts, positive radii, full continuous normal quotient frames. |
| Same lens-source immersed corner germs | `corner_zero_pullback`, `corner_one_pullback`, `source/SourceCornerPullback.lean` | `H=K∘sourceCornerHomeo*.symm`, smooth and rank2 on the TRUE OPEN source-corner image; exact `H (cornerSource* z)=K z`. Both directions of source coordinates actually proved smooth. |
| Original source comparison | `sourceComparisonTarget_holds`, `source/LensSourceComparison.lean` | `∃E : Lens ≃ₜ ClosedDisk, BoundaryComparison E`, preserving both old circleTime edge parameters. |
| Original continuous filling transfer | `smooth_pair_source_transferred_filling`, `source/LensFillingTransfer.lean` | `F=D∘E`, both complete edge formulas. **No open collar germ insertion.** |

Successful receipts matching CURRENT source bytes:
`WholeCollarTarget-002`, `TubeRibbonTarget-001`, `NormalTubeRibbon-003`,
`C4TubeRibbonConsumer-002`, `ActualBandRibbonConsumer-003`, `CornerSourceCoordinates-002`,
`CornerPiecesTarget-001`, `ActualCornerPieces-002`, `SourceCornerPullback-001`,
`LensSourceComparison-003`, `LensFillingTransfer-003` (all exit 0).
The later C4 consumer -003 failure used different bytes; current source matches successful -002.
`Probe-002` fails and contributes no proved result. `SourceCornerPullback-001` has a benign unused-instance warning.

## Original targets and a real premise mismatch

`source/WholeCollarTarget.lean` defines (does not prove):

```lean
wholeWhitneyCollarTarget O T Q S a b :=
  ∀ A : TubeArcData O T Q S a b, Nonempty (WholeCollar O T Q S a b A)
```

`WholeCollar A` requires ONE `map : Plane → X` smooth and rank2 on ONE OPEN `neighborhood`
containing **all** `frontier lens`, the unchanged whole lower/upper edge equations,
and exact `AgreedCornerGerms` for the actual original corner patches.
The source is `lens={ (t,v) | 0≤t≤1 ∧ 0≤v≤t*(1-t) }`, not a smooth round-disk parameterization.

Raw `TubeArcData` carries `SmoothCleanArcPair`, endpoint transverse-sheet data and all-real sheet membership.
Its arc regularity / embedding facts are only guaranteed on `[0,1]`.
But `twoCornerPiecesTarget` currently additionally takes **all-real** left/right injectivity and regularity.
`retained_C4_two_corner_pieces` discharges these for the actual retained `LiftedSheetNetwork` case.
Thus raw `wholeWhitneyCollarTarget` is not discharged just by that corner theorem:
localize the corner producer to suitable germs using the raw interval facts, or explicitly first prove
an actual-network specialization and leave the original generic target open. Do not silently strengthen it.

## First unproved geometric leaf: OPEN corner–edge matching

The proved `UniformTubeRibbon` independently chooses a constant unit normal vector.
A pulled-back actual corner patch has a prescribed inward derivative and an entire prescribed open germ.
Coincidence on the boundary arc, or even coincidence of boundary derivatives, does NOT make their union smooth.
There is currently no theorem constructing edge ribbons that equal both actual corner germs on open overlaps.
Nor is there a theorem pasting those four actual pieces to `WholeCollar`.
The local normal frame already exists; re-proving normal avoidance or source-circle quotients misses this leaf.

### CLI3: actual corner-matched ribbons and whole-collar gluing (CP1)

Retain the SAME `A`, actual corner pieces `K₀,K₁`, and original actual tubes `O,T,Q,S,a,b`.
Produce `η>0` and `L,R : Plane → X`, smooth and rank2 on open strips about the respective entire trimmed edges,
with `L (diam t)=A.arcs.leftExtension t` and `R (upper t)=A.arcs.rightExtension t`.
On suitably shrunk OPEN end overlaps demand **literal output equalities**
`L=K₀∘sourceCornerHomeoZero.symm`, `R=K₀∘sourceCornerHomeoZero.symm`, and similarly at 1 with `K₁`.
These are conclusions to construct from old patch data, never a `HasCompatibleRibbon` input certificate.

A faithful local route is to work in the actual normal-product coordinates of `T` and `S`:
patch normal coordinates vanish on the retained sheet; their transverse derivatives are nonzero at the edge.
Interpolate actual endpoint normal germs through a smooth nonzero path in `E2 \ {0}` along the compact edge;
handle tangential sphere coordinates in genuine local charts / normalized nearby unit vectors, not by adding points in X.
Prove rank2 first on the unchanged edge (nonzero normal derivative plus nonzero sheet tangent), then shrink uniformly.
Retain the ENTIRE old corner map near each endpoint, rather than replace it by its first derivative.
For the upper edge use the explicit source strip `(t,σ) ↦ (t,t*(1-t)+σ)` and retain the reversed t-coordinate at 1.
Away from corners the two edges have positive separation on a compact trimmed interval, so shrink to exclude false overlaps.
Paste by the proved open equalities; finite local smoothness and rank2 give the required single `WholeCollar`.
Final consumer: unchanged `wholeWhitneyCollarTarget`, and then CP2 below. No immersion/smoothing/DET claim follows yet.

### CLI4: continuous filling insertion conditional on actual C3 collar (CP2)

Independent NEW scope `collar_filling_insertion`, not edits to CLI3's geometry.
Given original `A,D,hD` and **explicit** `C : WholeCollar O T Q S a b A`, prove the exact `E,F,N`
body of `wholeWhitneyFillingTarget`, with `F=C.map` on an OPEN boundary neighborhood, using existing source comparison.
This is a real conditional Core, not a proof that CP1 exists. No current module proves insertion.
An explicit radial fold after transporting through `E` can match D on an inner rescaled disk to C on an outer annulus;
at the inner seam use the original boundary equality, and near the outer boundary use C literally.
Only continuity is needed for this step; do not ask the nonsmooth source homeomorphism for smoothness.
CLI3 can import this finished Core once its actual collar producer closes, then obtain the raw CP2 final target.
Scopes and producer boundaries are disjoint, so both jobs can proceed now without waiting on new mathematics.

## Source pins and limits

WholeCollarTarget SHA256 `37acd0d368057bc9f28bb8e5a2f016013f377c87d91dfdd7a7e1be70b66095d3`.
SourceCornerPullback SHA256 `831cc288fc823d66e17e37c53078bf28b587ff8d89898ad3931cdfa4a6e51140`.
ActualCornerPieces SHA256 `41f3e03a6158706eaf4fab32cc331ef092c4fecafe35b3d8cbc5a7d5fdac4317`.
LensFillingTransfer SHA256 `75735536a0658eab2bb512cef1d036ad2731be5191203fa89c3ff60d132b70f4`.
The proposed construction is an implementation route, not an uncompiled theorem counted as completed.
Framed immersed Whitney disks, DET, signed-family immersion, and final 2/3 cancellation remain outside this report.
