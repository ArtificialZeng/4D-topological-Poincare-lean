# B2S inventory — 2026-11-16

Lead: Claude. Original theorem INCOMPLETE. This is a source/signature feasibility
inventory, not a proof of B2. All paths below are local and read-only outside this
packet. B1 and H1 improvements are granted as frozen inputs; no effort is charged
here for proving them. A3's chunk geometry is also not charged again.

Path abbreviations (absolute roots):

- C = `/Users/zeng/Lean4D-worktrees/codex/research/git_codex`
- Q = `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude`
- C3 = `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex`
- C4 = `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex`
- CD = `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex`
- I = `/Users/zeng/Lean4D-worktrees/integration/research`
- DG = `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology`

Line references locate inspected source, not estimated work. Work estimates are new
Lean source lines, excluding unchanged dependencies, docs and audit scaffolding:
S <=100, M 101–400, L 401–1600, XL >1600. They are engineering ranges, not measured
proof lengths or a claim that the missing statements have already been designed.

## Consumer and type boundary

`Q/lead_h2_export_r5/PROOF_DAG.md:57–64`: B2 is OPEN/XL, B3a OPEN/L,
B3b partly supported, D1 OPEN/XL and reuses B2. F:3663 and F:3712 are the
lead's supplied provenance; no new literature/network check was performed.

`Poincare4D.Section10Skeleton.RelTriad` at
`C4/lead_section10_skeleton/source/Section10Geometry.lean:99–117` records compact
sets, inclusions and a **topological** `side_chart`. It has no intrinsic smooth
atlas, Morse function or tangent side field. `Relative23` at lines 123–140
records finite embedded 2-sphere families/tubes in a smooth middle piece and a
linear map. It does **not** assert a relative handle filtration or Morse function.

`Poincare4D.H2R5.ChunkMorse` at `Q/lead_h2_export_r5/source/H2R5Target.lean:157–175`
requires the literal `C.triad.regular.height`: exact critical centers,
nondegeneracy, Hessian negative signatures 2/3 and the required cut inequalities.
`PresentationExportR21` in `source/H2R5TargetR21.lean:112–137` strengthens the same
presentation export; it does not produce that presentation.

`Poincare4D.TriadContractR51.OneTriad51` at
`C3/lead_triad_contract_r51/source/TriadContractR51Target.lean:31–95` requires a
compact intrinsic corner manifold, end and side collars, `Regular`, `Horizontal`,
and smooth/tangent 2/3 cells off their corners. `Regular`, `SideCollars`,
`Horizontal` are at `C3/lead_triad_contract_r5/source/TriadContractR5Target.lean:52,123,134`.
Neither record is a theorem constructing one from B1. Generic `Handle k` types
exist; the final frozen triad filtration is specifically 2/3. It is not an API
for arbitrary-index handle creation, sliding and cancellation.

## 1. Relative Morse seed and gradient-like field

EXISTS:

- `Poincare4D.CountableMorseSupplier.OriginalMorseData`,
  `C/actual_countable_morse_supplier/ActualMorseInputs.lean:22–45`: smooth proper
  Morse data on the SAME `CappedCylinder`, with end functions and chart/neighborhood
  data. It is an input record, not the compact-sided seed existence theorem.
- `Poincare4D.CountableMorseSupplier.exists_actual_countable_decomposition_from_original_morse_data`,
  `C/actual_countable_morse_supplier/ActualMorseDecomposition.lean:23`: constructs
  levels and actual countable decomposition **from** original Morse data and H/J/K
  controls. All indices allowed; physical ends, not arbitrary chunk faces/side.
- `Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_morse_perturbation`,
  `C/actual_locally_finite_morse_perturbation/ActualOriginalGlobalPerturbation.lean:28–43`:
  compact locally finite interior modifications; preserves the critical locus
  and every Morse index and makes critical values distinct. Consequently this
  operation alone cannot remove unwanted indices.
- `Poincare4D.OriginalSmoothBufferTransport.exists_actual_distinct_original_realization`,
  `C/actual_global_distinct_morse_peer/DistinctOriginalMorseRealization.lean:25`:
  actual distinct realization with original controls, not a 2/3 producer.
- `DifferentialGeometry.Topology.Morse.exists_morse_function`,
  `DG/Morse/Existence.lean:253`, is compact **boundaryless** existence.
  `DifferentialGeometry.Morse.exists_morse_boundary_definingFunction`,
  `DG/Morse/BoundaryMorse.lean:16`, is compact half-space-boundary existence with
  one zero boundary and a transverse field, not a three-face corner triad.
- `DifferentialGeometry.Morse.exists_relative_morse_perturbation_on_isCompact`,
  `DG/Morse/RelativeApproximation.lean:101–110`, preserves a prescribed exterior
  neighbourhood, assuming a smooth seed and an interior compact set.
- `DifferentialGeometry.Topology.GradientLikeStrip`,
  `DG/Morse/Strip/Foundations/GradientLike.lean:559–580`, is index-generic data.
  `Poincare4D.NativeRelativeCriticalSwap.exists_original_relative_gradient_strip`,
  `C/native_relative_critical_swap/NativeRelativeGradientStrip.lean`, produces a
  field/relative flow for original native data; tangency is to physical ends.

MISSING B2S1 (L, 800–1600): on the supplied intrinsic compact smooth chunk, build
height 0/1 on lower/upper, the prescribed height on a neighbourhood of the product
side, no boundary critical points, finite interior Morse points and a side-tangent
field. Then connect those data to the SAME carrier and faces. A topological
`side_chart` alone does not justify differentiating its time coordinate. The
relative perturbation theorem can help after a compatible smooth seed is built.

## 2. Index rearrangement / level exchange

EXISTS, genuinely index-generic:

- `DifferentialGeometry.Topology.exists_selfIndexing`,
  `DG/Morse/Rearrangement/SelfIndexing.lean:11–16`: compact-strip Morse function,
  `[I.Boundaryless]`, arbitrary indices; produces index ordering, keeping indices.
- `DifferentialGeometry.Topology.Swap.exists_selfIndexing_of_injOn`,
  `DG/Morse/Rearrangement/Swap.lean:376–400`: finite inversion-set induction.
- `DifferentialGeometry.Topology.GradientLikeStrip.exists_gradientLike_generalPosition`,
  `DG/Morse/Rearrangement/Transversality.lean:1851`, supplies the general-position
  ingredient for boundaryless strips.
- `Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap`,
  `C/native_relative_critical_swap/OriginalNativeRelativeSwap.lean:28–50`:
  swaps adjacent inverted indices on the SAME native cylinder. Explicitly requires
  distinct band critical values and physical-end regularity on the WHOLE closed
  window. Its support is compact and ambient-interior, with critical locus/index
  and original end data preserved. It does not promise support away from an
  artificial chunk side. Its GP/cutoff/complete flow are produced internally.
- `Poincare4D.ActualRelativeIndexOrdering.original_morse_strip`,
  `C/actual_relative_index_ordering/ActualCompactMorseSlab.lean:19`, and
  `relativeFormula_*` in `NativeRelativeRearrangement.lean` are useful earlier
  helpers, not an additional completed sided ordering result.

MISSING B2S2 (L, 500–1000): relative adjacent swap with support away from the
prescribed side collar, then finite inversion induction retaining that collar,
faces and all original chunk identifications. Existing boundaryless induction is
reusable mathematically; its assumptions do not instantiate on `Corner5`.

## 3. Remove 0/1 handles using connectivity

EXISTS:

- `DifferentialGeometry.Topology.GradientLikeStrip.exists_cancel_pair_index_zero`,
  `DG/Morse/Cancellation/CancelPair.lean:20–30`, cancels an already prepared 0/1
  pair in any dimension, **boundaryless**, with `goodPair`, radii and gap data.
  `goodPair` in `Cancellation/Setup/Bridge.lean:129–133` explicitly requires
  indices 0 and 1 and the two-arm/basin condition.
- `Poincare4D.NativeRelativeCriticalSwap.BridgeProducer.exists_nativeGoodPair_of_original`,
  `Q/native_bridge_producer/NativeBridgeProducer.lean:53–79`: native pair witness
  from an ordered/injective field, interior charts and a genuine path from an
  index-zero point to the lower sublevel bounded above by the strip. The variant
  `exists_nativeGoodPair_of_original_connected` at line 84 consumes connectedness
  of the strip and a nonempty lower level. It does not derive those from B1 on a
  compact sided chunk.
- `Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelOriginalMorseTarget_holds`,
  `C4/cancel_original_morse_data/source/CancelOriginalMorseFinal.lean:25`: assembles
  an ALREADY SELECTED family of `RawCancelPair`s with disjoint locally finite
  windows; retains original Morse/end data. Not an arbitrary-index eliminator.
- `C/actual_relative_low_handle_elimination/source/NativeIndexZeroBasinTube.lean`
  provides `RelativeGradientFlow.index_zero_uniform_attraction` and
  `exists_index_zero_basin_tube`; the scope name is not a full elimination theorem.

MISSING B2S3 (L, 700–1400): derive bounded paths/lower-face nonemptiness from the
chunk connectivity data, isolate suitable pairs and repeat cancellation finitely,
all relative to the fixed side; count strictly decreases and no other critical
indices change. Some selection and analytic cancellation machinery exists.
The relative general cancellation port shared with step 4 is costed as B2S7.

## 4. Trade each 1-handle for a 3-handle

EXISTS, but insufficient:

- `DifferentialGeometry.Topology.exists_cancel_pair` and
  `exists_cancel_pair_strip_of_isCancellingPair`,
  `DG/Morse/Cancellation/FirstCancellation.lean:12–31`: the actual first
  cancellation theorem, **index-generic**, **boundaryless**. Input
  `DifferentialGeometry.Topology.isCancellingPair` in
  `DG/Morse/Cancellation/CancellingPair.lean:18–35` includes an adjacent-index
  pair, one positive ray of zeros of `sardMap` and a surjective derivative.
  A fundamental-group isomorphism is not this geometric input.
- `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds`,
  `Q/actual_relative_cancellation_assembly/source/RelativeCancellationAssembly.lean:55`,
  proves the frozen actual relative homeomorphism assembly. Its target at
  `RelativeCancellationAssemblyTarget.lean:55–77` explicitly assumes
  `hk2 = 2`, `hk3 = 3`, and later a GIVEN moved attaching isotopy and singleton
  hypotheses. It preserves each physical end as a set and deep points, not an
  arbitrary side product coordinate or a smooth Morse function.
- `Poincare4D.Section10H6.cancellationProductTarget_holds`,
  `C/lead_h6_cancellation/source/H6CModelFinish.lean:404`, is a proved finite
  topological product theorem on compact `RelTriad`s, including the side formula.
  Its input `CancellingPresentation` at
  `Q/lead_h6_one_chunk/source/TopChunkTarget.lean:82–126` already has ALL 2/3 cells,
  a bijective matching and the tube crossing relation. It is 2/3-specific and
  supplies neither a Morse function nor a 1/2 cancellation theorem. The older
  `Q/lead_h6_one_chunk/HANDOFF.md` calling this target open is superseded by this
  proof, for certified presentations only. The requested Q/lead_h6_cancellation
  directory does not exist; C and integration contain the actual scope.
- `Poincare4D.ActualFiniteChartIsotopyProof.isotopy` / `finiteChartIsotopyTarget_holds`,
  `Q/actual_finite_chart_isotopy/source/ChartIsotopy.lean:46,145`: extends an
  ALREADY GIVEN compactly supported family of homeomorphisms of a canonical chart
  to the same finite kink-plumbing quotient. Joint continuity in both directions;
  not a smooth embedding-isotopy-extension theorem on arbitrary 4-manifolds.
- `Poincare4D.ActualSupportedCutoffIsotopy.compactIsotopyAvoidanceTarget_holds`,
  `CD/actual_supported_cutoff_isotopy/source/CutoffIsotopyMain.lean:67`, and
  `Poincare4D.ActualFiniteChartAvoidingIsotopy.finiteChartAvoidanceTarget_holds`,
  `CD/actual_finite_chart_avoiding_isotopy/source/FiniteChartAvoidanceMain.lean:15`,
  give supported translation/avoidance and globalization in a plumbing chart.
  They do not turn a prescribed homotopy of circles into an isotopy.
- Row-4 GP: `Poincare4D.GPL.translationAvoidanceTarget_holds` and
  `freeLoopAvoidanceTarget_holds`,
  `C/lead_row4_general_position/source/GPLAvoidance.lean:18,28`, prove translation
  avoidance/free loop homotopy in `E = ℂ × ℂ`. `GPLRegular.lean:29,90,124,156`
  proves `exists_small_common_regular`, `exists_small_transverse_translations`,
  `finite_regular_fiber`, `exists_small_finite_transverse`. These are coordinate
  Sard/intersection results, not family embedding or arbitrary-manifold isotopy.
  `GPLSupported.lean` currently also contains supported/loop existence proofs;
  the scope is active. During this spike GPLSupported gained its first successful
  official receipt (source hash matches); GPLRegular also has a successful
  official receipt. Accepting both still does not supply circle-homotopy isotopy,
  framing transport or the native compact-triad port. Neither module is on this
  spike's frozen import path.

MISSING:

- B2S4 (L, 700–1400): insert a genuine trivial cancelling (2,3) pair in a regular
  interior ball, retain the same chunk and side, with explicit critical data and
  an attached 2-handle whose attaching circle can subsequently be moved. A
  cancellation theorem is not a pair-creation theorem.
- B2S5 (XL, 1800–3500): from a smooth homotopy of embedded circles in a smooth
  4-dimensional level, produce an isotopy of embeddings, relative to specified
  fixed data, and extend it to a supported ambient isotopy/diffeomorphism; transport
  the attaching normal data. Parametric self-intersection avoidance and compatible
  charts are needed. Static translation avoidance does not prove this. No Whitney
  disk theorem is requested or charged here.
- B2S6 (XL, 1400–2800): use the exact B1 maps to build a homotopy from the inserted
  circle to a loop traversing the chosen 1-handle once, realize the isotopy in the
  handle/Morse data, prove its unique transverse belt crossing, cancel (1,2), and
  iterate with a decreasing count of index-1 points. Must retain the added 3-handles
  and the SAME relative chunk, including the effect on other attaching data.
- B2S7 (L, 800–1600, shared with step 3): port the generic first cancellation theorem
  to the compact corner triad with modification supported off a fixed side collar,
  returning smooth Morse data, exact surviving indices and face/side equations.
  A topological product of an already cancelling 2/3 presentation is not this port.

## 5. Dual indices 4 and 5

EXISTS: `Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel.nativeHighPairCancelTarget_holds`,
`C/native_high_pair_cancel/source/NativeHighPairCancel.lean:65`; target in
`NativeHighPairTarget.lean:49–60` requires index 5/4 and a reversed-flow good pair.
`NativeHighPairPreservation.nativeHighPairOriginalMorseTarget_holds` in
`NativeHighPairPreservation.lean:148` preserves original native Morse/end data.
This is selected 5/4 cancellation on the physical-ended cylinder, not removal of
all 4-handles by trading or a result on arbitrary sided compact chunks.

MISSING B2S8 (L, 400–800): reverse the relative height and collars, use the full
low-index trading pipeline (including B1 for the opposite face), transport all
statements back and prove preservation of indices already removed. Only the
additional dualization/induction work is charged here; pair creation and circle
isotopy are shared.

## 6. Every operation relative to the product side

Partial support exists: native interior compact supports, end tangency, EqOn
outside supports; H6's final topological product even has an exact side formula.
But ambient-interior does not imply disjoint from the artificial side in W, and
membership preservation does not imply equality to its prescribed coordinate.
All B2S1–B2S8 must preserve one fixed side neighbourhood. This requirement is
included in their estimates, not hidden in an uncosted final adapter.

B3a/B3b extra (not B2 work): intrinsic handle attachments, regular cuts and the
same-height `OneTriad51`/`ChunkMorse` export remain open. Reserve an additional
L, 800–1600 lines, contingent on the whole relative Morse pipeline. This is not
an estimate for D1's separate handle slides, which were not checked as a route.

## Search evidence and limits

`B2S-search-hits.txt` records the requested keyword searches across C, integration,
Q and C3; scope names were then opened directly (several are directory names,
not Lean declarations). `B2S-cancel-files.txt` records the requested recursive
`RelativeCancellation|CancelPair|critical_swap` search under integration/research;
only the CrossA probe matched. This sparse integration mirror is not evidence of
absence elsewhere: the Q assembly and reference first cancellation were found
and read separately. Additional declarations/signatures and gap searches are
retained in `B2S-*.txt`.

The no-result conclusion is bounded: no suitable producer was found in the named
scopes, the searched worker sources or the inspected DG Morse library. It is not
an assertion that no uninspected file anywhere could contain relevant mathematics.
No internet or new primary-source interpretation was used. Probe 003 confirms the
actual frozen `RelTriad`, `Relative23`, `OneTriad51`, `ChunkMorse`, H1 types import.
