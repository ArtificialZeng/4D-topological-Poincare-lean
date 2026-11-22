# T4: Minimal Repairs & Canonical-Witness Requirements

All repairs preserve `Poincare4D.H345.poincare_of_all_named_leaves : H9Target.{u}` (`H345Leaves.lean:149`).

## 1. Confirmed Defects & Smallest Repairs

1. **`FinalBeltDataR4.plus` (`H3TargetR4.lean:173-175`, `H345Motion.lean:45`) — `IsEmpty (H5ReadR4 Pk H)` (`MHAFinalBelt`)**
   - *Cause*: Uses the unmodified flow `F.flow` on the unmoved ascending sphere `a_j`; any `B_i` connecting orbit `a_j → hB3 i k` is trapped below `M²_i` forever.
   - *Smallest repair*: Replace `FinalBeltDataR4.plus` with `AlongFlow Φ` on the **pushed/post-isotopy** belt, OR define `FinalBeltDataR4.plus` via a **conjugated/modified flow** `Φ_mod` (agreeing with `F.flow` outside `Bmove i` support and carrying `(A.bsys i).a` past the moved 3-handles `Bmove i '' d` into `M²_i`), matching `FinalBeltDataR4.minus` which already applies `Bmove (i+1)` before flowing. `H5ReadR4.toPortR4` and `H6` only consume `belt`, `belt_embedding`, `belt_level`, `honest`, and `final_pairing`, so `poincare_of_all_named_leaves` remains valid verbatim.

2. **`B3aTargetR2` + `B3bTargetR2` (`H2FStatementsR2.lean:63-80`, `H2FCollarsR2.lean:114-138`) — forces `Disjoint (twoTrace j) (threeTrace k)` (`MHAB3Traces`)**
   - *Cause*: `B3bTargetR2` asserts `twoTrace j = range (M.cut p).cell` and `threeTrace k = range (M.cut q).cell`, locking each handle cell inside its single-critical-value band `[below, above]`, blocking collar extension across intermediate critical values.
   - *Smallest repair*: Replace the literal range equalities in `B3bTargetR2` with **inclusion + center/core preservation**: `range (M.cut p).cell ⊆ M.core.canonical.twoTrace j` (or isotope `M.cut p` along the gradient collar up to `cuts 1`), keeping `final (twoCenter j) = p.val` and `final (threeCenter k) = q.val` (and `twoTrace`/`threeTrace` = the collared extensions in `M.core.canonical`). `blueprintR2` and `frame_morseProvenanceR2` do not read `B3bTargetR2` directly, so `poincare_of_all_named_leaves` is untouched.

3. **`LiveWholeMotionLeaf.support` (`H345Motion.lean:71`) — refuted by `offB` & `XSideR4.delta` (`MHALiveSupport`)**
   - *Cause*: Restricts `(I.b.Bmove i).support` to `K⁺` tubes only, contradicting `BsupportR2` (which adds `K⁻` tubes + `casson.support`) and refuting `offB` / `delta` outside `K⁺` tubes.
   - *Smallest repair*: Update `WhitneyActionR3.Bsupport` (or pass a revised port `WhitneyActionR4` into `H7SCarrierLeaves.localFiniteness_of_preExchange`, which ONLY uses `A.action.local_supports`, NOT `Bsupport`!) to use **`BsupportR2 Pk.d.base H.returns H.minusReturns I.b.Bmove`** (`H3TargetR2.lean:403`). Also align `LiveWholeMotionLeaf.boundary`/`.level` to `BSystemR2.casson_boundary`/`.casson_level` on the Casson half (`N i 1`) and `whitneyBoundary`/`level` on the Whitney half (`N i 7`), or require `casson` to preserve `N i 7` and fix `∂N i 7`.

4. **`H7S.flipEven = true` + `ExchangedSeamIncidence` + `ItineraryRemainder` (`H7SStatementsR2.lean:15-23`, `H7SItineraryR2.lean:16-19`) — orientation clash (`MHAH7SOrient`)**
   - *Cause*: `flipEven = true` + `first_start` + `physical_root` force `(S.Z i).upper ⊆ range bottom` for every even `i`, opposite to `H2FData.lean:55-66` (`lowerEnd = bottomFace`, `upperEnd = topFace` for even `i`), and `ExchangedChunkR4.side_chart_eq` locks `(C i).triad.upper ∩ side` to `(B.raw.z i).upper ∩ side`.
   - *Smallest repair*: Align `H2F` and `H7S` to ONE convention matching Freedman F:3568–3570 & 3637–3639: either (a) set **`flipEven := false`** (flip ODD chunks so flow runs `bottom → top` matching `H2F`'s even `lower = bottom`, odd `lower = top`), AND change `ExchangedSeamIncidence` to `x ∈ (Z i).upper ∧ x ∈ (Z j).upper` for even/odd seams, OR (b) explicitly invert even `(L.Z i)` in `H2F` (so even `Z i` has `upper = Z_i ∩ bottom`, `lower = (Z_i ∩ top) ∪ Fr`, matching `H7SModelChain` and `H3.EvenConvention`). Option (b) keeps `H7S` and `H3` unchanged if `H2F` defines `L.Z i`'s orientation explicitly!

5. **Existential & parameter traps (`H2LeavesAtR2`, `E1SelectionR2`, `E2IncidenceR2`, `Diagram106Labels`, `H345AfterH2`, `H67AfterH345`) (`MHAExistentialTrap`)**
   - *Smallest repairs*: (a) Add `H6ConsecutiveWindows F.windows` and `(L.Z i)` face/side orientation equations to `FrameChecksR2`; (b) extend `E2IncidenceR2` to cover `i = 0` (`D.slabs 0 s`, needed by `SlabLevelsR2`) and restrict Spec 5 inheritance (`H2FDiagramR2.lean:106`) to non-away slabs (`s ≠ 2 ∧ s ∉ range labels.away`); (c) fix `labels : Diagram106Labels` to a single named canonical constant `freedmanDiagram106Labels` (not a free argument of `poincare_of_all_named_leaves`); (d) tighten `I4PreservesInv123` to tails (`IsCompact (compactCompl X)`) and push `∃ b` inside `∀ X` in `I4GeneratorBatchConnected`.

## 2. Contracts Requiring a Named Canonical Witness Before Parallel Dispatch

Do **NOT** dispatch parallel workers on existential `Prop` leaves where downstream leaves depend on unexposed data. Name and freeze a canonical witness (data-returning `def` or shared record) BEFORE parallelizing:
1. **`Diagram106Labels`**: Fix ONE canonical `freedmanDiagram106Labels` before dispatching `E2IncidenceR2` and `H3aTargetR4`.
2. **`H1Output` / `AnchoredOutput seed`**: Already anchored once via `anchoredOriginalRealization seed`; expose a named canonical `O₀ seed : AnchoredOutput seed` (or keep `∀ O`, which works for H2).
3. **`H2Read O labels` (`FrameDataR2` + `VerifiedFrameR2`)**: **MUST be named/pinned** before dispatching `OwnH2LeavesR2` in parallel with `OwnH345Leaves` and `OwnH67Leaves`, because `H345AfterH2` and `H67AfterH345` depend on coherent `Windows` (`H6ConsecutiveWindows`), `Z i` faces/sides, `slabs 0`, and globally compatible `B`/`X` Morse heights (`FlowExportR3`).
4. **`H345Certificate C` (`JointDraft`, `PackageR4`, `H4ReadR4`, `H5ReadR4`)**: **MUST be named/pinned** (at minimum `JointExportR4` + `PackageR4` + `H4ReadR4` + `AnchoredH56`) before dispatching `H3`, `H4`, `H5`, and `H67` in parallel, because `H67AfterH345` cannot consume an arbitrary existential `H345Certificate`.
5. **Row 10 `Leaves F hQ`**: `source`, `markedStage`, `association`, `design` (`MeetingR4`), and `B6.TARGET` (derived via `actualAlphaRecognition_holds`) must be pinned sequentially/canonically before dispatching `branchFrontier`, `upperDiagonal`, `fullCollar`, `betaSeparation`, `betaProper`, and `B6.SOURCE`/`B8` in parallel.
