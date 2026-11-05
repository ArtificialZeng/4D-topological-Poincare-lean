# Next original Whitney label consumer

**Source diagnosis and proposed raw.** The first new proof is an actual meridional path comparison for the zero-parameter member of the retained compression-sphere family. The resulting paired label equality should extend to every parameter in the existing signed ball. Clean arcs on the original immersed sphere remain a separate geometric obligation.

## Same working space and old data

Use `X := ieSet T (T.children 1 w).1` with the original incoming instances. Keep `T/hT/w`, `F/g/OriginalImmersionWitness`, the old self-geometry and unit-plane packet, `d0/cap/aOriginal`, the actual `G'` and `Qc`, `χ/V/etaOld/e`, `oX/μ`, the original marked chart and circle, all widths and angle domains, the selected profiles, `eta/qUnit/qLower/qUpper/E`, and `etaSign/σUnit` when the common-unit producer has completed. For each fixed selection write `S_v := ActualMaskedCapSphereFeet.selectedSphere c G' χ κ β δ a b v`. The opposing source is **the original expanded disk** `closedBall (0:ℂ) R` with `gC y := g y.val`. The old mixed cut disk of radius `r` only indexes the continued residual labels. `E` enumerates the whole actual expanded sphere–disk source incidence. The expected input `actual_original_common_unit_ledger` was under proof at this source snapshot. The residual-sign theorem and all phase suppliers listed below already have actual objects. [Old exact residual assembly](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_global_residual_ledger/source/OriginalGlobalResidualMain.lean:95) [Common unit raw](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitFamilyTarget.lean:112)

Use the based group `FundamentalGroup X (gC y0)`. The actual reserved hit `E v none = (qUnit,y0)` supplies `S_v qUnit = gC y0` throughout the same family. Thus both whiskers can be constant at this same base, with the left endpoint cast by the actual hit equality. This also identifies the path component containing both whole sheet images. A future consumer restricted to a smaller open set needs an actual range proof for the meridional nullhomotopy in that set. In particular `U` from the parallel cap condition and `ActualDETLevelComponent.LevelComponent` from the other working-level construction have no established identification with this `ieSet`.

## Raw design

The code below specifies the new leaf type and the exact selected output. Use the namespaces and imports of the pinned sources. It is a proposed target for the next authorized writer to compile and freeze.

```lean
-- Intermediate original-chart leaf. Here i is the actual parent of w and k
-- its marked kink. The selected continuous sphere and its pointwise formula
-- are already supplied by fixedSelectedSphereProperty.
def originalCentralResidualPhaseNullityTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
    letI := lChartedSpace (ieFamily T i)
    letI := lIsManifold (ieFamily T i)
    ∀ (k : Fin (T.kinkCount 1 i)) (β : Circle) (d : ℂ → ieSet T i)
      (κ δ a b : ℝ),
      let c := ieMarkedChart T i hT k
      0 < κ → κ < TorusNeighborhood.collarWidth / 2 → κ < 1/4 →
      0 < δ → δ < Real.pi / 4 → fixedProfileFacts κ δ a b →
      (∀ z : ℂ, |‖z‖-1| < κ → d z = c (z,(β:ℂ))) →
      ∀ (S0 : C(CellBoundary 3,ieSet T i)),
        (∀ p, S0 p = twoLiftCompressionMap c d κ β
          (phaseClock δ b) (radialProfile a b) p) →
        ∀ x : sourceDisk, ‖x.val‖ ≤ 1-κ/2 →
          let qL := (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm x).val
          let qU := (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm x).val
          ∃ (hL : S0 qL = d x.val) (hU : S0 qU = d x.val)
            (P : Path qL qU),
            ((P.map S0.continuous).cast hL.symm hU.symm).Homotopic
              (Path.refl (d x.val))

-- This structure has an actual hit as its only geometric input.
def retainedUnitWhiskers {X : Type} [TopologicalSpace X] {R : ℝ}
    (S : C(CellBoundary 3,X)) (f : C(closedBall (0:ℂ) R,X))
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = f y0) :
    SheetWhiskers S f where
  base := f y0
  leftAnchor := qUnit
  rightAnchor := y0
  left := (Path.refl (f y0)).cast rfl hu
  right := Path.refl (f y0)

-- Here E is definitionally the existing expandedSphereHits equivalence once
-- S and f are bundled. Finite J comes from Qc.finite_pairs.
def selectedResidualWhiskerClause {X J : Type} [TopologicalSpace X] [Fintype J]
    {R : ℝ} (S : C(CellBoundary 3,X)) (f : C(closedBall (0:ℂ) R,X))
    (E : Option (Sum J J) ≃
      {p : CellBoundary 3 × closedBall (0:ℂ) R // S p.1 = f p.2})
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = f y0)
    (μ : J → ℤ) (σUnit : ℤ) : Prop :=
  let W := retainedUnitWhiskers S f qUnit y0 hu
  ∃ L : Option (Sum J J) → FundamentalGroup X W.base,
    (∀ i (p : Path W.leftAnchor (E i).val.1) (q : Path W.rightAnchor (E i).val.2),
      L i = whiskeredIntersectionLabel W (E i).property p q) ∧
    L none = 1 ∧
    (∀ j, L (some (Sum.inl j)) = L (some (Sum.inr j))) ∧
    (let sign : Option (Sum J J) → ℤ := fun
       | none => σUnit
       | some (Sum.inl j) => -μ j
       | some (Sum.inr j) => μ j
     ∑ i, Finsupp.single (L i) (sign i) =
       Finsupp.single (1 : FundamentalGroup X W.base) σUnit)
```

`originalResidualWhiskerPairTarget` should copy the entire `originalCommonUnitPairTarget` tree, replacing only the selected leaf with its extension. In the same old `∃ σUnit` scope and under the same `∀ v : ball 0 etaSign`, retain the complete old unit assertion and append `selectedResidualWhiskerClause S_v gC (E vi) qUnit y0 hUnitHit μ σUnit` using the retained hit equality. Here `vi` is the existing inclusion into the old `eta` ball. Use `Qc.finite_pairs.fintype` on the actual mixed-pair subtype `J := cutIndex cap g r` and local `classical` for the finsupp sum. This target retains all inputs `T/hT/w` only. Before the common-unit proof completes, the phase leaf and the residual part of label comparison can consume the already proved `originalGlobalResidualPairTarget`. Exact forgetting keeps the old witnesses and drops only the newly appended label clause. The additive group-ring expression uses the actual based group. The chronological label is `leftApproach.trans rightApproach.symm` as in the existing definition. No conversion to an assumed multiplication order is needed.

## Proof order

1. **Central meridian on the actual sphere.** For `x` in the deep disk choose `α : Circle` in its radial direction and use `α=1` when `x=0`. The literal latitude at height `h` has horizontal complex coordinate `sqrt(1-h^2) • α`. Use the unit-norm identity and the existing hemisphere inverse identities to identify both endpoints at heights `±sqrt(1-(‖x‖/capScale)^2)`. These endpoints include the poles. Cut the path at heights `±h*` satisfying `capScale * sqrt(1-h*^2) = 1-κ/2`. The inequality `b<1/2` puts `h*>1/2`. Between each old deep endpoint and its cut the cap radius is at most `1-κ/2`; the two legs therefore have the same cap trace in reverse order by the actual collar outer law.

   In the middle connector `r(h) := radialProfile a b h * sqrt(1-h^2)` has `|r(h)-1|<κ`. Use the existing profile bound on `[-b,b]`, and monotonicity of the outer cap radius on `[b,h*]` and its reflection. The chart source follows from `incoming_marked_chart_annulus` with `κ<collarWidth/2` and unit second norm. Let `z(h)=r(h) • α` and `B(h)=phaseBump κ z(h)`. A continuous real lift of the actual phase is `Φ(h)=phaseClock δ b h * B(h)` for `h≤0`, and `(phaseClock δ b h-2π)*B(h)+2π` for `h≥0`. The plateau has `B=1` near zero, and both cut endpoints have `B=0`. Thus `Φ` runs from `0` to `2π`. The chart formula is literally `c(z(h), β*phase(Φ(h)))`, by `jointCap` and `phase_sub_two_pi`. Contract the radial profile to 1 inside the same chart and interpolate `Φ` with the linear clock from `0` to `2π`. The moving base during radial contraction is the actual chart radial path with second coordinate `β`. It supplies the basepoint conjugacy. `incoming_marked_chart_unit` and `ieTor_val` identify the full terminal loop pointwise with `lineLoop (ieTor T i k) α β 0 1` precomposed by the ordinary circle parameter. Use `ieWLoop_null T hT i k α β`. Convert its actual free contraction to a based path nullhomotopy by the square along the moving base, then conjugate by the common deep cap leg. The only new geometry here is the native latitude/chart comparison and its true endpoint-stationary path accounting.

2. **Track the labels.** At zero, the retained `e 0 j` source coordinates are the old `j`, and negating zero gives the same opposing source for both signs. The two sphere source endpoints are exactly the old hemisphere inverses and lie in their deep cores. Apply the phase leaf with `d=cap` and the literal old `S_0` equation. Source simple connectivity is that of the actual `CellBoundary 3` and the convex original expanded disk. `whiskered_label_source_choice` therefore compares any source approaches. At zero take the upper sphere approach to be the lower approach followed by the meridional path and take the identical opposing approach for both. The based nullity of the mapped meridian gives equal labels by path-quotient composition.

   For a fixed `v` in the same signed ball and each `j`, use the actual continuous paths of the two retained hits as the parameter runs `t • v`. Left paths come from `qLower/qUpper`; right paths are the second coordinates of `e` at `t • v` and `-t • v`, restricted to the same expanded disk via their actual ledger equalities. The simultaneous equalities are the retained E equalities throughout, including zero. For each `t`, append the partial tracks at `s • (t • v)` to the fixed approaches at zero. Evaluate the left approach using `S_(t • v)`, and the right using the fixed `gC`. The resulting concatenated based loops depend continuously on `t` and have fixed base `gC y0` because `qUnit` is fixed. This gives equality of the actual label classes along the two tracks. The two source choices at the reserved hit may both be constant, so its label is 1. This route needs neither continuity of `E` as an equivalence nor continuity of a selected frame. For the signs use the old `-μ/+μ/σUnit` directly. The stated group-ring equality is the consequence of the paired label equality. Opposite integers alone would allow distinct group elements and a nonzero `single a 1 + single b (-1)`.

3. **Future clean arc geometry, separate scope.** For each nonzero parameter and `j`, use the actual `(qL,yL),(qU,yU)` from `E`. The exact needed output consists of `p : Path qL qU` and `q : Path yL yU` on `CellBoundary 3` and the same expanded disk, with `Injective (fun t => S_v (p t))`, `Injective (fun t => gC (q t))`, and each interior physical trace avoiding the whole common image `range S_v ∩ range gC`. This yields `ActualWhitneyCircle.CleanArcPair X` by the actual endpoint equations and physical injection. The arc-level endpoints are distinct because `v≠0` and the old physical enumeration is injective. Its whole-source exhaustiveness and physical injectivity also imply each hit has a unique source on each sheet, so neither chosen opposing endpoint belongs to the opposing self-pair projection. The opposing `g` arc can avoid the finite set of other mixed preimages and the finite self-pair projection inside the open expanded disk. Use finite-avoidance arcs through an actual open-disk-to-plane coordinate, with endpoints retained. On the sphere, finite avoidance on the abstract source only avoids other mixed preimages. It does not make the **mapped** path injective. Both caps can coincide outside the mask and the two radial legs above can retrace. A clean sphere arc therefore needs separate source-to-image control of each leg, the transition and all competing branches. The existing embedded-sheet `cleanSphereSheetArcsTarget_holds` and `signedWhitneyFillingsCoreTarget_holds` need global `Injective` and cannot supply this leaf. A simultaneous clean family additionally needs pairwise disjoint *physical* circle images. Disjoint source arcs do not imply that for an immersion.

   Once actual source-backed clean arcs are supplied, `genericWhiskeredSourceTarget_holds` gives the literal mapped arcs' path homotopy from the two proven equal labels. `whitneyCircleLoopAdapterTarget_holds` then fills the unchanged `circleMap A` by a continuous disk in this same `X`. Whole-sheet embeddings are unnecessary at this step because the chosen actual source arcs are already present. This is a continuous disk. Prescribed smooth corner germs, boundary cleaning of a filling, an independently prescribed Whitney framing with zero obstruction, and geometric moves each still need their own actual results. The meridional homotopy alone supplies no clean arc or framing condition.

## Prospective lease and builds

Use exclusive `research/git_codex/actual_original_residual_whisker_labels` after the current `actual_original_common_unit_ledger` author releases a completed parent. Use that whole environment plus the two new local paths. Current resolution already supplies the exact `IncomingMarkedCut`, `IncomingMarkedChartConsumer`, `WhiskeredLabelTarget`, `SimplyConnectedSourceComparison`, `SphereArcLift` and `WhitneyCircleLoopAdapter` objects. DS204 `GroupRingSignPairing` is also already present, but the explicit fixed pairing exchanges the two cap labels of each old `j`, so this proof does not need another pairing choice. First verify final providers after the completed parent freezes. No additional environment suffix is anticipated. The later clean arc scope can be independent and must leave the label witnesses unchanged.

Run the unchanged official guarded driver from the new scope. Freeze successful raw Target and full Literal with Root before suppliers. Compile `OriginalResidualWhiskerPhase`, `OriginalResidualWhiskerTracks`, `OriginalResidualWhiskerMain`, and `AuditOriginalResidualWhisker` after freeze. Each command has the form `/opt/anaconda3/bin/python3 environment/build.py MODULE`. Preserve the inherited 240-second, 8-GiB and 8-million-heartbeat limits, all attempts, all-owned/private/generated/actual-closure standard-three checks and exact source/receipt/first-provider binding.

## Selected source pins

The SHA-256 pins below are of the current files read for this specification. A receipt entry identifies the existing successful source/object binding where checked. The common-unit raws are contract evidence for a still-running parent at the time of inspection. No compile was run for this specification.

| Source | SHA-256 | Existing source/object receipt |
| --- | --- | --- |
| [OriginalCommonUnitFamilyTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitFamilyTarget.lean) | `f042f09dac82707f6e5e3d45628dbe749229bd0ec58cd56c03b12752d70397c6` | [OriginalCommonUnitFamilyTarget-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/build/OriginalCommonUnitFamilyTarget-002.json) |
| [OriginalCommonUnitTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitTarget.lean) | `6b896cee2e9c11fbb94a3b896dd91ad2d22906ba21e2aa9b44eea1c5a5adc6da` | [OriginalCommonUnitTarget-001.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/build/OriginalCommonUnitTarget-001.json) |
| [OriginalGlobalResidualMain.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_global_residual_ledger/source/OriginalGlobalResidualMain.lean) | `c7927aa72bde293c9c81becedacb273604e99326565842ecddac1aa40a0749e6` | [OriginalGlobalResidualMain-001.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_global_residual_ledger/build/OriginalGlobalResidualMain-001.json) |
| [OriginalExpandedLedgerFamilyTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_expanded_sphere_ledger_application/source/OriginalExpandedLedgerFamilyTarget.lean) | `f76c49a255f3a121e1e7933e5716d436c8c9cd13a680b65f4d51e5af5b14e8df` | [OriginalExpandedLedgerFamilyTarget-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_expanded_sphere_ledger_application/build/OriginalExpandedLedgerFamilyTarget-002.json) |
| [ExpandedSphereResidualTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_expanded_sphere_residual_ledger/source/ExpandedSphereResidualTarget.lean) | `29a0780b691529390f41e15837f1c408f42972fd32faac094472806afc54a710` | [ExpandedSphereResidualTarget-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_expanded_sphere_residual_ledger/build/ExpandedSphereResidualTarget-002.json) |
| [MaskedCapSphereFeetTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_cap_sphere_feet/source/MaskedCapSphereFeetTarget.lean) | `c9702fb1f94a69f00a21bbfef028451d786ac451f5cdede8a828918c01eb272f` | [MaskedCapSphereFeetTarget-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_cap_sphere_feet/build/MaskedCapSphereFeetTarget-002.json) |
| [CapPairingTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_pairing/source/CapPairingTarget.lean) | `90a5210546895bfb798fe39db2711cbf302bce12800e60dfb9b250c7e4a29d4c` | [CapPairingTarget-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_pairing/build/CapPairingTarget-002.json) |
| [CompressionProfilesTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_rounded_compression_sphere/source/CompressionProfilesTarget.lean) | `03cdf95f25a00ae314adfca167d54fd5cc9099991e5f02cc7f209e504d78c7bf` | [CompressionProfilesTarget-001.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_rounded_compression_sphere/build/CompressionProfilesTarget-001.json) |
| [JointCollarTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_native_compression_sphere_next_spec/source/JointCollarTarget.lean) | `2c4a3f1afd0cc7817bc70c0d5ad75ee7716149275d98713e46c764d248b6ceb5` | [JointCollarTarget-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_native_compression_sphere_next_spec/build/JointCollarTarget-002.json) |
| [JointCollarGeometry.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_native_compression_sphere_next_spec/source/JointCollarGeometry.lean) | `1ae1cdf3fba55c4b28517c06709b6317ccec031cd65cf4d56cdc0a416fc68fa1` | [JointCollarGeometry-006.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_native_compression_sphere_next_spec/build/JointCollarGeometry-006.json) |
| [TwoLiftTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/source/TwoLiftTarget.lean) | `0b57ca8e43856ebe8a8de185ed7776a58c1ae9efda48366872b6850ead96b3cd` | [TwoLiftTarget-001.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/build/TwoLiftTarget-001.json) |
| [TwoLiftGerms.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/source/TwoLiftGerms.lean) | `5603d5dea1d3071158037c977a9803f3aa2a240a016c51f448e50190eb626a4b` | [TwoLiftGerms-002.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/build/TwoLiftGerms-002.json) |
| [IncomingMarkedCut.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_incoming_native_cut_nullity/source/IncomingMarkedCut.lean) | `0df47438554198a87519cd1f2c77f4e504afdf7e016ed61a090cb0d96d438158` | [IncomingMarkedCut-001.json](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_incoming_native_cut_nullity/build/IncomingMarkedCut-001.json) |
| [IncomingMarkedChartConsumer.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_incoming_native_cut_nullity/source/IncomingMarkedChartConsumer.lean) | `559b6c780f43238d10a25067a2c80076e33f809d0b4a5ce345026bf7aaff0bf3` | [IncomingMarkedChartConsumer-001.json](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_incoming_native_cut_nullity/build/IncomingMarkedChartConsumer-001.json) |
| [IncomingWGenerator.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_incoming_native_cut_nullity/source/IncomingWGenerator.lean) | `a837163cba199f2334c4a6a41bdfa50c964ce60d2abe1d026c5f9e9718c4d878` | [IncomingWGenerator-001.json](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_incoming_native_cut_nullity/build/IncomingWGenerator-001.json) |
| [WhiskeredLabelTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/WhiskeredLabelTarget.lean) | `fbc7b1da03d4219913d54107ff359b2ce94e755c56552832bd965bfb1710e565` | [WhiskeredLabelTarget-001.json](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/build/WhiskeredLabelTarget-001.json) |
| [SimplyConnectedSourceComparison.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/SimplyConnectedSourceComparison.lean) | `5d732faed21072112918e4bad83a347421ff29d1824dcd4fc2cfdb06e6320e14` | [SimplyConnectedSourceComparison-003.json](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/build/SimplyConnectedSourceComparison-003.json) |
| [SphereArcLift.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/SphereArcLift.lean) | `9dda2759129a9a8c0d347e762632b18469c64540b60f07b590bbe627ac8ec388` | [SphereArcLift-002.json](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/build/SphereArcLift-002.json) |
| [WhitneyCircleLoopAdapter.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/WhitneyCircleLoopAdapter.lean) | `eefdf04066613c75aa45794a178047df6023c12a86f11f4ecbde99ef64c524a2` | [WhitneyCircleLoopAdapter-002.json](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/build/WhitneyCircleLoopAdapter-002.json) |
| [CleanSphereArcsTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/clean_sphere_arcs/source/CleanSphereArcsTarget.lean) | `0d02d96b554eb2b1b0dcbb58b100b156e6cbb4d381550688f3458642eccfa932` | [CleanSphereArcsTarget-001.json](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/clean_sphere_arcs/build/CleanSphereArcsTarget-001.json) |
| [SignedWhitneyFillingsTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/signed_whitney_fillings/source/SignedWhitneyFillingsTarget.lean) | `d8b6e7d4a97e4dfb1a4afe076ae9dcb9372cdd64ed10af5f06ec609164cff302` | [SignedWhitneyFillingsTarget-003.json](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/signed_whitney_fillings/build/SignedWhitneyFillingsTarget-003.json) |
| [SimultaneousSphereArcsTarget.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/simultaneous_sphere_arcs/source/SimultaneousSphereArcsTarget.lean) | `631d32ec5928439aa065571946c613b01dc5f11879cd88bf43e7a831cdeef25f` | [SimultaneousSphereArcsTarget-003.json](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/simultaneous_sphere_arcs/build/SimultaneousSphereArcsTarget-003.json) |
| [GroupRingSignPairing.lean](/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-204-group-ring-sign-pairing/GroupRingSignPairing.lean) | `7235ecf69c5041bbb363dc8a9bb76e14325f3de18e90b3928036404a99c03ad9` | [GroupRingSignPairing-002.json](/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-204-group-ring-sign-pairing/build/GroupRingSignPairing-002.json) |
