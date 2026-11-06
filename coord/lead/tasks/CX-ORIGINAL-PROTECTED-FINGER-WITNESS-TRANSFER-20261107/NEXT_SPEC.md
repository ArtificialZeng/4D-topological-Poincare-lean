# Terminal same-F original immersion witness after the Qt-protected cap finger

## Exact next raw and consumer

Proposed fresh `actual_original_qt_cap_finger_full_witness/source/OriginalQtCapFingerFullWitnessTarget.lean`. The production theorem retains the *complete* frozen input and output of `originalQtProtectedCapFingerTarget` (C `c82688e1373e788802995c308e42ab3602616f98`, I `18e57049484ee704e870ee209afed3347ee4c25c`). After the last finger field, still inside the scope of its actual same `G`, append

```lean
OriginalImmersionWitness T hT w F (G 1)
```

Retain the original output `OriginalImmersionWitness T hT w F g`, the old torus and all old/current lens, chart, radius, full mixed ledger and signed double fields. Do not choose a new `F`, an ambient replacement for `g`, or another cap homotopy. `G 1` is the terminal value of the existing finger, with no new homotopy or successful witness as input. Import the actual author-compiled cap-finger Core when accepted; the frozen target alone does not supply this theorem. The proof must invoke its actual supplier once, retain the original returned objects, and apply the helper below to the exact same tuple. The new raw/full literal may be generated from the existing full expansion by appending the exact new witness body (or by appending the named body to raw and a literal expansion of all its conjuncts to Literal, checked by `rfl`).

The existential `OriginalImmersionWitness` hides the native chart. Merely returning both old and new existence claims would not make the unchanged chart visible to callers. Add a noncircular explicit clause under the same terminal `G` if the unchanged chart is to be part of the precise interface. For every specified `ψ` satisfying the old chart clauses, return those same chart clauses for `G 1` with that exact `ψ`, together with the full `diskChartedC3` eventual equality from `G 1` to `g`. In the proof of the new witness itself, destruct the old witness once and reuse its literally obtained `ψ`. This distinguishes keeping the selected native chart from proving there exists some replacement chart. The exact clause can be a small separate named helper with its own full raw if extending the parent literal is cumbersome.

### Minimal helper inputs

Use original definitions and instances from `OriginalImmersionCapPairTarget.lean:24–70`, including `K := closedBall (0:ℂ) R = OriginalExpandedDisk T w`, `z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)`, `c := ieMarkedChart ...`, `neg := T.sign ...` and `Qt := c.toPartialEquiv '' unitTorus`. In a helper use the same `F,g` and their full actual old witness. Expose only the following existing finger fields with the exact same `G,Pmove` and `Q`.

- `IsCompact Pmove` and `Pmove ⊆ ball (0:ℂ) R`, latter via the existing `Pmove ⊆ aCap.source ⊆ ball 0 R`.
- `ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => G q.1 q.2)`, `G 0 = g`, and `∀ t : ℝ, EqOn (G t) g Pmoveᶜ`.
- `∀ t x, x ∈ K → Injective (mfderiv IPlane JFour (G t) x) ∧ JFour.IsInteriorPoint (G t x)`.
- `∀ t : ℝ, Disjoint ((G t) '' Pmove) (Q ∪ Qt)` from the full finger support condition. The already explicit `∀ t, K ∩ (G t) ⁻¹' Qt = K ∩ g ⁻¹' Qt` and protected-source germ can be used as exact projections. They are redundant for the helper: support disjointness at time `0` and time `t`, plus fixedness outside the support, imply full pointwise preservation of torus hits. The Qt image equality alone would not suffice for the marked source read or the fixed ball.

These are a proved consumer interface, not fresh top-level hypotheses in the end-to-end original cap-finger raw. No further geometric hypothesis is missing for this witness. The exact successful parent supplier must exist before invoking the final theorem.

## Implementation DAG and proof shapes

### 1. Destructure the original witness and produce terminal smoothness and support

Copy the original witness and destruct once as `⟨hF,hGlue,hRange,hgSmooth,hgRank,hgInt,hgCont,r₀,hr₀,hr₀K,hOldGerm,C₀,hC₀,hC₀R,hFar₀,H₀,hEnds₀,hFixed₀,hOutside₀,hQt₀,hMarked₀,hMarkedEnd₀,ψ,hψSource,hψCenter,hψFormula,hψDet,hψOldGerm,hψOldDiff,hψOldTrans⟩`. This is the exact tuple in `OriginalImmersionCapPairTarget.lean:24–70`, and `OriginalOpposingSelfCore.lean:34–88` gives the prior full constructor and marked-point proof. Use the same types and namespaces as that source. `OriginalDiskSourceTarget.lean:17` makes the disk identification with `K` definitional.

Set `g₁ := G 1`. `hGJoint.comp (contMDiff_const.prodMk contMDiff_id)` supplies its global `ContMDiff`; the shape is in `OriginalRelativeLensGeometryCore.lean:43–45`. Continuity is `.continuous`. Terminal rank on `K` is `(hGImm 1 x hx).1`. For the original **all-source** interiority clause, at `x∈K` use `(hGImm 1 x hx).2`; at `x∉K` use `Pmove ⊆ ball 0 R ⊆ K` to see `x∉Pmove`, `G 1 x = g x`, and the old all-source `hgInt x`. This avoids incorrectly extending the finger's rank or interior lemma beyond its actual domain.

`R>0` is `mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)`, as in `OriginalOpposingSelfCore.lean:38`. Choose compact support `C := C₀ ∪ Pmove`, inside `ball 0 (3*R)` by `Pmove ⊆ ball 0 R` and monotonicity of `ball`. For `z∉Pmove` get `g₁ =ᶠ[𝓝 z] g` using `hPCompact.isClosed.isOpen_compl.mem_nhds` and the actual `EqOn (G 1) g Pmoveᶜ`. For `z∉C`, compose with `hFar₀ z` to obtain the exact germ to the *same `F`*. Copy `hF,hGlue,hRange` unchanged.

### 2. Derive exact torus source preservation and a common fixed source ball

The old endpoint read gives `∀ z∈K, g z ∈ Qt ↔ z=z₀` by rewriting `g z ← H₀ (1,z)` and using `hQt₀ 1`. In particular `g z₀∈Qt`, since `z₀` comes from the literal subtype `originalDiskGluing ...` in `K`. The old marked endpoint alternatively provides the same point. Show `z₀∉Pmove` using `(hMoveAvoid 0)`, `(G 0) z₀ = g z₀` and `Qt ⊆ Q ∪ Qt`. For the Lean contradiction use `Set.disjoint_left.mp (hMoveAvoid 0) ⟨z₀,hInP,hAtZero⟩ (Or.inr hgQt)`, with `hAtZero := congrFun hGZero z₀`.

More generally the same proof works for **every** `z` with `g z∈Qt`; conversely `G t z∈Qt` implies `z∉Pmove` by `hMoveAvoid t`. Thus whenever either value lies in `Qt`, `G t z=g z` by fixedness, and `G t z∈Qt ↔ g z∈Qt` holds on the whole source. For the concatenation proof only the `K` restriction is needed and can also be obtained from the already supplied exact equality of `K`-restricted preimages. The center's absence from `Pmove` for the next ball is still derived from actual support at time zero, not from endpoint germs one time at a time.

`ball z₀ r₀ ∩ Pmoveᶜ` is an open neighborhood of `z₀`, by `hr₀` and compact-closed `Pmove`. Use `Metric.mem_nhds_iff.mp` to get `ε>0` and `ball z₀ ε ⊆` that room. Set `r := min (r₀/2) (ε/2)`. Then `0<r`, `r≤r₀`, and `r<ε`; use `closedBall_subset_ball` for the new closed ball contained in the room. Its `closedBall z₀ r ⊆ ball 0 R` follows from `closedBall_subset_closedBall (r₁ := r) (r₂ := r₀)` followed by old `hr₀K` (avoid naming radius arguments if local elaboration prefers `closedBall_subset_closedBall hrr₀`). Its disjointness from `Pmove` gives `∀ t z` in the new closed ball, `G t z=g z`. `g₁ =ᶠ[𝓝 z₀] F` follows from the already proved outside-support germ and `hOldGerm`. The ambient lemma `Qt` hits old `g` once does not by itself give a single common time-independent ball; the actual compact source support does.

### 3. Concatenate actual old and new homotopies on the whole source

Define the literal continuous map

```lean
let H₁ : C(unitInterval × ℂ, X) :=
  ⟨fun q => G (q.1 : ℝ) q.2,
    hGJoint.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
```

This restriction pattern is present in `actual_original_immersion_cap_pair/source/TopCellIsotopy.lean:99`. Its endpoints are `g,g₁` by `hGZero` and `rfl` after coercing `0,1 : unitInterval`. Use `hGFixed` on the smaller closed ball and outside `ball 0 (3*R)`, since support lies inside. Compose the newly proved torus iff with the old endpoint iff to get `∀ t z∈K, H₁(t,z)∈Qt ↔ z=z₀`.

Invoke **existing** `Poincare4D.ActualOriginalOpposingSelfTransversality.protected_crossing_homotopy_trans` (`actual_original_opposing_self_transversality/source/ProtectedCrossingHomotopy.lean:11–59`) with `F g g₁ hF hgCont hg₁Cont z₀ r₀ r R hrr₀ K Qt H₀ H₁ hEnds₀ hEnds₁ hFixed₀ hFixed₁ hOutside₀ hOutside₁ hQt₀ hQt₁`. It builds `ContinuousMap.Homotopy.trans` of the actual maps, retaining both endpoints, all-time same fixed ball and exterior, and all-time exact Qt fiber. No ambient extension or support on a source subtype is needed. If exposing the actual `trans` formula later, copy its witness definition; the current supplier exports its exact consequences.

Rebuild the stronger `OriginalSingleTorusIncidence` for all `t` and terminal map, using `TwoLiftOpposingLedgerTarget.lean:17–23` and the exact proof in `OriginalOpposingSelfCore.lean:59–78`. Let `q₀ := ((crossingAngles neg).1 : ℂ, -((-(crossingAngles neg).2 : Circle) : ℂ))` conceptually, but use the existing `hMarkedEnd₀.1` without manually simplifying the doubled sign. The new center has the same value as `F z₀` by the joined fixed ball, and `g z₀=F z₀` by the old endpoint and its fixed ball. If `c q = H(t,y)` for `q` in the literal unit torus, the concatenated `K` fiber forces `y=z₀`; equality of subtypes is `Subtype.ext`. The same center equality turns this into `c q = g z₀`, and `hMarkedEnd₀.2` forces the original torus coordinate `q`. Finally rewrite at time `1` by function extensionality and the joined endpoint `H(1,z)=g₁ z`. This preserves both the original torus parameter and original source parameter. It is stronger than setwise image preservation.

### 4. Retain the same native source chart and actual derivative witness

Reuse original `ψ`, its membership at `(1/8,7/36)`, exact center formula, original collar read over all `ψ.source`, and positive source determinant. They depend on the same original chart and none needs recomputation or a new chart producer. For the new map read, set `κ u := ((ψ (e2Prod u) : OriginalExpandedDisk T w) : ℂ)`. `ThirdCoreNativeTarget.lean:19–22` defines `nativeCrossing := e2Prod.symm (1/8,7/36)`, hence `e2Prod nativeCrossing=(1/8,7/36)` and `κ nativeCrossing=z₀` from the original `hψCenter`. `ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds hCenterSource)` is local continuity at that point. Compose with `e2Prod.continuous.continuousAt` and `continuous_subtype_val.continuousAt` to obtain `Tendsto κ (𝓝 nativeCrossing) (𝓝 z₀)`. Do not assume `ψ` globally continuous as a total function outside its source. `OriginalC3Germ.lean:32–35` gives the exact `simpa only [nativeCrossing,ContinuousLinearEquiv.apply_symm_apply]` at the center.

Pull back `g₁ =ᶠ[𝓝 z₀] g` via `Filter.EventuallyEq.comp_tendsto`. By unfolding `diskChartedC3` (`OriginalDiskNativeTarget.lean:21`), this is

```lean
diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g₁ y) ψ
  =ᶠ[𝓝 nativeCrossing]
diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ
```

Compose with old `hψOldGerm` for the exact original track. For differentiability apply `hψOldDiff.congr_of_eventuallyEq hSameChartGerm` in the proven orientation, as `OriginalDiskNativeMain.lean:53–54` does. For the actual native tangent isomorphism use **existing** `ActualOriginalC3TransverseAssembly.native_transverse_congr_germ` in `OriginalC3Germ.lean:49–71` with the same literal original torus patch, the old and new `diskChartedC3` maps on this same `ψ`, `0,nativeCrossing`, `hSameChartGerm`, and `hψOldTrans`. It transports the actual equality-certified tangent comparison and retains the same underlying linear isomorphism. It does not replace the torus patch, source chart, or orientation. A second application of `originalNativeGermTransportTarget_holds` would choose a chart afresh and is unnecessary. This step closes the only nontrivial local-chart implementation detail; it needs no smoothness of a generic `ψ` beyond what the old witness already supplies.

Pack all clauses in the `OriginalImmersionWitness` order, using exactly `r,C,H,ψ` from the above. Return this for `G 1` under the whole preserved cap-finger tuple. Run official Target/Literal then bounded Core/Main/Audit, check actual consumption of `originalQtProtectedCapFingerTarget_holds`, `protected_crossing_homotopy_trans`, and `native_transverse_congr_germ`, exact raw/full literal and owned standard axioms/safety. This note is source-based and does not report a new Lean compilation.

## What the direct result unlocks

The output is the exact original immersion input used by `originalOpposingSelfFromWitnessTarget_holds`, `originalOpposingTripleFromWitnessTarget_holds` and subsequent original `T/hT/w` consumers, with the final signed cap ledger still available. It supplies a genuine state transition for a future finite deletion invariant. A separate iteration contract must carry or rederive the current sphere-hit indexing and Whitney/corrected-data dependent on the changed cap, the surviving-hit complementarity, the required current arc/obstacle reads and a strict finite decreasing ledger. For example `D : ProtectedOriginalSignedBoundaryData S g R E ...` still depends on old `g`, while a second application refers to `G 1`; the new witness alone is not a producer of that full reindexed structure. The already proved exact pointwise sphere hits can help reindex `expandedSphereHits`, and survivors of the terminal mixed equality are outside `aCap.source ⊇ Pmove`, where the old cap germs can transfer complementarity. These are ingredients for the next theorem, not fields of `OriginalImmersionWitness`. Do not claim `OriginalCapReady` or the whole original joint framed family at `G 1`, original ambient-orientation signs, full finite clearing, prescribed embedded Whitney, DET or Casson standardness from this reconstruction.
