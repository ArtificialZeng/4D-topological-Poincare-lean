# Actual twist insertion: bounded dispatch contract and retained-family consumer

Status: **actionable split; midpoint retained-family bridge proved**. This packet does not prove either successor insertion/isolation theorem. Root dispatched those authors under `fe51c724a9e122f8c040127bcfb4460e127f930e` while this bounded specification was being completed.

## Actual suppliers and contract checks

- C2 native room: author `cd82fed1aebd93d5fdb23905ae47ce006c5c97d4`, `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_native_twist_room_full/`. Reuse `NativeRoomAssembly.actualNativeTwistRoomTarget_holds` / `FullRoomConsumer.exact_original_native_room_consumer`. Its ALL96 is supplier evidence, not a newly repeated audit here.
- C4 original fitting: author `e99356f069c71fb74669f10fcf56c0638de91d11`, `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_native_twist_fitting/`. Reuse `fullNativeTwistFittingTarget_holds` / `actual_native_twist_fitting_raw_consumer`. ALL63 is supplier evidence. `source/OriginalGermTarget.lean:30–42` gives the SAME original beta baseline formula on an OPEN V containing the entire rectangle, and the actual original beta equality on all three side germs.
- The record actually used is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/same_rich_collar_generic_disk/source/SameRichTarget.lean:76–119`. `B.smooth` is GLOBAL `ContMDiff IPlane JFour ∞ B.beta`; `B.rank` is required only on `planeCoordinates⁻¹' lens`. `B.boundary_clean` says every actual frontier point has a unique preimage in the ENTIRE lens. `B.compact_K`, `frontier_K`, `embedded_K`, `eq_open` retain a real embedded open collar. Thus source isolation needs no extra unique-preimage hypothesis.
- `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_matched_whitney_collar/source/RibbonSourceCoordinates.lean:42–49,65–93` supplies the genuine global source homeomorphism and smooth inverse: `lowerRibbonSource(σ,t)=(t,edgeScale(t)*σ)`, with `edgeScale(t)>0`. This is not an arbitrary source chart input.

Use `L=planeCoordinates⁻¹' lens`, `p₀=planeCoordinates.symm(diam(1/2))`, `x₀=B.beta p₀`, `R=Icc 0 1 ×ˢ Icc 0 2`, and

```
Ψτ,ε(u,v) = planeCoordinates.symm
  (lowerRibbonSource (ε*v, 1/2 + ε*(u-τ))).
```

For ε>0 this is a genuine global smooth source coordinate equivalence. Its inverse at z, writing `(σ,t)=lowerRibbonSource.symm(planeCoordinates z)`, is `(τ+(t-1/2)/ε, σ/ε)`. On L its inverse always has v≥0. This last fact is essential for the negative-band extension.

## C2: original-disk isolation, then exact collision ledger

Independent first raw producer, for SAME A/E/W/F/N/B and every open P⊂ℂ with p₀∈P:

```
∃ U : Set X, IsOpen U ∧ x₀∈U ∧
  Disjoint U (B.beta '' (L \ P)).
```

Produce this from the actual compact set `L \ P`: `L` is compact, P is open, B.beta is continuous, and `B.boundary_clean` at p₀ proves x₀ is not in that image. Its compact image is closed in the actual T2 space. No metric on X and no successful isolating room are inputs.

The useful concrete choice after producing `room : NativeRoom A E W F N B` is

```
Pδ = {z | |(lowerRibbonSource.symm(planeCoordinates z)).1| < room.delta ∧
          |(lowerRibbonSource.symm(planeCoordinates z)).2 - 1/2| < room.delta}.
```

It is open, contains p₀, lies in the retained `interior B.K`, and B.beta on Pδ is the SAME `room.chart ![t,0,σ,0]`. Feed the produced U to the existing fitting theorem; its output already puts both original baseline and both new rectangle images in U and `Ψτ,ε '' R⊂Pδ`. The order is Pδ → U → fitting ε; do not select a new smaller source region after taking U without reproving containment.

A later exact map consumer can take the literal map equations of C4's beta_new and prove that no new self-pair occurs. For points outside Pδ use U separation. For points in Pδ but outside the replaced rectangle, the old map is the chart baseline; after applying the genuine chart inverse it equals `patch sg q'` because q' lies outside R, has v'≥0, and one of the proved three-side germ conditions holds. Use the EXISTING half-plane injectivity of the same complete patch to compare q and q'. This is the concrete mixed-pair case; injectivity on R alone does not settle it. Since the original entire rectangle is similarly isolated and embedded, the exact selfPairs set on L should remain unchanged. Preserve their native derivatives near unchanged old double points before transporting transverse/pairs/no-triples conclusions. No arbitrary protected family is introduced.

For the first specified sheet, the exact source intersection ledger is

```
{z∈L | beta_new z∈range(normalSlice O T a)}
 = {z∈L | B.beta z∈range(normalSlice O T a)} ∪ {Ψτ,ε(τ,1/2)}.
```

The extra source is interior and was not an old sheet-intersection source. Its actual target value is `normalSlice O T a (room.sphere.chart (1/2, extraTransverse sg ε))`. C4 already proves the complete rectangle incidence `v=0 ∨ (u=τ ∧ v=1/2)`. Native transversality at the new crossing still requires transporting the actual invertible sheet-reading derivative through the source/ambient charts; it is not implied merely by that set equality. The sign of the native prescribed normal index is a separate task.

## C4: negative-band extension and actual global map replacement

Raw inputs: SAME original manifold/tubes/A/E/W/F/N/B and, if desired, an arbitrary genuine open target neighborhood U of x₀. Internally obtain room and fitting. Outputs: common τ, ε>0, V and the existing actual fitting/germ laws, and `beta_new : Bool → ℂ → X` satisfying:

1. GLOBAL `ContMDiff IPlane JFour ∞ (beta_new sg)` (hence global continuity); actual `mfderiv` injectivity and native interiority only on L.
2. For every q∈R, `beta_new sg (Ψτ,ε q)=nativePatch room τ ε sg q`.
3. On L outside `Ψτ,ε '' supportContainer`, equality with B.beta; equality at every original frontier point, including the bottom points and all vertices; actual OPEN equality germs at left/right/top of the replaced rectangle. Retain the literal old/new target points, not just their membership in a common image.
4. A compact GLOBAL support container inside `Ψτ,ε '' V` for the change. It may extend below the bottom; it is not required to lie in L. The L-restricted support is the original `supportContainer`.

The obstruction to naive pasting is explicit: `completePatch(u,v)` for v<0 generally differs from `straightBaseline(u,v)`. Even at v=0 their transverse derivatives generally differ. Thus replacing only the closed rectangle and retaining B.beta immediately below v=0 is not a globally smooth map.

A concrete constructive leaf is available. Choose η>0 and a smooth χ:ℝ→[0,1] with χ=0 for v≤−η and χ=1 for v≥−η/2. Define in actual Four coordinates

```
extendedPatch sg (u,v) = straightBaseline(u,v)
  + χ(v) • (patch sg (u,v) - straightBaseline(u,v)).
```

Choose η small enough that `[0,1]×[-η,0]⊂V` and every affine image of
`straightBaseline(u,v)+λ•(patch sg(u,v)-straightBaseline(u,v))`, for u∈[0,1], v∈[-η,0], λ∈[0,1], both sg, lies in `room.chart.source` (and U there if needed). This follows from compactness of `[0,1]×{0}×[0,1]`, continuity, and the actual bottom equality; it does NOT use convexity of an arbitrary chart source. Above zero, extendedPatch equals the original patch. Away from the middle horizontal interval or above v=1, it is the baseline by the actual germ theorem. Below −η it is the baseline by χ. Thus its difference has compact support inside V, after a small margin choice. Paste chart∘affine∘extendedPatch to B.beta through Ψ using the OPEN original baseline equality on V. Rank only on L uses v≥0, so interpolation below the bottom does not need to remain immersive.

Native interiority must be proved from the actual normal product/room or by fitting inside the genuine open native-interior locus; do not declare X boundaryless.

Do NOT output the old `ProtectedGenericDisk W.collar F N` with beta_new substituted. The old `eq_open`, `native_plane`, `native_complex` and fixed-collar homotopy conditions are incompatible with the changed bottom transverse jet. The old `OpenWholeCollar` retains a specific original lower ribbon formula; that formula has changed. A subsequent new collar/section construction must expose this fact, retaining unchanged corners, upper edge and original boundary VALUES. No new collar architecture is imposed by this packet.

## Missing generic other-sheet premise; real retained-family remedy

`TubeArcData` in `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whole_whitney_collar/source/WholeCollarTarget.lean:40–55` gives endpoint transverse meetings and separate membership of the full extensions in their respective sheets. `SmoothCleanArcPair` in `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/smooth_disjoint_sphere_arcs/source/SmoothSheetsTarget.lean:21–30` says the two SELECTED arcs meet only at endpoints. Neither record says an interior left arc point avoids the ENTIRE right sphere. B.boundary_clean concerns disk preimages, not sphere preimages. Therefore arbitrary A cannot silently supply

```
hOther : A.arcs.leftExtension (1/2) ∉ range(normalSlice Q S b).
```

With this single visible premise, intersect the actual disk-isolation U with the complement of the compact image of `normalSlice Q S b`. The other-sheet intersection source set then remains exactly unchanged. This is a corollary about this ONE specified sheet, not an arbitrary protected family.

The actual upstream remedy is already present: `SphereSheetArcConclusion` (`C3/clean_sphere_arcs/source/CleanSphereArcsTarget.lean:36–41`) retains avoidance of the WHOLE common image at every interior arc time. `smoothOriginalSheetsTarget_holds` (`C4/smooth_disjoint_sphere_arcs/source/SmoothMatchedSheets.lean:17`) outputs that statement for its same selected pairs. `smoothSignedBoundaryTarget_holds` and `transverseSmoothSignedBoundaryTarget_holds` (`C4/smooth_signed_whitney_boundaries/source/{SmoothSignedBoundaries,TransverseSignedBoundaries}.lean:18,15`) output `SignedFamilyGeometry`, whose per-pair first conjunct is precisely that retained conclusion (`C3/signed_whitney_fillings/source/SignedWhitneyFillingsTarget.lean:19–26`). This does not produce an oriented group-ring zero premise; it consumes the suppliers under their original hypotheses.

Our NEW actual proof `source/RetainedFamilyMidpoint.lean` discharges hOther from those outputs. `retainedSphereMidpointTarget_holds` uses `SphereSheetArcConclusion f g x y A.arcs.pair`. `retainedSignedMidpointTarget_holds` uses the SAME family's `SignedFamilyGeometry` and explicitly retains BOTH extension equalities to A, plus the actual pointwise `g u=normalSlice Q S b (cellBoundary3Sphere.symm u)` equation. It uses t=1/2, actual left_agrees, whole common-image avoidance and the literal sphere homeomorphism. No new arc is chosen, and no hOther or successful U is assumed. The right-extension equality is retained for the paired interface; this particular left-midpoint proof only needs the left one.

The matching fields must survive the original A assembler. If only arbitrary TubeArcData is passed downstream, that information has been forgotten and this consumer cannot reconstruct it. The frozen target contains explicit native manifold binders, and the expanded consumers are typechecked against both exact frozen targets.

## Delivery / limits

See `RECEIPT.json`, `SOURCE_PINS.json`, `SPEC.json` and `MANIFEST.json` for the final bounded compilation and source bindings. The initial Target001 namespace/ambiguous-name failure is preserved; Target002 was frozen before the proof. No supplier rebuild, whole bank hash, model launch, integration write or author-source modification was performed.

Only the small retained-family implication is newly proved here. C2 isolation and C4 global insertion, the new collar/canonical section, actual native index change/excision, prescribed Whitney framing, infinite Casson theory and DET remain outside this packet's proof claim. Original expert Freedman semantics: NOT_REVIEWED.

Final actual gate: Target002, Midpoint001, Consumer001 and Audit001 exit 0; **ALL9 / 3 mathematical modules / 2 internal / 0 private**, exact two target checks, std3 and safety pass. One accepted helper unused-section-variable warning. Peak live RSS 4,425,678,848 bytes, below the recorded 5 GiB cap; no watchdog fired.
