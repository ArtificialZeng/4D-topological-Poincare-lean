# Same original closed holes: exact next consumer

Status: read-only mathematical design audit, not a new proof or an acceptance receipt. The sole Lean run checks proposition types and existing API names; it declares no theorem or axiom. All author/peer sources, banks, Git refs and shared state remained unchanged. I authored OriginalCenterCompression and participated in PunctureClosedMargin; their status below is not a new independent review.

## Decision

The next independent geometric producer should be **locally finite simultaneous compression of the entire original chart balls, fixing their centers and the exterior of the original larger carriers**. It takes ordinary open neighborhoods of the centers, not a desired family or a desired homeomorphism. The original closed holes remain literally `B i := c i '' closedBall 0 1` throughout. Once a centered anchored family has been produced, use `W i := interior (A.toChartFamilyData.D i)` and conjugate its charts by this newly constructed compression. This makes the SAME original `B i` lie in the consumer's derived disks.

Do not repeat DS012 radialization, DS015 arbitrary-index stem/chart construction, or finite point movement. DS012 and DS015 now have actual author implementations, still subject to their own review/acceptance. Neither statement supplies whole-original-hole containment.

## What the actual consumer requires

`deepseek_ds006_peer/gate_01/sources/TubeAssembly.lean:3806` defines `LashofTubeAssembly.FlatChartFamily M k ι`. Its `hUlf` is local finiteness of the **entire open chart domains**; tube local finiteness alone does not fill that field. The coordinate maps are onto `ℝ × EuclideanSpace ℝ (Fin k)`, and the closed tubes are exactly the half-space preimages. The structure itself has no countability restriction. The actual source application only needs at-most-countable labels, including empty and finite cases.

`FlatChartFamily.toChartFamilyData` at 3830 manufactures its own disks from `modelDisc`; it does not accept the original holes. `FlatChartFamily.toGlobalIsotopy` at 3881 provides joint continuous `Ψ`, time-zero identity, slice open embeddings, and endpoint range disjoint from these manufactured disks. It does not by this signature assert a total `(t,x) ↦ (t,Ψ(t,x))` open embedding, a formal-immersion realization, or S2.

`AnchoredTubeGeometry.lean:29,101` adds prescribed centers and proves `A.p i ∈ interior (A.toChartFamilyData.D i)`. This is an actual neighborhood of each original center, but is not the set inclusion `B i ⊆ D i`. The conversion `RayTubeChartFamily.toAnchoredFlatChartFamily` at 2210 takes a separate `hUlf`; the closed-tube transport theorem does not erase that obligation.

The eventual exact output for original holes is:

```lean
∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ι,
  (∀ i, A.p i = b i) ∧
  (∀ i, B i ⊆ A.toChartFamilyData.D i)
```

This is a **target**, not an unconditional theorem asserted here. Here `P` is the same original puncture, `b i = c i 0`, and `B i = c i '' closedBall 0 1` are the original holes. An actual hypothesis giving their collar charts is necessary: an arbitrary closed subset with a named center is not a chart ball. No new holes may replace these sets.

## Current upstream: actual statements and remaining acceptance

1. `OriginalCenterCompression.exists_original_center_compression` is a genuine original-space producer from an injective locally finite point family, an open nonempty end region and finitely many centers outside it. It supplies a compactly supported homeomorphism sending all centers into that region and fixing already-good centers **as points**. It neither compresses the original closed holes nor fixes neighborhoods of all good centers. Its four new sources have independent peer evidence; this report does not re-run or upgrade that acceptance.
2. `CountableRadialSelection.exists_disjoint_positive_stems` chooses new points in prescribed open coordinate neighborhoods. Alone it does not relate those points to the original centers by an ambient map. This earlier gap now has an actual author implementation: exact DeepSeek commit `7857af74`, `AmbientRadial.lean:487`, `DSTubeModel.exists_ambient_radialization_core`. For the ORIGINAL `q : ι → P0`, `[Countable ι]`, injectivity, singleton LF and `‖q i‖ < 5/16`, it returns ONE `H : P0 ≃ₜ P0` with all four outputs: exterior fixed for norm ≥5/16; transformed centers still below5/16; disjoint whole positive rays; finite positive norm superlevels. Its peer review is in progress; it must not be listed as unimplemented or accepted prematurely. The exact theorem body, not just its name, was inspected at that commit.
3. DS015 `GenericPuncturedRayFamily.exists_regular_ray_family` (`sources/GenericPuncturedRayFamily.lean:156`) accepts arbitrary-index radial points with finite positive superlevels and positive-ray separation and returns centers unchanged, **whole** `range F i ⊆ {‖x‖ < 3‖q i‖}`, disjoint whole ranges and whole-range LF. `exists_anchored_family` at203 directly populates the literal anchored structure, including `hUlf`, for the same labels and same `q`. The source read in deepseek-6 has SHA `3180feed35c5ea59f544bf982fc74293fcdd502fc004890ad8d8466432c90ec6`; its report says author kernel/provenance pass pending peer. Its historical31-owned author audit is not a fresh run by this audit.
4. `PunctureClosedMargin.transportRegularRayChart` actually preserves the whole half-space properness through the ORIGINAL chart `u`, using a closed margin. `transport_family_geometry` explicitly concludes only tube LF/disjointness. However `locallyFinite_transfer` is already a theorem for **arbitrary sets**, so one applies it to `range (R i).F` if the whole ranges have a common bound. DS012+DS015 give exactly this: `‖q i‖ < 5/16` implies every point of every whole range has norm `< 15/16`, hence `≤1`. Use common margin `R=1`; the actual closed embedding into the original puncture then transports full-domain LF. Disjoint full domains transfer by injectivity, and the transported literal `F` has precisely that full range. Thus there is no mathematical need to weaken the family goal to tube-only LF. PunctureClosedMargin's independent peer is pending in this audit; its author result is not upgraded here.

The combined center/family assembly still needs its literal consumer proof: original center compression → original-chart inverse coordinates → reviewed DS012 → reviewed DS015 → same original puncture transport → pullback by the center correction. Those are finite interface/composition obligations, not an additional missing normal-tube hypothesis. The independent whole-hole producer below can proceed in parallel, without importing any pending DS012/015 source.

## One bounded executable next signature

Use `E4 := EuclideanSpace ℝ (Fin 4)`. For arbitrary `ι` and a Hausdorff topological space `M`, the following proposition is type-correct on official Lean4.35; see `SignatureChecks.lean` and `signature-check.json`.

```lean
∀ {M ι : Type*} [TopologicalSpace M] [T2Space M]
  (c : ι → OpenPartialHomeomorph E4 M)
  (hc : ∀ i, Metric.closedBall (0:E4) 2 ⊆ (c i).source)
  (hsep : Pairwise (fun i j => Disjoint
    (c i '' Metric.closedBall (0:E4) 2)
    (c j '' Metric.closedBall (0:E4) 2)))
  (hLF : LocallyFinite (fun i => c i '' Metric.closedBall (0:E4) 2))
  (W : ι → Set M) (hW : ∀ i, IsOpen (W i))
  (hcenter : ∀ i, c i 0 ∈ W i),
  ∃ H : M ≃ₜ M,
    (∀ i, H '' (c i '' Metric.closedBall (0:E4) 1) ⊆ W i) ∧
    (∀ i, H (c i 0) = c i 0) ∧
    (∀ i, H '' (c i '' Metric.closedBall (0:E4) 2) =
      c i '' Metric.closedBall (0:E4) 2) ∧
    (∀ x, x ∉ ⋃ i, c i '' Metric.closedBall (0:E4) 2 → H x = x)
```

Suggested eventual theorem name: `exists_locallyFinite_original_ball_compression`. It is not declared/proved in this audit. Countability, a metric or a global PL structure on `M` are unnecessary for this local-chart pasting statement. The actual puncture application may retain its stronger existing hypotheses. The whole-family moved closure will generally NOT be compact for infinitely many holes; only each local moved closure is compact. Do not add a false global compact-support conclusion.

The two collar radii encode real data, not fitted target data: the original hole is the radius1 closed ball in its ORIGINAL chart and the radius2 larger carriers are pairwise disjoint/LF. If existing handles only give variable collars, rescale each given chart and explicitly identify the original hole; do not silently normalize an arbitrary hole to radius1 without that equality.

## Concrete proof using existing tools

For each i, `c i` is continuous on its open source containing the closed radius2 ball. Since `c i 0 ∈ W i`, choose `0 < ε i < 1` with `c i '' closedBall 0 (ε i) ⊆ W i`. This uses only continuity at0 and a smaller closed ball inside the actual open preimage.

The actual reference `DifferentialGeometry.Topology.ClosedBall.RadialCompression.lean:93` supplies:

```lean
DifferentialGeometry.Topology.exists_radial_compression_supported
  (δ := ε i / 2) (ε := ε i) (R := 1) (S := 3/2)
```

It constructs a global Euclidean homeomorphism, fixes norm≤ε/2 (in particular0), maps the ENTIRE closed unit ball into the ε-ball, and fixes every point of norm≥3/2. This theorem has an explicit three-radial-stretch construction and genuine inverse; it assumes no desired homeomorphism. We do not need a newly invented PL radius profile. The source's imports include `Mathlib.Tactic`; a future gate must deliberately select a complete accepted old bank or rebuild the minimum original reference closure, not accidentally replace its imports or silently trust a current source/object hash. This audit only read its exact source. It is already a mathematical dependency of the internally reviewed p1/p2/p3 model self-compression packages; one observed inherited source/object pair is recorded in `evidence.json`, without upgrading it into a fresh compilation receipt here.

Because the map is identity outside radius3/2, it preserves the actual chart source: any allegedly escaped point would contradict injectivity and fixation of its image outside that source (which contains closedBall2). Restrict the actual Euclidean homeomorphism to `(c i).source`; use `(c i).toHomeomorphSourceTarget` to conjugate it to `(c i).target`. The compact moved set is inside the image of closedBall(3/2), which lies in the actual open target. Then use the existing accepted exact API:

```lean
DifferentialGeometry.Topology.extendHomeomorphOpen
  hU hK hKU e hfix
```

or `exists_homeomorph_extension_of_isOpenEmbedding` on the open chart-subtype embedding. Its last output is actual image equality for EVERY subset, so the original closed-hole image is tracked, not inferred from centers. `exists_homeomorph_extension_of_compact_moved_closure` is also available and type-checked in the existing bank (the shorter explicit-compact-set version suffices).

For the infinite family, put `C i := c i '' closedBall 0 2`, `O i := c i '' ball 0 2`. Every C_i is compact/closed, O_i is ambient open since the ball is inside the chart source, and `C_i ⊆ O_i ∪ c_i''sphere 0 2`. Take the closed cover indexed by `Option ι`: `some i ↦ C_i` and `none ↦ (⋃i,O_i)ᶜ`. This cover is locally finite (the original LF family plus one set), and covers M. The local maps and inverses preserve C_i and are identity on its intersection with the exterior piece; support radius3/2 makes this equality immediate on that overlap. Distinct C_i do not overlap. Both forward AND inverse seam equations must be proved. Apply the actual Mathlib `Homeomorph.liftClosedCover` (name/type checked), using the same closed cover on the target. This gives a real global homeomorphism and its inverse, not an infinite composition with unproved convergence.

A meaningful nonempty calibration is `M=E4`, singleton label, `c=id`, `W=ball 0 (1/4)`: the entire ORIGINAL closed unit ball must move into that small ball while0 remains fixed and the map is identity at all norm≥3/2. Empty labels should give identity. These are later proof/consumer checks, not theorems proved here.

## Exact last consumer, preserving the holes

Let A be the independently produced centered anchored family on ORIGINAL P, with `A.p i = c i 0`. Let H be the new compression with `W i := interior (A.toChartFamilyData.D i)`. Set

* `A'.U i := H ⁻¹' A.U i`;
* `A'.T i := H ⁻¹' A.T i`;
* `A'.φ i := (homeomorphism induced by H on the source subtype).trans (A.φ i)`;
* `A'.p i := c i 0`.

Homeomorphism preimages preserve full-domain LF, closedness and pairwise disjointness. The center normalization follows from the actual H(center)=center. Unfolding the existing coordinate definition must prove **exactly** `A'.toChartFamilyData.D i = H ⁻¹' A.toChartFamilyData.D i`. The produced containment `H '' B i ⊆ interior(D i)` then yields SAME `B i ⊆ D'_i`, not newly selected smaller holes.

Equivalently the actual p309 output is conjugated as `Ψ_orig(t,x) := H.symm (Ψ_A(t,H x))`. If its endpoint entered original B_i, applying H would contradict avoidance of D_i. Time0 remains literally identity and every slice is an open embedding. This provides the real omission consumer for the SAME original holes. It is not a claim that H itself omits a nonempty set: H is surjective, the final Ψ is not.

If a protected set X is to stay fixed, add the explicit geometric premise `Disjoint X (⋃ i,C_i)` and use exterior fixation; do not infer it from center avoidance alone. This bounded absolute producer does not assert the larger relative spatial-globalization theorem.

## Source correspondence and parallel boundary

Primary source: Lashof, *The immersion approach to triangulation and smoothing*, printed305 (top-dimensional handles and their omitted small disks), 307 (the original countable locally finite centers), 308 (normal tubes containing a small disk about each point), 309 (simultaneous isotopy). Local text path is `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`, lines725–869, especially735–739,781–790,849–861. The source does not justify replacing already omitted holes by arbitrary new disks while retaining a partial realization unchanged on the added annuli.

Proposed ownership boundaries: DeepSeek retains DS012 and DS015; their independent peers check those frozen sources. The center/family plumbing may be assembled separately after acceptance, including whole-range margin R=1. The next Codex geometry scope should own only whole-original-ball compression plus its explicit conjugation/containment consumer, with no rewrite of DS012/015 or PunctureClosedMargin. Do not start a global regular-family proof or re-do finite-point movement inside that scope.

This removes a real geometric interface once proved. It does not prove original arbitrary compact engulfing, locally flat disjoint tubes for arbitrary manifolds, a general relative end theorem, the global formal-to-actual realization, or S2.

## Actual checks and limitations

`SignatureChecks.lean` was run once unsuccessfully because the reader omitted the explicit Mathlib ball-homeomorphism import; that source/log is retained. The corrected reader imports it and exits0 on official4.35, checking the two proposition types and exact existing names. It emits five expected unused-binder warnings because a `#check` proposition does not use hypothesis proof terms in later binder types. No proof body was created; no all-owned proof audit, independent theorem acceptance, or new model call is claimed. The radial-compression reference was read, not fresh-compiled in this audit. Full source hashes and exact DS012 Git blob attribution are in `evidence.json`.
