# Actual puncture tube-family boundary

**Compactness gives finite exceptions outside a chosen puncture chart, but does not remove the countable tail inside that chart.** The current S2 endpoint only needs absolute local-homeomorphism existence on the original puncture. The particular Lashof pp304–309 construction produces a countable locally finite omitted-center family and uses mutually disjoint, locally finite proper tubes to remove it. Nothing inspected reduces that construction to a finite family, nor proves that every possible S2 proof must use countable tubes.

This is a source/consumer audit only. No Lean proof, kernel gate, Git operation, or author-source modification was performed. The reviewer authored the separate recentering and enclosing-core modules; this audit does not provide independent acceptance of either. Source bytes, exact local paths and roles are locked in `SOURCE_READS.json`.

## Exact original S2 chain

1. In `OpenImmersionConsumer.lean:24`, `ActualPunctureOpenImmersionInput p` takes the original P=`({p}ᶜ : Set M)`, its connectedness/noncompactness/second-countability/metrizability, a continuous map to E4, and an actual tangent-to-pullback germ equivalence. It asks for `∃ g : P → E4, IsLocalHomeomorph g`. No prescribed nonempty X, fixed end, chosen disks, parameter family or original base-map equality appears in this output.
2. `noncompact_smoothing_of_open_immersion` at line36 chooses the constant zero base map, supplies the actual formal germ, invokes that still-explicit realization input, then pulls back the Euclidean smooth atlas. `exists_actual_puncture_smoothing_of_open_immersion` at line54 supplies the soft data from the original h,p. The actual formal-germ producer in `FormalImmersionPullback.lean` does not assert agreement with an end-chart differential on a protected end.
3. Thus the absolute/π₀-surjectivity case of Lees with X=∅ would suffice. It need not first establish arbitrary relative X or full parameter-horn realization. This is a reduction in the required scope, not a completed formal realization bridge.
4. Lashof printed p304 uses a countable locally finite coordinate cover with compact shrunk chart cores. On p305 it uses finite PL neighborhoods **within each Euclidean chart**, attaches handles below the top index, and omits small disks about the top-index centers. The retained maps and their differential homotopies are part of the induction. This does not assume or produce a global PL structure on P merely by choosing charts.
5. On p307 the centers form a countable sequence locally finite in the original working manifold (here P). Proper paths are chosen so only finitely meet each compact set. On p308(7), dimension≥3 permits choosing new mutually disjoint locally flat paths and disjoint normal tubes. These are newly chosen paths from the original centers, not straightening of arbitrary prescribed wild paths. P309 explicitly uses local finiteness of the tubes for the simultaneous omission isotopy. The p308 and p309 scans were visually checked as well as the OCR.

CX106's exact handoff and the later `ProtectedHandleAdjoining.lean` supply genuine local handle steps with compact-core and exterior control. They do not by themselves supply the full chart-stage top-index-omitted realization, its global formal/actual compatibility, or the original-center tube family. Those upstream spatial obligations remain separate from the family question reviewed here. A total regular horn-recovery source also has a stronger input than DS001's public conclusion of continuous time dependence and slicewise open embeddings; this audit does not conflate the two.

## The exact DS001 family consumer

The frozen `AnchoredTubeGeometry.lean` SHA is `d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`; TubeAssembly SHA is `bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`. Both are bound by the independent DS006 bank freeze recorded in the source manifest.

`RegularRayChart P 3` at AnchoredTubeGeometry:555 contains a genuine full ambient open embedding F, proper restriction to the whole closed halfspace, and the actual ray/axis equation. Its tube is closed in P and its center is F(1,0). The regular chart has no pairwise or family property.

The **sufficient original-center family output**, specialized to this original P and the actual omitted-center indexing, is:

```text
R : ι → RegularRayChart P 3
∀ i, (R i).center = b i                         -- original centers
∀ i j, i ≠ j → Disjoint (R i).tube (R j).tube
LocallyFinite (fun i => (R i).tube)             -- in P
```

This is an unproduced geometric output, not a new axiom or an input that closes its own obligation. `RayTubeChartFamily` at line515 stores actual per-tube charts with the last two properties. `exists_rayTubeChartFamily_of_regular` at line1892 consumes those properties; choosing the explicit family `chart i := (R i).toRayTubeChart` retains center equality definitionally. The existential theorem's public conclusion only gives tube equalities, so consumers needing the original centers should retain this explicit family or an explicit center equation.

`RayTubeChartFamily.toGlobalIsotopy` at line531 returns a continuous Ψ, identity at time0, open embeddings at each time, and time1 range missing its derived disks. `RayTubeChart.center_mem_interior_D` at line506 proves that each original center is inside the derived disk. By contrast, `FlatChartFamily` at TubeAssembly:3806, and hence `AnchoredFlatChartFamily` at AnchoredTubeGeometry:29, additionally require local finiteness of **chart domains**. Tube-local finiteness suffices for the RayTubeChartFamily consumer; there is no reason to silently replace it by the stronger domain condition or to assume either automatically.

If the chart-handle stage has already fixed actual omitted balls, center equality alone does not prove their containment in these derived disks. The stage must choose sufficiently small actual holes inside the produced disk neighborhoods, with its punctured extensions valid for that choice, or the tube producer must cover the original whole holes. P309's freely small disks explain the intended geometric coordination but do not fill this missing Lean compatibility. A theorem avoiding newly chosen disks about unrelated points is insufficient.

## What the seed, finite growth and recentering now supply

Conditionally on their exact accepted interfaces, the actual puncture seed supplies one regular chart, DS007 can put an original point (as a genuine finite-complex target) in its new positive image, and recentering makes that exact original point its center while preserving the whole new tube. This feeds the Unit-indexed DS001 consumer and gives a neighborhood disk about that original center. The seed's acceptance/provenance status remains its separate review; this audit does not upgrade it.

Repeating this construction for finitely many centers gives individual charts, **not a disjoint finite family**. Finite indexing makes local finiteness automatic, but pairwise disjointness still needs a producer. DS007 fixes a compact protection set; an entire previously built proper halfspace tube is noncompact. Compact protection therefore cannot simply be read as fixing all previous tubes or confining support to a chosen corridor. Recentring preserves a tube that already exists, so it cannot create disjointness between overlapping tubes. DS003's corridor theorem starts with a disjoint locally finite closed family and does not supply that missing starting family.

## Finite exceptions and the fixed-end shortcut

`FINITE_EXCEPTION_LEMMA.md` gives the exact mathematical statement and proof. For every open U⊂M containing p, M\U is compact **in P**, so local finiteness gives finitely many centers outside U. If the whole closed omitted balls are locally finite, only finitely many fail to lie wholly in U. The remaining centers/balls can still form an infinite tail accumulating at deleted p. The topology being used for local finiteness is P, not compact M.

An original puncture chart gives a legitimate smooth local model U\{p}. It does not show that the global partially constructed map already agrees with that chart on a whole end, or that its formal differential agrees there. To protect a smaller whole end, one would use a closed set X in P containing a punctured neighborhood of p. Then P\X has relatively compact closure. Every nonempty complementary component has compact closure in P. This violates the explicit noncompact-complement-component hypothesis of Lees/Theorem B (printed pp296–297 and p304), whether or not X qualifies for the closed locally flat branch. Thus the existing relative theorem does not license freezing that end and extending over only the remaining compact part. This is a failure of the proposed invocation, not an impossibility theorem about all alternative constructions.

## Smallest useful concrete-end task

The useful remaining task is **original-tail omission with explicit relative control**, not an arbitrary countable-support composition lemma. `END_TAIL_TARGET.md` states its precise endpoint and the DS001 geometric realization that would suffice. It works inside the known punctured Euclidean chart, keeps the original tail centers/holes, and must prove genuine proper escape, disjointness and local finiteness in P if tubes are used. Finite exceptions require their own genuine omission construction. The exact composition argument there shows how fixing the finite exceptional holes suffices, without cross-stage disjointness of the two tube collections.

This isolates a potentially narrower Euclidean-end route. Neither the required end-supported family/omission nor its compatibility with the finite exceptions follows from the finite-exception lemma, DS007 or the initial seed. No global smoothing, arbitrary compact engulfment, DET necessity, countable tube existence or Poincaré conclusion is asserted here.
