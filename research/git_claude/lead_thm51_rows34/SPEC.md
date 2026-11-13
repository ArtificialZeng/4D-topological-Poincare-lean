# SPEC — rows 3 and 4 of Freedman's Theorem 5.1 on the corrected carrier

LEAD-CL-THM51-R34, 2026-11-13. Design author: Claude, under the lead. **This is a design.** No reembedding theorem,
no Lemma 4.2 conclusion and no row of Theorem 5.1 is proved here. The original `poincare_4d_topological` is INCOMPLETE.

Labels. **COMPILED**: an official Lean 4.35.0 build in `build/` elaborated it. **ARGUED**: my reading of the source or my
judgment; not checked by Lean. Source: `freedman1982.txt` (OCR); "p. N l. K" is the printed page and the line of that file.

Carrier (fixed by revision 3, not chosen here): `PlacementContractR3.Stage T m`, the union of the literal `nodeBlock` images of
levels `0..m`; `Spines T m`; `lowerSpine D j` = cores of levels `0..j` and connecting cylinders of levels `< j`. Freedman's
stage `k` is our level `k-1`: `T₃ = Stage T 2`, `C₁₋₂ = lowerSpine D 1`, `C₁ = lowerSpine D 0`, `T₆ = Stage Q 5`.

Modules (namespace `Poincare4D.Thm51Rows34`): `R34Carrier` (C), `R34Row3` (R3), `R34Row4` (R4), `R34Instances` (I),
`R34Transfer` (X). C, R3, R4 are frozen (`TARGET_FREEZE.sha256`).

## 0. Three decisions the lead should know first

1. **Which spines.** `lowerSpine D j` depends on the cylinders in `D`. The row-3 targets are stated for
   `carriedSpines T m` (accepted `blockSpine` cylinders, accepted generator edges; C l. 52). `carriedSpines` is a
   PROVISIONAL copy of the row-2 wrapper (the reviewer's probe 006); replace it by the official wrapper when that lands.
   The row-4 targets quantify over `G : GeometricTower Q m`, whose `G.spines` is an ARBITRARY `Spines`. These two do not
   meet: row 3 gives nothing for a `G` whose block cylinders are not the accepted ones. Either `GeometricTower` pins
   `spines.block = blockSpine` (my recommendation; one extra equation field upstream), or row 3 must be proved for every
   `BlockSpine`. This is not resolved here.
2. **Free basis not represented.** Freedman measures `π₁` by intersection words with the dual 3-manifolds `{X, Y's}`
   (p. 386 l. 1245–1265). Nothing here represents `X`, the `Y`'s, or a free basis. What the later proofs consume is
   stated directly instead: the `π₁` isomorphism, the nullity of the linking circle of `C₂`, and the nullity of both
   generators of `τ₂`. Theorem 4.2 (3) and the `π₁(V − C₁)` computation of p. 391 l. 1458–1471 do use the word calculus;
   they have no faithful substitute here beyond `NoLinking`.
3. **No tower can be fed to the row-4 targets today.** They take `GeometricTower`, which needs a `SmoothStage`
   (rounded atlas with `boundary_eq` and `block_charts`); no term of `SmoothStage` exists for any tree. So all new
   records are parametrized by `(T, Spines)` only, and smoothness is a predicate (`InternalTower.IsSmooth`).

## 1. Row 3 against the source

| # | Source sentence | Lean object | Status |
|---|---|---|---|
| 3.1 | p. 385 l. 1218–1221: `C_{a–b}` = cores at levels `a..b` union the mapping cylinders; spine of `T_{a–b}` | `PlacementContractR3.lowerSpine` (existing); `coreIn`, `coreIn_subset_lowerSpine`, `lowerSpine_mono` (C l. 123, 126, 91) | COMPILED |
| 3.2 | p. 387 l. 1273: the space `T₃ − C₁₋₂` | `SpineComplement D j` (C l. 101), here `D : Spines T 2`, `j = 1`; same set at every stage: `stageMap_lowerSpine`, `complementStageMap` (C l. 78, 111) | COMPILED |
| 3.3 | p. 387 l. 1273: "is a free group with dual generators `{X, Y's}`" | — | MISSING (decision 2) |
| 3.4 | p. 386 l. 1262–1265: `X = S × [0,1)`, `S` a Seifert surface for `∂C₁` | — | MISSING. In the zero-kink tower the detecting map exists: `ZeroKinkCoreComplement.normalRead`, `winding_meridian`, `meridian_homotopic_iff` |
| 3.5 | p. 387 l. 1274: `π₁(T₃ − C₁₋₂) → π₁(T₃ − C₁)` is an isomorphism | `spineInclusion` (C l. 105); target `lowSpinePi1Target` (R3 l. 236) | statement COMPILED, UNPROVED here; proved on the earlier carrier, see §3 |
| 3.6 | p. 388 l. 1310–1312: "a small linking circle to `C₂` is already null homotopic in `T₃ − C₁₋₂`" | `linkingCircle T m d hd v` (R3 l. 58); `CircleFilling` (R3 l. 50); target `secondMeridianNullTarget` (R3 l. 230) | PROVED for trees without terminal vertices: `secondMeridianFilling` (X l. 122), COMPILED. Target itself (weaker hypothesis) UNPROVED |
| 3.7 | p. 377 l. 888–890: the distinguished torus | `distinguishedTorus T m d hd v k` (R3 l. 101): `‖z‖ = normalRadius`, `‖w‖ = normalRadius + gap/2` in the literal plumbing chart; equals the earlier `ThreeStageMeridian.facePatch` torus (ARGUED: same formula, circle instead of angle parameters) | COMPILED definition |
| 3.8 | p. 388 l. 1321: "`τ₂` is disjoint from the dual 3-manifold … so `π₁(τ₂) → π₁(T₃ − C₁₋₂)` is zero" | `torusOffTarget` (R3 l. 244); in `Row3Output`: `torus`, `torus_eq`, `compression`, `dualCap` (both generators bound disks) | UNPROVED. `torusOffTarget` is ARGUED plausible, not verified: prove it FIRST (if false, `Row3Output` is empty) |
| 3.9 | p. 388 l. 1313–1316, Lemma 4.2 hypothesis: `d` meets `τ` transversely in one point | `torusMeetsOnceTarget` (R3 l. 250): exactly one parameter of `τ₂` lies on `lowerSpine D 2` | UNPROVED, ARGUED plausible (earlier work: "the generator core curve meets the face-B torus exactly once"). Topological single point only; transversality MISSING |
| 3.10 | p. 388 l. 1317–1318: "Use a null homotopy of one generator of `τ` to surgery `τ` into an immersed sphere" | `TorusCompression τ` (R3 l. 139): `phase`, `cap`, `cap_boundary`; the sphere is DEFINED: `TorusCompression.sphere : C(CylinderSphere, X)` (R3 l. 201), side = torus cut along `τ(·,phase)`, both ends = `cap` | COMPILED |
| 3.11 | p. 388 l. 1318–1320: extra intersections "come in pairs of opposite sign with a Whitney loop homotopic to a dual generator of `π₁(τ)`, thus homotopic to zero" | pairs are explicit in the model: `(z,0)`, `(z,1)` with `cap z ∈ d`; the Whitney loop is a conjugate of `w ↦ τ(u,w)`; its null homotopy is `Row3Output.dualCap` | data COMPILED; the STATEMENT "algebraic dual" (signs, pairing) is MISSING: it needs orientations, hence the smooth structure |
| 3.12 | p. 388 l. 1321–1324: "Lemma 4.2 replaces `τ₂` with an algebraic dual to `C₃⁰` in `T₃⁰ − C⁰₁₋₂`" | `Row3Output D` (R3 l. 216); target `row3OutputTarget` (R3 l. 255) | UNPROVED |

Row-3 existing suppliers and where they attach.
- `ZeroKinkCoreComplement.wholeCoordinates`, `mem_core_iff`: used (COMPILED) to coordinatize the zero tower
  (`coords`, `lowerSpine_zero_coords`, I l. 88, 306). `complementCoordinates`, `polarCoordinates`, `winding_meridian`,
  `meridian_homotopic_iff`: not consumed by a new statement; they show the linking circle of `C₁` has infinite order in the
  zero tower, i.e. `CircleFilling D 0 (linkingCircle … 0 …)` is EMPTY there (ARGUED; an S proof). This is the soundness
  check that `CircleFilling` is not trivially inhabited.
- `GeometricDualMeridian.loop_nullhomotopic`, `normalMeridian_nullhomotopic`: consume a GEOMETRIC dual
  `f : C(Sphere, M)` with `∀ x, f x ∈ S ↔ x = p`. Row 3 produces only the surgered (algebraic) sphere on
  `CylinderSphere`. Two things are missing between them: `CylinderSphere ≃ₜ Sphere` (S), and Lemma 3.1 (row 4).

## 2. Row 4 against the source

| # | Source sentence | Lean object | Status |
|---|---|---|---|
| 4.1 | p. 385 l. 1216–1217: all imbeddings satisfy `∂T_m ∩ ∂T_n = ∂⁻T_m = ∂⁻T_n` | `InternalTower Q m T n` (R4 l. 40): `into`, `embedding`, `rootKinks_eq`, `root_eq` (pointwise `∂⁻`), `boundary_meet` | COMPILED. `root_eq` is pointwise and needs equal root kink counts: stronger than the sentence, justified because `C₁` agrees in 4.1–4.4 (ARGUED) |
| 4.2 | (agreement) `C⁰₁₋₂ = C¹₁₋₂`, `C⁰₁₋₃ = C¹₁₋₃` (l. 1225, 1230, 1236, 1243) | `InternalTower.Agreement D D' j` (R4 l. 55) | COMPILED predicate |
| 4.3 | (π₁-negligibility) `π₁(T⁰ − T¹) → π₁(T⁰ − C₁⁰)` iso (l. 1227, 1231, 1237, 1244) | `Outside`, `outsideInclusion`, `Negligible` (R4 l. 59–67) | COMPILED predicate. I ADDED `PathConnectedSpace (T⁰ − T¹)`: Freedman's isomorphism is between connected spaces (ARGUED) |
| 4.4 | Thm 4.2 (3) no linking `C₁` (l. 1232–1233) | `upperPart`, `NoLinking` (R4 l. 48, 77) | COMPILED predicate; FREE homotopy version, weaker than a subgroup inclusion (decision 2) |
| 4.5 | Thm 4.3 (3) nullity (l. 1239) | `Nullity` (R4 l. 72) | COMPILED predicate |
| 4.6 | Theorems 4.1, 4.2, 4.3, 4.4 | `theorem41Target … theorem44Target` (R4 l. 127–150) | UNPROVED targets |
| 4.7 | p. 388 l. 1325–1327: Lemma 3.1 in `T₃ − nbd C₁₋₂` replaces `C₃⁰` by `C₃¹`; p. 389 l. 1363–1365: `C^k` agrees with `C^{k-1}` except along arcs where double points are born by Casson moves | `RelativeCoreMove D j d hd v` (R4 l. 91): homotopy of one core, fixed off a compact interior set; moving part off `lowerSpine D j` and off the old boundary | COMPILED record. It records SUPPORT only: immersion/regularity, the new kinks and the resulting tower are MISSING |
| 4.8 | p. 389 l. 1351–1371: annuli `a_j^i` in the collar `C_j = T^{j-1} − T^j`, `∂⁺` = attaching circle of the `i`-th fifth-stage handle, `a_j^i ∩ τ_j^{i'} = δ_{ii'}` points | `CleanAnnulus I d hd a`, `CleanCollar I d hd` (R4 l. 106, 117); `cleanCollarTarget` (R4 l. 158) | COMPILED for ONE collar (`j = 1`). The chain `T⁰ ⊃ T¹ ⊃ … ⊃ T^w` and the levels `(∂T₄⁰)_k` are MISSING; π₁-negligibility of `∪ a_j^i` in the collar is MISSING |
| 4.9 | p. 389 l. 1371–1378: spherical duals `x_j^i`, geometric after Lemma 3.1 | — (hypothesis shape of `GeometricDualMeridian.loop_nullhomotopic`) | MISSING as a statement |
| 4.10 | p. 389–390: disks `δ^i`, singular Norman trick, framing formula (*), triangular basis, `V₅¹` | — | MISSING. Needs intersection numbers and relative Euler class |
| 4.11 | p. 391 l. 1453–1461 and p. 385 l. 1195–1204: Addendum to Theorem 3.2 (add a layer in a π₁-negligible, π₁-null position) | — | MISSING. It is the step that produces stage 7 |
| 4.12 | p. 391 l. 1473–1477: "`α₂` is already null in `T₃⁰ − C₁₋₂` by Lemma 4.1" inside `T₆⁰` | `complementStageMap` transports a `CircleFilling` from `Stage T 2` to `Stage T 5`; done for the instance: `linearFillingSix` (X l. 140) | COMPILED |

`ConnectedWhitneyMove` (`exists_actual_whitney_move`, `exists_whole_connected_whitney_move`, `contDiffOn_chart`) is a move in the
model `Ambient`. To become a `RelativeCoreMove` it needs a chart of a block neighbourhood onto the model carrying two core
sheets to the two strips of `ConnectedFinger.map`; that chart is MISSING. It is a supplier, not the internal reembedding.

## 3. The earlier `π₁` theorem: carrier and transfer

`lowSpineComplementPi1Target_holds` (`actual_low_spine_complement_pi1`) is NOT importable here: its objects are not on this
scope's `LEAN_PATH`. Its supplier `ThreeStageMeridian.lemma41_meridian_filling` IS importable.

Is its carrier the corrected one? **Yes, up to the proved comparison, and the spine is literally the same set.** COMPILED in X:
- its carrier `InfiniteCorrected.BlockUnion T` maps by `InfiniteCorrected.homeomorph` onto the complement of the limit set in
  the same root handle, block by block (`homeomorph_block`); `threeStagePrefix T` lands in `stageSet T 2` (`compare_mem_stage`);
- the accepted connecting cylinder is the reversed track of the same retraction: `connecting_track` (X l. 62);
- hence every point of `lowerSpine (carriedSpines T 2) 1` comes from the earlier `lowSpine T`: `spine_pullback` (X l. 72);
- hence `transferMap` (X l. 112) and `secondMeridianFilling` (X l. 122).

What a transfer of the `π₁` isomorphism still needs (ARGUED, size S):
1. the objects of `actual_low_spine_complement_pi1` on the path;
2. the converse of `spine_pullback` (same two lemmas, other direction), so that `transferMap` is a homeomorphism of
   complements, and the same for `T₃ − C₁`;
3. conjugating `FundamentalGroup.map` by these homeomorphisms;
4. the hypothesis gap: the earlier theorems assume `NoTerminalVertices T` (all levels); the targets here assume only
   `LowNonterminal T 2`, which is what `GeometricTower` provides. Either weaken the earlier hypothesis at its uses, or
   prove that `Stage T 2` and its spines depend only on levels `≤ 2` and extend the tree.

## 4. Interfaces

**Row 3 → row 4.** For a three-stage tower with the accepted spines: `Row3Output (carriedSpines T 2)`, i.e. for every second-stage
vertex a `CircleFilling` of its linking circle in `T₃ − C₁₋₂`, and for every second-stage kink the torus `τ₂` in `T₃ − C₁₋₂` with
its `TorusCompression` and the dual cap; plus `torusMeetsOnceTarget` and `lowSpinePi1Target`. Row 4 pushes these into the larger
tower by `complementStageMap`. Row 4 must itself supply: the algebraic-dual statement (3.11), Lemma 3.1, and the passage
`CylinderSphere → Sphere`.

**Row 4 → row 5.** `theorem44Target`: for every `G : GeometricTower Q 5` a tree `T`, a `GeometricTower T 6` and an
`InternalTower Q 5 T 6` that is smooth, agrees on `C₁₋₃` and is negligible. Row 5 (mitosis) applies it to the towers
`T¹₂₋₇` (p. 392 l. 1520–1524). For that row 5 needs three things that do NOT exist yet (ARGUED):
- a sub-tower operation on `LevelTree` (the tree above a second-stage vertex) with its inclusion of stages; none is in the library;
- `GeometricTower` restricted to a sub-tower (the `SmoothStage` of a sub-tower is not derivable from the fields as they are);
- grafting reembedded sub-towers back, which is a map out of a finite stage defined block by block, i.e. the row-1
  prefix-quotient comparison.
`InternalTower.root_eq` is pointwise precisely so that grafting is possible.
