# SPEC — Theorem 5.1 row 4: Freedman Theorems 4.1–4.4 on the corrected carrier

Author: Claude (design author under the lead), 2026-11-13. Scope `research/git_claude/lead_row4_design`.
`F:n` = OCR line `n` of `freedman1982.txt`; pp. = printed pages. Labels: **COMPILED** = checked by an official build of
this scope (receipt in `build/`), **ARGUED** = my reading, not machine checked, **OPEN** = no proof exists.
Lean names without a module are in `namespace Poincare4D.Row4Design` (`source/R4DStatements.lean`, frozen).
`R2.` = frozen revision 2 (`Poincare4D.Thm51Rows34.R2`). Index convention of the library: `GeometricTower Q m` is an
`(m+1)`-stage tower; `lowerSpine D j` is `C_{1..j+1}` with its connecting cylinders; `Agreement … j` is `C_{1..j+1}`.

Nothing in this file proves Theorems 4.1–4.4. What is proved is listed in `REPORT.md`.

## 0. Four findings that change the route (read first)

1. **The frozen targets do not chain (ARGUED, structural).** `R2.theorem41Target … theorem44Target` assert `Agreement` at ONE
   index. Freedman's proofs of 4.2 and 4.4 apply the previous theorem to sub-towers and then need agreement of the lower
   cores as well (4.4: `T₇¹ = T₆¹ ∪` one new layer inherits `C₁₋₃` from `T₆¹`, but `T₆¹` is built from Theorem 4.3 on
   `T₂₋₆`, which returns `C₂₋₄`). `I.into '' lowerSpine D' (j+1) = lowerSpine D (j+1)` does not imply the same equation
   at `j` for an arbitrary embedding. I therefore freeze STRONG forms (`theorem41Strong … theorem44Strong`: agreement at every index up to
   the stated one) and prove `strong → frozen`. The chain runs on the strong forms.
2. **Row 3 must be delivered per tower, not per tree (ARGUED).** `R2.row3AlgebraicDualTarget` produces
   `E : Row3Geometry Q` whose `E.charts : OrientedCharts FourSpace (Handle Q)` are unrelated to the consumer's
   `G.smoothStage`. Step B5 must build a SMOOTH tower (`IsSmooth` for `G.smoothStage`) around surfaces immersed for
   `E.charts`. The consumer statement A9 below therefore asks in addition for `R2.RootChartsCompatible G.smoothStage E.charts`
   and for normal crossings of the old extended cores (not a field of `Row3Geometry`).
3. **Lemma 3.1 is needed for several surfaces with a diagonal family of geometric duals (ARGUED).**
   `R2.ImmersedCleanCollar.other_annulus` asks `x^a ∩ a^b = ∅` for ALL `a ≠ b`. Freedman's sequential procedure
   (F:1374–1378) gives `x^b ⊂ C_j − a^a` only for `a < b`. The missing half is one more step, not written at this place
   in the paper: tube `x^a` into parallel copies of `x^b` along arcs of `a^b` (the Norman trick of F:1387–1393 applied
   to the duals). I include it in B4a/B8c and mark it as an addition of mine.
4. **"Set `T₁¹ = T₁⁰`" (F:1329) is not literal (ARGUED).** With `InternalTower.boundary_meet`
   (`∂T¹ ∩ ∂T⁰ = ∂⁻`, F:1216) the first stage of `T₄¹` must be a thinner copy of `T₁⁰`. The graft statement B7b states
   the upper part only and leaves the thinning of the root block to its prover.

## 1. Paper map, step by step

Each row: the source step, the frozen revision-2 target it serves, what exists (exact names), what is missing, and the
statement that would be a conclusion in disguise (CID) and is therefore NOT used.

### 1.1 Input from row 3 (Lemmas 4.1 and 4.2, F:1273–1320)

| Step | Source | Exists | Missing |
|---|---|---|---|
| L4.1a | `π₁(T₃−C₁₋₂) → π₁(T₃−C₁)` iso (F:1273–1274) | `R2.r2_lowSpinePi1Target_holds` (`R3v2Transfer`, COMPILED there) for `LowNonterminal Q 2` | — |
| L4.1b | `π₁(τ₂) → π₁(T₃−C₁₋₂)` zero (F:1321–1322) | `R2.r2_row3OutputTarget_holds`: `Row3Output` (fillings, `TorusCompression`, `dualCap`) | — |
| L4.2 geometry | `d` oriented immersed, meets `τ` transversely once (F:1313–1315) | statement `R2.Row3Geometry`, `R2.torusTransverseOnceTarget`; partial: `r2_torus`, `r2_extendedCore_closed`, root-handle product charts (`R3v2GeometryCharts`) | OPEN, blocked in row 3 r2 at `Row3Geometry.core` (proper plane parametrization of core ∪ cylinder) and at smoothness of `ArbitraryFinite.finitePair` in root coordinates |
| A9 | surgery sphere; extra points "in pairs of opposite sign with a Whitney loop … homotopic to zero" (F:1317–1320); definition of algebraic dual (F:1066–1071) | data: `TorusCompression.sphere`; statement `R2.Row3AlgebraicDualOutput` (group-ring Kronecker pairing) | Freedman's own form (pairs) was not a Lean object. Frozen here: `WhitneyPaired`, `Row3WhitneyDual`, `a9Target`. **COMPILED here:** `pairing_of_whitneyPaired`, `Row3WhitneyDual.toOutput` (pairs ⇒ pairing `= δ`) |

A9 serves `R2.theorem41Target` (via B4) and is the model for the collar duals of `R2.cleanCollarTarget`.
CID for A9: assuming `Row3AlgebraicDualOutput` for the given tower with compatible charts. That IS `a9Target` up to the
proved algebra; it is used only as a named hypothesis, never as an axiom.
A9 leaves (all OPEN): A9.1 `Row3Geometry` (row-3 r2 blocker); A9.2 `RootChartsCompatible` for the product charts;
A9.3 normal crossings of the standard extended cores in those charts; A9.4 smoothing the surgery sphere at its two
seams and choosing the two caps parallel, so that the extra points come as pairs `(z,0),(z,1)` with labels differing by
the dual generator, null by `Row3Output.dualCap`.

### 1.2 Lemma 3.1 and its Addendum (F:1059–1105)

| Step | Source | Exists | Missing |
|---|---|---|---|
| B2/B3 | one Casson move: push a point of `f(S) ∩ int Δ` along an arc of `Δ` across `∂Δ ∩ f(S)` (F:1096–1102) | model moves `ConnectedWhitneyMove.exists_actual_whitney_move`, `exists_whole_connected_whitney_move`, `ActualNormalCassonMove.exists_actual_normal_casson_move`, `two_genuinely_new_double_points` (core_reembedding, in the model `Ambient`); support record `Thm51Rows34.RelativeCoreMove` | chart of a neighbourhood of the arc in `T₃ − C₁₋₂` onto the model (B2); nothing supplies the Whitney disk `Δ` (a null homotopy of the Whitney circle made immersed and normal to both sheets along `∂Δ`) |
| B4a | iterate until `n = 0`; Addendum: `f'` differs from `f` by finitely many births of pairs of double points (F:1075–1077) | — | `MovedCores E` and `lemma31MovesTarget`; includes finding 3 |
| B4b | geometric dual ⇒ `π₁(M − f'(S)) → π₁(M)` iso (F:1072–1074, 1078–1080) | meridian part: `GeometricDualMeridian.loop_nullhomotopic`, `normalMeridian_nullhomotopic`, `tubeMeridian_last_kills` (need `Sphere`, not `CylinderSphere`: rev-1 node A8) | surjectivity (general position of loops off a 2-complex) and "kernel normally generated by meridians": no library statement. `geometricDualNegligibleTarget` |
| B4 | Lemma 3.1 in `M = T₃⁰ − nbd C₁₋₂` (F:1324–1326) | — | `lemma31Target`; **COMPILED here:** `lemma31_of_parts` (B4a ∧ B4b ⇒ B4) |

`MovedCores E` = new proper maps `core a : ℂ → T₃ − C₁₋₂`, equal to `E.core a` off a compact set (Addendum), immersed with
finitely many normal crossings, pairwise disjoint, with immersed spheres `dual a`, `TransverseSingle` to `core a` and
disjoint from `core b`. `MovedCores.spine = C₁₋₂ ∪ ⋃ core a`; `MovedCores.Negligible` = complement of the spine path
connected and `π₁`-bijective into `T₃ − C₁₋₂`.
CID: taking `Negligible` as a field of `MovedCores` (it is the conclusion of Lemma 3.1). It is a separate predicate.

### 1.3 Theorem 4.1 (F:1223–1227, proof F:1321–1327) — serves `R2.theorem41Target`

| Step | Source | Exists | Missing |
|---|---|---|---|
| B5 | "setting `T₃¹` equal to a regular neighborhood of `C₁ − C₃¹`" (F:1326–1327) | `PlacementSuppliersR3.correctedCalibration` (fills `GeometricTower.calibration`); `SpinesR3Assembly.finiteSpines` (fills `spines`, pinned by `rfl`) | everything else: the tree `T` (levels 0, 1 of `Q`, level 2 with the new kink counts and signs read from the new double points), `SmoothStage T 2`, the embedding with `boundary_meet`, and that the complement of the neighbourhood has the `π₁` of the complement of the spine. `towerNeighbourhoodTarget` |
| B6 | the three isomorphisms `π₁(T⁰−T¹) ≅ π₁(T⁰−(C₁₋₂∪C₃¹)) ≅ π₁(T⁰−C₁₋₂) ≅ π₁(T⁰−C₁)` | — | **COMPILED here:** `theorem41Strong_of` (A9 ∧ B4 ∧ B5 ⇒ strong 4.1) and `theorem41Target_of` |

B5 takes NO `π₁` hypothesis: it is the statement about regular neighbourhoods only. Its conclusion "`π₁`(outside) ≅
`π₁`(complement of the moved spine)" is not negligibility (that needs B4 and L4.1a).
CID: a B5 that returns `I.Negligible`. Not used.
B5 leaves (OPEN, the largest unrepresented step of rev 1): B5.1 tree and signs from `NormalCrossings`; B5.2 a plumbed
tubular neighbourhood of an immersed disk with normal crossings is a kinky handle (model: `KinkyPlumbing.closedRealization`,
`ThreeStageSmoothAtlas.blockMap`); B5.3 the neighbourhood of the old `C₁₋₂` is unchanged below the third stage, shrunk
to satisfy `boundary_meet`; B5.4 `SmoothStage T 2` and `IsSmooth`; B5.5 collar of the neighbourhood ⇒ the `π₁` clause.

### 1.4 Theorem 4.2 (F:1228–1233, proof F:1328–1337) — serves `R2.theorem42Target`

| Step | Source | Exists | Missing |
|---|---|---|---|
| B7a | "apply Theorem 4.1 to `T⁰₂₋₄`" (F:1328): the towers above the root ports | `upperPart`; nothing on sub-trees (rev-1 SPEC §4 lists it under row 5) | `rootPortOf`, `SubTower G k` (tree, pinned `GeometricTower`, smooth embedding onto the blocks above the root port `k`, spines and attaching torus matched), `subTowerTarget` |
| B7b | "Set `T₁¹ = T₁⁰` to obtain `T₄¹ ⊂ T₄⁰`" (F:1329); finding 4 | — | `Graft`, `graftTarget` |
| B7c | conclusion 3 from Lemma 4.1 (F:1329–1331); conclusion 2: `α₂ = [α₁, γ⁻¹α₁γ] = [α₁,α₁] = 0` in `π₁(T₄ − C₁₋₃)` (F:1331–1337) | earlier `TorusCommutator` scope (crossing computation, not a lemma); `R2.CommonWordSystem`, `R2.BasedImageContainment` (statements) | `graftPi1Target`. Needs the common word system `{X} ∪ {Y}` realized from the dual 3-manifolds (review item, OPEN) |
| B7 | assembly | — | **COMPILED here:** `theorem42Strong_of`, `theorem42Target_of` (logic only: strong 4.1 ∧ B7a ∧ B7b ∧ B7c) |

CID: `graftPi1Target` stated for an arbitrary internal tower. It is stated only for a `Graft` of reembeddings that are
negligible in their sub-towers.

### 1.5 The collar (F:1344–1378) — serves `R2.embeddedShadowTarget`, `R2.cleanCollarTarget`

| Step | Source | Exists | Missing |
|---|---|---|---|
| B8a | Theorem 4.2 is applied to `T₄⁰ ⊂ T₅⁰` (F:1346): the 4-stage tower of a 5-stage tower | `stageMap`, `restrictSpines`, `complementStageMap` | a `SmoothStage Q 3` compatible with `G.smoothStage` on `Stage Q 4`: not derivable from the fields. `restrictTowerTarget` |
| B8s | shadow annulus `A^i` of `∂⁺a^i` in the mapping cylinder structure; levels `(∂T₄⁰)_k`; general position gives embedded `ā_j^i = A^i ∩ C_j` (F:1354–1367) | `R2.EmbeddedShadowAnnulus/Collar`, `R2.embeddedShadowTarget` (statement, one collar); block cylinders `BlockSpine.cylinder`, `collapse` | producer OPEN. Uses the Addendum of Lemma 3.1 (new cores differ along arcs), i.e. the `support` field of `MovedCores` |
| B8c | `ā_j^i ∩ τ_j^{i'} = δ` (F:1369–1370); Lemma 4.2 gives algebraic duals; Lemma 3.1 gives `a_j^i`, `x_j^i` geometric; repeat inside `C_j − a_j^1` … (F:1371–1378); `∪ a_j^i` negligible in `C_j` | `R2.CorrectedAnnulus`, `R2.ImmersedCleanCollar` (statement) | `collarCorrectionTarget` (same internal tower, same shadows). Leaves: collar versions of A9 and B4, the `π₁(τ) → π₁(C_j − a¹ − …)` zero step, finding 3 |
| B8 (one collar) | — | — | **COMPILED here:** `cleanCollarTarget_of` (`R2.embeddedShadowTarget` ∧ B8c ⇒ `R2.cleanCollarTarget`) |
| B8 (chain) | "Apply Theorem 4.2 `w` times", `w = m + Σ nᵢ` (F:1344–1350); `∂⁺a_{k+1} = ∂⁻a_k` (F:1361) | — | `embeddedShadowStrong`, `cleanCollarStrong`, `PortCollar`, `collarChainStepTarget`; **COMPILED here:** `cleanCollarStrong_of`, `collarChain_zero`, `collarChainTarget_of` (induction); `compInternal`, `compInternal_agreement`, `compInternal_nullity` (**COMPILED here**), `CollarChain G w`, `collarChainTarget` |

`CollarChain` keeps, for every `j`, the reembedding `T^{j+1} ⊂ T^j` with the conclusions of 4.2 for the tower `T^j`, the
composite into `T⁰`, the persistent ports (an original fifth-stage port is a port of every `T^j`: Casson moves only add
double points) and the annuli `a_j^i` in `T⁰` coordinates with matched ends. The first collar carries a literal
`R2.ImmersedCleanCollar`. For `j ≥ 1` the tori are the distinguished tori of `T^j` at the persistent ports.
The review's scope note applies: `negligible_union` is stated in the OPEN exterior.
CID: none of the chain fields is a conclusion of 4.3.

### 1.6 Theorem 4.3 (F:1234–1239, proof F:1338–1471) — serves `R2.theorem43Target`

| Step | Source | Exists | Missing |
|---|---|---|---|
| B9.1 | `δ̄^i = ∪_j ā_j^i ∪ c^i` … first approximation (F:1379–1384) | fifth-stage cores `coreIn Q 4 4` | gluing along the matched ends |
| B9.2 | singular Norman trick with `x_1^1,…,x^1_{n_1},…` (F:1385–1393); loops in `δ̃^i` are cancelling words in the `Y_k` (F:1395–1401) | — | OPEN; uses the word system of the fifth stage |
| B9.3 | framing formula (*) and evenness; add copies of `x^i_{n+…}` to reach framing 0 (F:1402–1411) | — | relative Euler class/framing of a disk with boundary on `∂T₄`: no library object. DESIGN-OPEN below the frozen statement |
| B9.4 | Lemma 3.1 for `δ^1..δ^m` in `T₅⁰ − T₄⁰` (F:1413–1415) | B4 pattern | third instance of Lemma 3.1 |
| B9.5 | triangular basis `α_1..α_s` from conclusion 3 of 4.2; null homotopies `δ^{m+1..m+s}` in the last collar, zero framed, negligible (F:1416–1440) | `R2.BasedImageContainment` | OPEN |
| B9 | `V₅¹ = nbd(T₄^w ∪ δ^1 ∪ … ∪ δ^{m+s})`; "satisfies (1) agreement and (2) nullity"; `π₁(V − C₁)`, `π₁(V − T̃₄^w)` free on `{Y} ∪ {X}` (F:1441–1471) | — | `TriangularStage G`, `triangularStageTarget` |
| B10 | Addendum to Theorem 3.2 (F:1195–1202) applied to `T̃^w₂₋₄ ⊂ V − C₁`; `T₅¹ = T₁⁰ ∪ T₂₋₅` (F:1453–1456) | — | `addendumFiveTarget` |
| B11 | assembly | — | **COMPILED here:** `theorem43Strong_of` (B8a ∧ chain ∧ B9 ∧ B10 ⇒ strong 4.3; nullity is DERIVED from `TriangularStage.null`), `theorem43Target_of` |

`TriangularStage G` (for `G : GeometricTower Q 4`): a compact `carrier ⊆ Stage Q 4` with its own smooth structure, smoothly
embedded; it contains `C₁₋₃`; every loop of the carrier is null in `Stage Q 4`; it contains the image of a 4-stage
reembedding `T^w` of the restricted tower with agreement up to `C₁₋₃`; hypotheses of the Addendum: `carrier − T^w →
carrier − C₁` is `π₁`-bijective between path connected spaces, and loops of the upper part of `T^w` are null in
`carrier − C₁`. The disks `δ` are NOT fields: B10 does not use them (ARGUED).
CID: B10 returning `Nullity`. It returns `range I.into ⊆ carrier` and nullity is proved from the carrier.
DESIGN-RISK (stated, not resolved): whether negligibility of `T₅¹` in `T₅⁰` (not only in `V`) follows from the frozen
fields of `TriangularStage`. Freedman asserts it in one line (F:1455). `addendumFiveTarget` states it as conclusion; a
prover who finds the fields insufficient must report it, not strengthen silently.

### 1.7 Theorem 4.4 (F:1242–1244, proof F:1472–1482) — serves `R2.theorem44Target`

| Step | Source | Exists | Missing |
|---|---|---|---|
| B12.1 | "Apply Theorem 4.3 to the top 5 stages of `T₆⁰`" | — | B7a with `m = 4`, strong 4.3, B7b |
| B12.2 | `α₂` null in `T₆⁰ − T₆¹` because null in `T₃⁰ − C₁₋₂` (Lemma 4.1) | `secondMeridianFilling`/`R2.r2_secondMeridianNullTarget_holds`, `complementStageMap`, instance `linearFillingSix` | combination with negligibility of the graft: part of B12.3's proof |
| B12.3 | Addendum to Theorem 3.2 with `M = T₆⁰ − nbd C₁₋₂`, `T¹₃₋₆ ⊂ M`; add back the lower stages (F:1478–1482) | — | `addendumSevenTarget` |
| B12 | assembly | — | **COMPILED here:** `theorem44Strong_of`, `theorem44Target_of` (logic) |

### 1.8 Terminal reduction (review item 5, prose in revision 2)

`GeometricTower.nonterminal` forces positive kink counts at all visible vertices. `TerminalTower Q m` is the same record
without that field. `theorem41Terminal … theorem44Terminal` are the strong statements for `TerminalTower`
(input and output). `terminalRow4Reduction : Prop` is
`(strong 4.1 ∧ strong 4.2 ∧ strong 4.3 ∧ strong 4.4) → (terminal 4.1 ∧ … ∧ terminal 4.4)`.
Honest remarks (ARGUED): (i) an implication between two closed statements is only as informative as its proof; the
intended proof is branchwise — above a terminal vertex the tower is an honest 2-handle and the reembedding is a
thinning (`zeroInternal`, `zeroInternal_agreement`, `zeroInternal_proper` of rev 1; negligibility is rev-1 node B1), on
the other branches the nonterminal theorem is used through B7a/B7b; (ii) this needs `SubTower`/`Graft` for
`TerminalTower`, which are NOT frozen here; (iii) Lemma 4.1 in the present library assumes `LowNonterminal`; with a
terminal second-stage vertex its statement stays true (the attached 2-handle kills the generator), but no proof exists.
Status: frozen as a Prop, route DESIGN-OPEN.

## 2. What exists and was checked for reuse (searched, exact names)

| Name | Where | Use | Limit |
|---|---|---|---|
| `GeometricDualMeridian.loop_nullhomotopic`, `tubeMeridian_last_kills` | `research/core_reembedding` | B4b meridian step | geometric dual on `Sphere = sphere (0:E3) 1`, not `CylinderSphere`; `import GeometricDualMeridian` resolves in this environment but I did not resolve the declaration's namespace (probe run 003) and nothing here uses it |
| `ActualNormalCassonMove.exists_actual_normal_casson_move`, `ConnectedWhitneyMove.*` | same | B2/B3 | model `Ambient` only |
| `Thm51Rows34.RelativeCoreMove` | rev 1 `R34Row4` | support of one move | no immersion/regularity; superseded by `MovedCores` for the statement |
| `PlacementSuppliersR3.correctedCalibration` | placement contract r3 | B5 (`calibration` field) | — |
| `Thm51Rows34.InternalTower`, `Negligible`, `Nullity`, `Agreement`, `IsSmooth` | rev 1 `R34Row4` | all | — |
| `Thm51Rows34.complementStageMap`, `restrictSpines` | rev 1 `R34Carrier` | B8a, B12.2 | spines only, no smooth structure |
| `R2.r2_lowSpinePi1Target_holds`, `r2_spines_eq` | row 3 r2 | B6 (used in the compiled proof) | `LowNonterminal Q 2` |
| `zeroInternal` | rev 1 `R34Instances` | terminal reduction | negligibility unproved |

## 3. Statement conventions for workers

Every frozen statement quantifies over the pinned tower of Freedman's step (`G : GeometricTower Q m`, `R2.BlockPin G`) or
over the specific records above; none quantifies over an arbitrary space or an arbitrary internal tower. Proof budgets
and suitability are in `PROOF_DAG.md`.
