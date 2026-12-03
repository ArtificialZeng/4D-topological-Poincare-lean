# Claude Opus 5.5 — adversarial audit #2: Pillar 1B seam, 2026-12-03

Scope: Ch. 17–18 files ↔ `SliceDiscTowerStep4D`; Ch. 13.2 slice-disc model and exact BW traces;
Ch. 25–28 exact equalities; F1 packaging; three newly compiled modules.

Method and limits — read first:
- Read-only. No `lake build`, no `lean`, no `#print axioms`. "Compiles"/"EXIT-0" is the team's claim.
- Three helper agents read the Ch. 17–18 chain (21 files, ~50k lines), the F1 packaging, and the three
  new modules; I re-checked their load-bearing claims by grep/reading (marked "checked"). The
  mathematical arguments in §2 are mine; they are derivations, not machine checks. Book statements
  marked "(book, from memory)" are not re-read.
- Files were being edited during the audit (`BKKPR26_ParallelCollarAdding4D.lean` 05:00,
  `BKKPR28_SliceDiscDesignBuilder4D.lean` 04:33, `BKKPR13_2ModelPuncturedTorusBing4D.lean` 04:26).
  Line numbers are as of about 05:00–05:30 +08; declaration names are the stable reference.
- Paths relative to `poincare4d_modern/Poincare4DModern/`.

## 0. Verdict table

| ID | Sev | Where | Finding |
|---|---|---|---|
| B4 | **P0 (false for real towers)** | `SliceDiscTowerStep4D` (`Core/BKKPR18_28KirbyStageHomeo4D.lean:2957`, field `carved_verticalTrace_range_eq` :2971), `SliceDiscCh28DesignExtension` :4915, `Pillar1BSliceDiscDesignPackage4D` :5179 (`spec : OG.κ → RamifiedBWSpec` :5197), and both hP1B assemblies (:5212, :5278) | Everything on the live hP1B path is typed over the **legacy** `RamifiedBWSpec` (Bing-before-parallel, one Whitehead sign, `Decomposition/BingWhitehead.lean:6062`). Its exact trace equality cannot hold for (i) any surface stage of genus ≥ 2 (triple-cup-product obstruction, §2.3) or (ii) any Whitehead level with `whiteheadMul = 1` under framed caps (Alexander-polynomial obstruction, §2.4). The parallel replacement exists (`ParallelSliceDiscTowerStep4D`, `Core/BKKPR26_ParallelCollarAdding4D.lean:404`) but **no Pillar 1B package or hP1B assembly is typed over it**. |
| B5 | **P0 (unstated necessary condition)** | Whitehead levels of any slice-disc step, legacy or parallel | Kink-sign/framing constraint: for every symplectic pair (α, β) of a surface stage whose caps are kinky handles, the caps' signed self-intersection numbers must satisfy μ(C_α)·μ(C_β) = 0. The universal-model gluing (`extendSliceDiscHomeo_along_caps`, exact `homeo_attaching`) needs μ(C) = 0 for **every** cap. Nothing in Ch. 17–18 or the spec records this (§2.4). |
| B6 | **P0 (gap)** | Pillar 1B, Whitehead levels | No kinky-handle slice-disc model and no kinky-handle stage structure exist (`grep -i kinky` on the 1B files: none). Only grope stages have a Ch. 13.2 route (`gropeSliceDiscHomeo_of_torusModel` :2845). Every Whitehead level of `bwSchedule skyscraperStageHeight` (B⁴WB⁴WB⁸W…) is unreachable. |
| B7 | **P0 (false hypotheses, off-path)** | `Core/BKKPR18_TowerPermitAndSqueezing4D.lean:1021` (`kirbyBodyHomeo`), :2229 (`IteratedSqueezedKirbySeq.stageHomeo`), Lemma 18.8 conclusion :1834 | These require tower body ≃ₜ `kirbyTowerCompactBody`, which the project proves contractible (`KirbyStageHomeo4D:111`) and not homeomorphic to any grope (:1144). Checked. Lemma 18.7 / Thm 18.9 as stated cannot be applied to a real tower. Nothing on the hP1B path consumes this file today. |
| B3′ | **P0 (gap, refined)** | Ch. 17–18 → `SliceDiscTowerStep4D` | No producer, and none of the 21 Ch. 17–18 files produces any field of it: no `SliceDiscCarvedHandle4D`, no stage homeo, no cap charts, no height-raising output of greater height, no symmetric contraction of a whole grope with push-off, no Prop. 17.8/18.1 theorem. Toward the 1B target, Ch. 17–18 is about **0%**, not partially done (§1.1). |
| T1 | P1 | `surfaceStageSliceDiscHomeo_of_torusModel` :2511 (α at :2648, `conjRadialHomeo` :2650) | The universal-torus gluing cannot satisfy exact traces as built. Puncture tubes (radius 1/(16g), centre −1/8+(2j+1)/(8g)) are the parallel-copy tubes (radius 1/(4g), centre (2j+1)/(2g)−1/2) shrunk by exactly 4. The radial α-conjugation moves the Bing sets unless α ∈ {id, rotation by π} (§2.5). |
| A4′ | P1 (open) | `_S_W`, `_hSW_*` in `KirbyStageHomeo4D:5230–5236`, `TowerSqueezingToExhaustion4D:1852–1858` | **Checked: the transverse sphere is consumed by nothing on the Pillar 1B path.** Every binder is underscored; no Ch. 17–18 file uses `CInfFramedSphere` or `IsTransverseFramedSphereToStage1`. The agent's `S_W`/`N₀` matches in AmbientTransv/PushOffCore are false positives (a local `hS_W`; `N₀ : ℕ`). A4 is therefore a cost on hP1A with no current benefit, but a *local* Ch. 18 producer will need a sphere inside `N₀ k` (book, from memory), so the decision cannot be deferred past the 1B producer design (§1.3). |
| E1 | P1 | Ch. 17 outputs (AsymContract:2406ff, SymContractSurface:1385ff, PushOffApply:79ff/237ff; `asymmetricContractGrope` :2641 drops the clause at :2702) | Outputs keep only `∃ r_col < 1, …` outer-collar agreement with no lower bound, and no `intSet`/stage-1 clause. So nothing preserves `outerCollarInnerOpen ⊆ stage1.intSet`, which the 1B package needs via `stage1_open_subset` / `stage1_disj_initCharts` (§1.2). |
| E2 | P1 | `TransverseSphereGropeCollection4D` (TowerPermit:1385–1395) + `baseMinus_in_body` :1453 | `body i ⊆ totalCarrier ⊆ T.totalBodyCarrier` together with `Disjoint (body i \ {transversePt i}) T.totalBodyCarrier` forces `body i ⊆ {transversePt i}`. The transverse gropes are degenerate (checked). |
| E3 | P1 | TowerPermit Prop. 18.1/Lemmas 18.2/18.3/18.7/Thm 18.9 (:1691, 1666, 1985, 1118, 1233, 2056, 2577) | Results are repackaged hypothesis/oracle fields (`step.symTower`, `permitOracle`, `contractThirdStorey`). They must not be counted as proofs. |
| M1 | P1 | `exists_disjoint_puncturedTorus_basis_coreDiscs` (`BKKPR13_2ModelPuncturedTorusBing4D.lean:263`) | The AGY route to `ModelPuncturedTorusSliceDiscModel` also needs (a) the core discs' normal framing to restrict to `torusBasisAMap`/`BMap`'s product framing (e(ν, fr) = 0), and (b) torus ∪ N(A) ∪ N(B) ≅ D²×D² with the seam on the attaching region. Neither is stated. With twists t_A·t_B ≠ 0, (b) is false (§2.4). |
| S2 | **P0 (wiring, 2-minute fix)** | `Outer/BKKPR20_Step2_CobordismSlide5D.lean:587/591/598` vs `Outer/BKKPR20_Step1_SmoothMorseLayerUpper3Handles5D.lean:155/167/172` | `modelH2EquivModelH3` and two `_mem_` lemmas are defined twice in `Poincare4DModern.Outer` with different signatures (checked). Any Step 2 prover that imports `…ParallelBlockPasting5D` next to the bridge fails at import. |
| S3 | P1 | `Core/BKKPR15_16Stage4Prop16_2Gropes4D.lean:539, :603–606` | `TwoScaleProp16_2Stage4Data.small` needs scale `chainControlRadius (gropeHeightRaisingRadius δ_out) 3` on a set containing `range (OG.b_W k).map`, but `OG` only gives δ_out (`whitney_small`, Interface:800). Checked. The Prop. 16.1 builders return `Nonempty (TwoScaleProp16_1Output …)` and drop the fine bound. |
| S4 | P1 | `Prop16_2Gropes4D:508` vs `:141, :153–155` | `prop16_2_fill_loop_in_exterior` gives a continuous, η_fill-small disc avoiding only `obstacleWExt`. `Stage1MeridianClosure` needs a C^∞ regular disc avoiding the grope body at the finer scale. No producer of `Stage1MeridianClosure` exists. This is A4 in a new place. |
| S5 | P1 | `Outer/BKKPR20_Step3_MiddleLevelLoopFilling5D.lean:1558` vs bridge :181 | The loop-filling clause matches the obligation word for word (agent; spot-checked shape). The uniform `C_extra` linking `pkg.R` and the Step 2 data has no supplier: `BKKPR20Step2Data5D` has no control field. |
| C1 | P2 | `SliceDiscCh28DesignExtension.e_fin_collarMinus` :4985 + `e_fin_wordChart` :4977 | `wordDesignPoint` leaves the first factor free, so word charts can land in the `collarMinus` region {2/3 ≤ ‖p.1‖ ≤ 1}. Injectivity of `e_fin` then silently forces exact corner compatibility of `collarMinusS` with every `wordCollar w`. Satisfiable, but unstated (§3). |
| H1 | P2 | `Core/BKKPR17_18UnconditionalHeightRaisingAndSqueezing4D.lean` | An old copy of SmoothSurgeryCore: 97 duplicate declarations in `Poincare4DModern.Core` (e.g. `glueSmooth4DAlongSeam` at Core:835 / Uncond:319, checked). Its docstring claims "Proves the EXACT `hP1B`"; it proves nothing of the kind. It is imported by nothing today; delete it or move it out of `Core/`. |
| H2 | P2 | docstrings Ops:5–18, PushOffApply:16–21, SeamCollar, PushDownAndTube, AsymContract:2397 | Name non-existent declarations (`symmetricContractGrope`, `smooth_cap_tube_into_sphere`, …) or promise clauses the statements lack ("fixes the entire outer collar"). |
| I1 | resolved | Audit #1 I1 | `smoothClamp2D` clash is gone: Stage 3 now uses `smoothClamp2DUnit` (`BKKPR15_16Stage3WhitneyDiscGlue4D.lean:63`) and `smoothClamp2DR`. Checked. |
| F1 | P1 (worse than thought) | `Final/MasterReduction.lean:1–2, :41, :51` | MasterReduction actually uses `LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing`, which exists only on the codex branch (`cad0599b81`), not on `integration`. Its closure is ≥ 273 unpackaged research modules. `MasterReduction` is not in `Poincare4DModern.lean`, and `poincare4d_modern/` is untracked. Exact TOML and vendoring plan in §4. |

Checked and found sound: `ModelPuncturedTorusSliceDiscModel` is satisfiable, with framing, orientation and interior verified (§2.2). The Lemma 25.3 equality `hCollaredSeq` is **not** an independent obstacle: `collaredDefiningSequence_of_sliceDiscStep_rel` (`BKKPR28_SliceDiscDesignBuilder4D.lean:1807`) and its parallel twin (`BKKPR26_ParallelCollarAdding4D.lean:2571`) derive it from the step's exact traces (§3). The inner-collar inclusion is preserved by the 1B assembly itself (`subset_handleInterior_of_sliceDiscDesign` :5097), given the two package fields. Gaps⁺ vs RBC holes: no inconsistency found (§3).

---

## 1. Ch. 17–18 files (Target 1)

### 1.1 What the chain produces (agent sweep; consumers checked by grep)

- **Consumed outside the family, by Pillar 1A only:** SmoothSurgeryCore (`SmoothModelSurfaceStage4D.ofMultiPuncturedBase` :4864, two arithmetic lemmas) and SeamCollarAndGlue (chord coordinates, `SmoothCap4D.exists_open_bij_fderiv` :44).
- **Dead ends:** TMinus, PushDownAndTube, AsymContract (except `torusPantsBase4D`), SymContractSurface, AmbientTransv, PushOffCore/PushOff/PushOffApply, UnconditionalHeightRaising.
- **BKKPR18_TowerPermit:** consumed by nothing. `TowerSqueezingToExhaustion4D:3` imports SymContract4D but uses no name from it.
- **No height raising:** every grope-valued output (`attachHeightAGropesToBase` Ops:1628, `smooth_cap_tube_into_gropes` PushDownAndTube:964, `puncturedSphereLikeGrope` TMinus:584) has the same height as its input.
- **Closest record to the target:** `IteratedSqueezedKirbySeq` (TowerPermit:2193). It is an *input* (`UnionTowerSqueezingEngine4D.iterSeq` :2556), typed against the contractible model (B7), and has none of the carved/trace/cap-chart fields.

### 1.2 (a) Inner-collar inclusion and ‖v‖ < 1

The 1B assembly preserves the inclusion by construction. Hypotheses: `outerCollarInnerOpen ⊆ stage1.intSet` (`hInner_GW`), package field `stage1.intSet ⊆ openInt(init)` (:5203), and `stage1.intSet` disjoint from the init cap charts (:5204). The squeezing homeomorphism fixes points outside the init charts (`hfix`, :5130), and `openInt ↔ carvedInt ⊆ handleInterior`, so the image lies in `W_int.map '' handleInterior`; ‖v‖ < 1 is automatic there. VERIFIED by reading :5097–5138.

The producer therefore owes two exact facts:
1. G_W's stage 1 stays a literal sub-body of the stage-0 body, untouched by contraction or push-off.
2. The stage-0 cap charts stay off `stage1.intSet`.

No Ch. 17 output provides this (E1): `r_col` has no lower bound, and `asymmetricContractGrope` drops the collar clause entirely.

### 1.3 (b) How Ch. 17–18 uses `S_W k` and `N₀ k` — A4 consumer verification

- **The Ch. 17–18 files use neither** (false grep matches explained in the table).
- **Inside Pillar 1B, `S_W` appears only as underscored binders:** `flatFramedDiskFamilyOutput_of_hP1B_and_sliceDiscDesign` (:5230–5236), `flatFramedDiskFamilyOutput_of_hP1B_and_singleNhdSqueezingSteps` (TowerSqueezing:1852–1858), and pass-through in the two `twoScaleGenuine…` wrappers.
- **`N₀` is used for one thing.** `hN₀_disj`/`hN₀_outer` give `N_sep ⊆ N₀ ∪ obstacleWExtᶜ` ⇒ `W_int` misses every collar's outer half, including its own. That is exactly what `glueOuterCollar` needs (`hP1B_disjoint_outerCollarOuterHalf_of_subset`, TowerSqueezing:1607).

Consequence for A4. Nothing downstream needs the sphere to avoid its own collar's outer half: nothing downstream uses the sphere at all. But a Ch. 18 producer that stays inside `N₀ k` needs a transverse sphere inside `N₀ k`; that is what makes the next-storey construction π₁-null locally (book, from memory). Since `N₀ k` must avoid the own outer half (to keep `W_int` off it), any sphere the producer uses inherits A4. Decide one of:
- (i) **Drop** `S_W` and its four clauses from hP1A and from the hCh17_28/hP1B binder lists, and require the Ch. 17–18 producer to work without a transverse sphere (π₁-nullity from smallness alone, FQ-5.4 style).
- (ii) **Keep** it, and settle A4 by constructing `Stage1MeridianClosure` (S4), i.e. a dual sphere avoiding the own collar's outer half.

Option (i) is a pure type edit and removes a dead burden from hP1A today. Option (ii) is the honest choice if the 1B producer will follow BKKPR Ch. 18 literally.

### 1.4 (c) Hidden false / vacuous hypotheses

B7 and E2 are false or vacuous as stated. E3 is oracle packaging. H1/H2 are misleading docstrings. No `sorry`/`axiom`/`admit`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`#exit` in the 21 files (agent; the single `sorry` hit is a docstring word, H1).

---

## 2. Ch. 13.2 seam (Target 2)

### 2.1 The carved model

`SliceDiscCarvedHandle4D` (:1172) carves balls `ballEmb i : D²×D² ↪ H` that meet ∂H exactly in `ballEmb i '' (D²×S¹)` and miss `S¹×D²`. In ball coordinates the slice disc is {0}×D², its meridian is S¹×{0} on the ball's frontier `ballEmb i '' (S¹×D²)`, and that frontier is where children attach (`compose` :1325). Two facts used below, both from the definitions:
- **(F1)** Filling all carved balls back gives H = D⁴, with the attaching circle S¹×{0} ⊂ S³ in its product framing, which is the Seifert 0-framing: S¹×{w} bounds D²×{w}, disjoint from D²×{0}.
- **(F2)** A frontier's product framing is the meridian 0-framing of its own ball. It is intrinsic, with no reparametrization freedom: a twist (θ, w) ↦ (θ, e^{inθ}w) does not extend over D²×D² preserving both faces.

### 2.2 `ModelPuncturedTorusSliceDiscModel` (:2166), field by field — satisfiable

| Field | Verdict |
|---|---|
| `carved : SliceDiscCarvedHandle4D Bool` | Choose traces = `bingL`, `bingR` *as maps* (needed for depth ≥ 2, §2.5). |
| `homeo` | (T²∖B̊²)×D² ≅ ♮²(S¹×D³) ≅ D⁴ ∖ two trivial slice-disc neighbourhoods; the meridian of V = D²×S¹ together with the Bing double of V's core is the Borromean rings. ✓ |
| `homeo_seam` (fixed normal coordinate) | Orientation is free: the prover chooses `seamParam₀` and the `ballEmb`s, and reflections are allowed. ✓ |
| `homeo_basisA/B` (framing) | `torusBasisAMap`'s w₀ direction is tangent to the torus and w₁ is ∂D², so it carries the surface (product) framing = 0. `bingL` is a planar stadium in the slice x = 0 (`bingLCoords` BingWhitehead:3175), with push-off z₀ normal to that plane, so its framing in S³ = N(γ) ∪ V is 0. `bingR = bingSwap ∘ bingL` (:3769) is isotopic to the identity on V. The 0-framings match. ✓ |
| `homeo_int` | Automatic: a homeomorphism of manifolds with boundary preserves manifold interiors (invariance of domain). `modelPuncturedTorus4DInt` and `carvedInt` are both the manifold interiors. ✓ |

No obstruction. The only extra requirement (traces = `bingL`/`bingR` as maps) is free for the prover. M1 lists what the AGY construction still has to state.

### 2.3 Legacy spec, genus ≥ 2: triple-cup-product obstruction (B4-i)

At a legacy Bing node the children are `bingL ∘ parallelCopy nL a` and `bingR ∘ parallelCopy nR b` (`RamifiedBWSpec.childEmb`): parallel copies L₁…L_m, R₁…R_n of the two Bing components, with every Lᵢ clasping every R_j.

Argument:
1. Let x_i, y_j be the meridians of Lᵢ, R_j. In the unlink complement, γ (the meridian of V) represents [x₁⋯x_m, y₁⋯y_n].
2. Fill γ along its 0-longitude. The closed 3-manifold is 0-surgery on γ ∪ L. With pairwise linking 0, its triple cup form is t∧(Σxᵢ)∧(Σy_j), a decomposable 3-vector: after contracting with t, rank 2.
3. The genus-g stage Σ_g×D², refilled the same way, gives Σ̂_g×S¹, whose form is t∧Σᵢ aᵢ∧bᵢ: rank 2g after contracting t.
4. A stage homeo with exact attaching region (`initHomeo_attaching` plus `nextHomeo_compat`) induces a homeomorphism of these refilled closed manifolds. So g ≥ 2 is impossible.
5. Nonzero framings or nonzero parallel linking lower b₁ below 2g+1, which is also impossible.

So the legacy spec can only represent genus-1 surface stages (nL = nR = 1). BKKPR gropes have arbitrary genus (book, from memory).

The right pattern is `BingNodeSpec.parallel g` (ParallelBingWhitehead:628): g parallel cores, each Bing-doubled. γ then represents Πᵢ[xᵢ, yᵢ]. This is exactly what `puncturedDiscBaseCarved` + `compose` produces.

### 2.4 Whitehead levels: framing / kink-sign obstruction (B4-ii, B5)

Let a kinky handle κ with cap C (immersed, μ = signed kink count) be attached to a carved ball p, with its stage region identified with `ballEmb p (H ∖ children)`.

1. **Filled-back child (F1 inside `ballEmb p H`).** The framing that the identification induces on ∂C has linking number 0. C's own normal framing fr_C (e = 0) has linking number e + 2μ = 2μ, because D·D′ = e(ν, fr) + 2μ for an immersed disc in D⁴. So induced = fr_C shifted by 2μ. For framed caps (fr_C = surface framing of the basis curve), the basis framing transported to the frontier is twisted by t = ∓2μ(C).
2. **Filled-back parent.** For a genus-1 surface stage Σ, filling its carved balls = attaching 2-handles to Σ×D² along α, β with twists t_α, t_β, and the result must be a 4-ball whose boundary circle is the unknot S¹×{0} (F1).
   - In the dotted Borromean picture, cancel each dotted circle with its t-framed meridian 2-handle. This puts t full twists into γ's two antiparallel strands through it.
   - γ becomes the boundary of the punctured torus with band twists (t_α, t_β) and linked bands: Seifert matrix [[t_α, 1], [0, t_β]], so Δ(t) = 1 + t_α t_β (t^{1/2} − t^{−1/2})².
   - Unknot ⇒ t_α t_β = 0 ⇒ **μ(C_α)·μ(C_β) = 0**. The same argument applies at every depth: the region is `ballEmb q H`, and its attaching circle is unknotted.
3. **Legacy W-level with `whiteheadMul = 1`.** The carved piece has π₁ = ℤ, so each cap has exactly one kink, μ = ±1, at both α and β. Since t_α t_β = 4 ≠ 0, this is impossible.
   - With `whiteheadMul ≥ 2`, a same-sign Whitehead-before-parallel piece would have to be homeomorphic to a balanced kinky handle. I did not settle this; I expect it false.
4. **Universal-model gluing.** `extendSliceDiscHomeo_along_caps` forces the child's `homeo_attaching` relative to the parent's `topBasis` framing, i.e. t = 0. So every cap needs μ = 0.
   - In that case the kinky handle's Kirby coefficient is 2μ = 0 and its picture is `WhiteheadNodeSpec.parallel m sgn` with balanced signs: consistent.

The constraint lives on the geometric tower, not on the abstract structure: `SliceDiscTowerStep4D` never mentions caps' μ. But any producer whose stage bodies are the tower's own stages must satisfy it.

Whether BKKPR's caps can be made balanced while staying framed is for the Ch. 17–18 design to settle. Local kinks change (e, μ) by (∓2, ±1) and boundary twisting changes e by ±1 at the cost of cap–body intersections (book, from memory), so it looks arrangeable but costs extra push-offs. Check against BKKPR's kinky-handle Kirby diagram: I expect a framing coefficient of ±2 per kink there (book, from memory, unverified).

### 2.5 Universal torus gluing vs exact traces (T1)

`surfaceStageSliceDiscHomeo_of_torusModel` builds traces `punctureSolidTorusEmb g j ∘ radialSolidTorusHomeo α_j⁻¹ ∘ T.traces`, with α_j = `(S.seamParam j).trans T.seamParam₀.symm` (:2648). Against `BingNodeSpec.parallel g`:

1. **Tubes.** `punctureSolidTorusEmb` (:1771; `punctureRadius` = 1/(16g), `punctureCenter` = (−1/8 + (2j+1)/(8g), 0), Interface:371/379) vs `parallelCopy` (BingWhitehead:3002; radius 1/(4g), centre ((2j+1)/(2g) − 1/2, 0), :2927/2930). The second is exactly 4× the first. All puncture tubes lie in ‖u‖ < 1/8 − 1/(16g), so the radial map ρ(r) = 4r on [0, 1/8], affine from (1/8, 1/2) to (1, 1), fixes S¹ and carries every puncture tube **onto** `parallelCopy g j`, as maps.
2. **Radial α.** `radialSolidTorusHomeo α` rotates the meridian disc of V. Range(`bingL`) lies in the slice x = 0 and range(`bingR`) in y = 0, so they are invariant only under α ∈ {id, rotation by π}. `SmoothModelSurfaceStage4D.seamParam` is an arbitrary homeomorphism, so this fails in general.
3. **Depth ≥ 2.** The composite trace is `trace_parent ∘ trace_child`. Range equality with `spec.emb (c :: p) = spec.emb p ∘ childEmb p c` holds for all children only if `T.carved`'s traces equal `bingL`/`bingR` as maps, or differ by a symmetry of the child pattern.

---

## 3. Ch. 25–28 exact equalities (Target 3)

| Clause | Verdict |
|---|---|
| `hCollaredSeq` (:4924) | **Discharged, not obstructed.** `collaredDefiningSequence_of_sliceDiscStep_rel` (Builder:1807) derives it from `carved_verticalTrace_range_eq` (used in `sliceDiscHasLocalShrinking`), `ramifiedBWSpec_boundary_disjoint_stageUnion_succ` and `mixedRamifiedBW_scholium_8_13`. Parallel twin: `collaredDefiningSequence_of_parallelSliceDiscStep_rel` (Parallel:2571) with `parallelRamifiedBW_scholium_8_13` (ParallelBW:1946). Valid only once the step exists (B4–B6). Compile status is the team's claim. |
| `e_fin_collarMinus` (:4985) | Consistent: `collarMinus` scales p.1 by 1 − t/3 (SkyscraperDesignGeometry:617), C₊ scales p.2, and the two commute. See C1: whenever a word chart reaches {‖p.1‖ ≥ 2/3}, injectivity of `e_fin` forces `collarMinusS (…) s = wordCollar w x t` there. |
| `hbasis_fwd/inv` (:4967–4976) | Satisfiable. For x ∉ `Design_S`, take U disjoint from the closed `Design_S`, which makes the condition vacuous. Inside the design it is continuity of the homeomorphism extension, as BKKPR builds it. |
| `gapPlus_*` vs `rbcData.hole` (:4990–5006) | Consistent. Holes ⊂ `handleCoreOpen` = {‖p.1‖ < 2/3, ‖p.2‖ < 1} (StandardHandleDesign:112), away from both collars. Membership compatibility is only asked on `D_fin`; density in `Design` is closed under the extension. `branch` must equal the gap count per word, which is finite per storey. No contradiction found. |
| tree / rbcData / `D_fin` / `e_fin` producers | **P0 gap (unchanged from Audit #1):** no producer of the §28.3–28.5 design on a slice-disc skyscraper. `SliceDiscCh28DesignGeometry` (Builder:1841) and `ParallelSliceDiscCh28DesignExtension` (Parallel:2607) are still inputs. |

C1 fix blueprint (pick one):
```lean
-- (a) keep word charts off the attaching collar:
wordSliceMap_core : ∀ w x, ‖((wordSliceMap w x).1 : Euc 2)‖ ≤ 2 / 3
-- (b) or state the corner compatibility explicitly:
wordCollar_corner : ∀ w (x : wordDom w) t (p : attachingRegion) s,
  collarMinus (attachingRegionEquivH p) s = wordDesignPoint w (wordSliceMap w x) t →
  collarMinusS (S.attachingHomeo p) s = wordCollar w x t
```

---

## 4. F1 packaging (Target 4)

Agent sweep: read, `shasum` and `git` only, no build. I re-checked the starred items myself.

**What `MasterReduction` actually uses.** It uses neither theorem defined in the two imported files (`exists_actual_puncture_smoothing` in `UniverseActualPunctureSmoothing.lean:14`, `poincare_of_actual_smoothing_and_bare_proper_product` in `ActualBareProductConsumer.lean:22`). It uses names from deeper in their closures:
- `DS065TopologicalUniverseReduction.exists_type0_homeomorph`*. Defined in `TopologicalUniverseReduction.lean:66`, `~/Lean4D-worktrees/integration/research/git_deepseek/DS-065-…`.
- **`LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing`***. Defined in `ActualPunctureSmoothing.lean:19`, which exists **only** in the `agent/codex*` worktrees (commit `cad0599b81`, 2026-10-19). It is **not** an ancestor of `integration` (HEAD `1c1106a019`). Checked: the `integration` copy of the directory has no `actual_stage_hole_globalization`; the `codex` worktree has it.
- From `stable435/formal/Poincare4D/`*:
  - `exists_actual_W_package` (`Freedman/Proper/ActualWPackage.lean:41`)
  - `endRespectingProduct_of_unmarked` (`BoundaryEndAdapter.lean:146`)
  - `capToBaseOfProduct` (`ActualProductConsumer.lean:33`)
  - `nonempty_homeomorph_sphere_of_euclidean_puncture` (`Endpoints.lean:22`)
  - `BasicTopology`, `PunctureContractibility`

**Locations and hashes.**

| Module | Copies | sha256 | Where |
|---|---|---|---|
| `UniverseActualPunctureSmoothing.lean` | 17, all identical | `40a9bc0b…` | All in `~/Lean4D-worktrees/*/research/git_codex/universe_actual_puncture_smoothing/`. **None under the workspace root.** The only real `.olean` is in the `codex` worktree (2026-10-19). |
| `Poincare4D/Freedman/Proper/ActualBareProductConsumer.lean` | — | `e730bc2d…` | `stable435/formal/` (tracked); lake-built `.olean` 2026-10-18 |

- Do not confuse the stable435 file with the research variants of the same name: `fb81b242…` (differs in line 1) and a 60-byte shim.
- No worktree HEAD contains `UniverseActualPunctureSmoothing` together with all of its direct imports.

**Import closures.**
- `ActualBareProductConsumer`: 545 modules, all inside the `poincare4d` package* (`stable435/formal/lakefile.toml`: name `poincare4d`, libs `Poincare4D` and `PoincareLib`; requires `DifferentialGeometry` by path and Mathlib v4.35.0).
- `UniverseActualPunctureSmoothing`: **at least 273 loose research modules** with no lakefile and no `lean-toolchain`. They were compiled with the raw `toolchains/lean-4.35.0` `lean` and a 224-entry LEAN_PATH. Two entries, `/tmp/ds27` and `/tmp/ds26fix`, no longer exist (matches memory note "restored legacy environment").
- The Dec-3 green check used the `codex` worktree's object file plus `poincare4d_modern/.lake/layer_a_cache/{ds26,ds27,merged_mathlib_dg}`* (gitignored, dated Nov 30).
- `Final/MasterReduction` is **not** imported by `Poincare4DModern.lean`* (0 matches), so `lake build` never builds it.
- All toolchain pins are v4.35.0.

**Cleanliness.** 0 hits for `sorry`/`admit`/`axiom`/`implemented_by`/`unsafe`/`opaque`/`#exit`/`native_decide`/`@[extern]` in the two modules, their direct imports, the 545-module closure, and the 241 traced loose sources. `sorryAx` occurs 0 times in the relevant `.olean`s. Recorded axiom logs all read `[propext, Classical.choice, Quot.sound]`, but:
- They are AUTHOR_COMPILED / peer-pending (2026-10-19).
- The 2026-10-17 audit log covers the research variant `fb81b242`, not the stable435 file.
- There is no independent axiom record for `MasterReduction` itself.

**Git.** `poincare4d_modern/` is entirely untracked in the main checkout (`?? poincare4d_modern/`), including `lakefile.toml` and `MasterReduction.lean`.

**Exact wiring for an empty LEAN_PATH.**
```toml
# poincare4d_modern/lakefile.toml  (add the two requires; keep the rest)
[[require]]
name = "poincare4d"                  # libs Poincare4D, PoincareLib (+ DifferentialGeometry by path)
path = "../stable435/formal"

[[require]]
name = "poincare4d_layer_a"
path = "vendor/layer_a"
```
```toml
# poincare4d_modern/vendor/layer_a/lakefile.toml   (+ lean-toolchain: leanprover/lean4:v4.35.0)
name = "poincare4d_layer_a"
version = "0.1.0"
defaultTargets = ["LayerA"]

[[require]]
name = "mathlib"
path = "../../../stable435/formal/.lake/packages/mathlib"

[[require]]
name = "poincare4d"
path = "../../../stable435/formal"

[[lean_lib]]
name = "LayerA"
roots = ["UniverseActualPunctureSmoothing", "ActualPunctureSmoothing",
         "TopologicalUniverseReduction", "UniverseReductionContract",
         "SmoothAtlasTransport", "SmoothAtlasTransportContract" ]  # + every vendored loose module (≥ 273)
```

Vendoring sources:
- `UniverseActualPunctureSmoothing` and DS-065/066 from `integration@1c1106a019`.
- `ActualPunctureSmoothing` and its closure from `cad0599b81` (codex branch).
- The ds26/ds27 sources behind `layer_a_cache`.
- The 32 olean-only modules: choose each source copy by matching its build receipt.
- **Never** vendor the top-level research `ActualBareProductConsumer`/`BoundaryEndAdapter` variants; they redeclare `Poincare4D.*` constants.

Then:
1. `lake update poincare4d poincare4d_layer_a`.
2. Add `import Poincare4DModern.Final.MasterReduction` to `Poincare4DModern.lean`, or build that target explicitly.
3. Build once with `LEAN_PATH` unset.
4. Commit `poincare4d_modern/` and `vendor/`; it is all untracked today.

**F1 severity: P1, and larger than Audit #1 thought.** The final theorem depends on a module (`ActualPunctureSmoothing`) that lives only on a codex branch outside `integration`, plus at least 273 unpackaged research files. Cheaper alternative, if Layer A is meant to be thin: since MasterReduction uses only `exists_actual_puncture_smoothing` from that closure, restate it as a fifth explicit hypothesis of `MasterReduction` until the vendoring is done. That keeps the final file honest and buildable from tracked sources.

---

## 5. Newly compiled modules (Target 5)

| Module | Outputs → consumer | Verdict |
|---|---|---|
| `Outer/BKKPR20_Step2_ParallelBlockPasting5D.lean` | `pasteDisjointBlocksUpperHalf_5d` (:250), `reindexRegular23HandleCobordism5D` (:1375) → intended `BKKPR20Step2Obligation5D` (bridge:128); no consumer yet | Generic over `RegularUpper3Half5D`, not tied to the WallTrapped structure (no O1 porting needed). Keeps `M_mid`/κ fixed (O3-safe), only local finiteness. **S2 name clash blocks the wiring.** Docstring names two non-existent theorems (:16–18, P2). |
| `Outer/BKKPR20_Step3_MiddleLevelLoopFilling5D.lean` | `exists_rescaled_middleLevel_loop_filling_for_step3_5d` (:1558) → loop clause of `BKKPR20Step3Obligation5D` (bridge:187–192); no consumer yet | Clause matches verbatim, quantifier order fits, not WallTrapped-typed. S5: uniform `C_extra` has no supplier. `eTop` needs an `Opens` coercion cast (P2). It imports the bridge, so the obligation's prover must be a separate downstream file. |
| `Core/BKKPR15_16Stage4Prop16_2Gropes4D.lean` | `exists_twoScale_prop16_2_stage4_of_tubing_and_closure` (:606) → exactly the `hStage4` premise; `assemble_twoScale_prop16_2_of_tubing_and_closure` (:651) → exactly the hP1A body after `∃ OG` | Types match (`G_W`, `S_W : CInfFramedSphere M OG.obstacleWExt`, `hInner_GW`). S3: scale gap with `OG`. S4: no `Stage1MeridianClosure` producer. Works at a fixed `OG` and does not produce `∃ δ_geom`. |

---

## 6. Lean fix blueprints (P0 / P1)

**B4 — retype Pillar 1B to the parallel spec.** New file (or KirbyStageHomeo tail) importing `BKKPR26_ParallelCollarAdding4D`:
```lean
structure ParallelPillar1BSliceDiscDesignPackage4D (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (ε_int : ControlRadius) (N₀ : OG.κ → Set M) (hN₀_disj …) (hN₀_outer …)
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k)) where
  N_sep … ; N_sep_pw … ; N_sep_sub … ; N_sep_small …          -- unchanged
  towerHeight … ; T₀ … ; T₀_sub …                              -- unchanged
  spec   : OG.κ → ParallelRamifiedBWSpec
  hsched : ∀ k, (spec k).sched = bwSchedule skyscraperStageHeight
  step   : ∀ k, ParallelSliceDiscTowerStep4D (OG.b_W k) (N_sep k) (T₀ k) (T₀_sub k)
             ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer
               (N_sep_sub k)).1.mono_left (T₀_sub k)) (spec k) (hsched k)
  design : ∀ k, ParallelSliceDiscCh28DesignExtension (step k)
  stage1_open_subset … ; stage1_disj_initCharts …              -- unchanged
def Pillar1BSliceDiscDesignPackage4D.toParallel : … → ParallelPillar1BSliceDiscDesignPackage4D …
  -- via SliceDiscTowerStep4D.toParallel (Parallel:420) + a legacy→parallel design map
theorem flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign …   -- same proof as :5212
theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign … -- as :5278
```
Then point `hDET`/`hP1B` in the final reduction at the parallel theorem, and keep the legacy one as a corollary. Do this **before** anyone writes a step producer.

**B5 — record the kink-sign condition where it is produced, not in the abstract step.** In the Ch. 17–18 producer contract:
```lean
-- every cap is a framed kinky handle with algebraically cancelling kinks
cap_framed   : ∀ c, eulerNumberRel (cap c) (surfaceFraming c) = 0
cap_balanced : ∀ c, (kinkSigns c).count true = (kinkSigns c).count false
-- and the spec is built from those signs:
spec k = ParallelRamifiedBWSpec.ofParallelGenusAndSignedCaps (bwSchedule skyscraperStageHeight)
           genus genus_pos capCount capCount_pos capSign
```
(names illustrative; `capCount ≥ 2` and even). If balancing is too costly, the alternative is twisted torus models `T_{(t,0)}`/`T_{(0,t)}` with `torusBasisAMap` replaced by its t-twist, which allows one unbalanced cap per pair (t_α t_β = 0).

**B6 — kinky-handle model and stage structure.**
```lean
structure ModelKinkyHandleSliceDiscModel (m : ℕ) (hm : 0 < m) (sgn : Fin m → Bool)
    (hbal : 2 * (Finset.univ.filter (fun j => sgn j = true)).card = m) where
  carved   : SliceDiscCarvedHandle4D (Fin m)
  trace_eq : ∀ j, carved.ballEmb_verticalTrace_emb j =
               (parallelCopy m hm j).comp (whiteheadEmbSigned (sgn j))
                 (whiteheadEmbSigned_range_subset_int (sgn j))
  homeo : (modelKinkyHandle4D m sgn : Set Euc4) ≃ₜ carved.carvedBody
  homeo_attaching : ∀ p : attachingRegion, (homeo ⟨kinkyAttachMap m sgn p, _⟩).1 = p.1
  homeo_int : ∀ z, z.1 ∈ modelKinkyHandle4DInt m sgn ↔ (homeo z).1 ∈ carved.carvedInt
  homeo_accessory : ∀ j (p : attachingRegion),
    (homeo ⟨kinkyAccessoryMap m sgn j p, _⟩).1 = carved.ballEmb j p.1
```
Add `SmoothModelKinkyHandleStage4D b` (chart of the model with `agrees_b`, `accessory_eq`) and `kinkyStageSliceDiscHomeo_of_model`, the analogue of :2511. `kinkyAttachMap` must carry the cap's own framing (e = 0); with `hbal` that is Kirby coefficient 0.

**T1 — make the universal gluing trace-exact.**
```lean
def radialQuadRescale : ClosedUnitBall 2 ≃ₜ ClosedUnitBall 2      -- ρ(r)=4r on [0,1/8], affine to (1,1)
lemma radialQuadRescale_puncture (g) (hg : 1 ≤ g) (j : Fin g) :
  (radialQuadRescale.prodCongr (.refl _)) ∘ (punctureSolidTorusEmb g hg j).toFun =
    (parallelCopy g (by omega) j).toFun
-- absorb seamParam in the SOURCE, not by radial conjugation of H:
theorem exists_modelPuncturedTorus_seamCollarHomeo (α : BoundaryS1 ≃ₜ BoundaryS1)
    (hα : IsOrientationPreserving α) :
  ∃ Φ : modelPuncturedTorus4D ≃ₜ modelPuncturedTorus4D,
    (∀ p, (Φ ⟨torusBasisAMap p, _⟩).1 = torusBasisAMap p) ∧
    (∀ p, (Φ ⟨torusBasisBMap p, _⟩).1 = torusBasisBMap p) ∧
    (∀ z, z.1 ∈ modelPuncturedTorus4DInt ↔ (Φ z).1 ∈ modelPuncturedTorus4DInt) ∧
    ∀ θ v, (Φ ⟨seamPoint (T.seamParam₀ (α θ)) v, _⟩).1 = seamPoint (T.seamParam₀ θ) v
-- and add to ModelPuncturedTorusSliceDiscModel:
  trace_bing : carved.ballEmb_verticalTrace_emb false = bingL ∧
               carved.ballEmb_verticalTrace_emb true  = bingR
```
Orientation-reversing α needs a mirrored model, or a normal form `seamParam j = T.seamParam₀` imposed on `SmoothModelSurfaceStage4D`.

**M1 — strengthen the AGY core-disc lemma** (`BKKPR13_2ModelPuncturedTorusBing4D.lean:263`):
```lean
  ∃ (eA eB : StandardHandle → Euc4),           -- tubular nbhds of the core discs
    (∀ p : attachingRegion, eA p.1 = torusBasisAMap p) ∧ (∀ p, eB p.1 = torusBasisBMap p) ∧
    IsEmbedding eA ∧ IsEmbedding eB ∧ Disjoint (range eA) (range eB) ∧
    (range eA ∩ modelPuncturedTorus4D = eA '' attachingRegion) ∧ (… eB …) ∧
    ∃ E : (modelPuncturedTorus4D ∪ range eA ∪ range eB : Set Euc4) ≃ₜ StandardHandleH,
      ∀ p, (E ⟨seamPoint (T.seamParam₀ ⟨p.1.1.1, p.2⟩) p.1.2, _⟩) = p.1
```
The first clause *is* the framing condition. If the polynomial discs give e ≠ 0, adjust them before building E.

**A4′ — decide.** (i) Drop: delete `S_W`, `hSW_sub`, `hSW_transv`, `hSW_offdiag` from the hP1A ∃-list (KirbyStageHomeo:5291–5299) and from the hCh17_28/hP1B binder lists (:5228–5236, :5328–5334; TowerSqueezing:1852–1858, :1914–1922, :1951–1957; and `twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18` in `TwoScaleProp16Interface4D`). (ii) Keep: prove `Stage1MeridianClosure` (S4) first.

**E1 — Ch. 17 output clauses.** Every contraction/push-off output must carry
```lean
r_col_ge : 1 / 2 ≤ r_col
stage1_fixed : ∀ x ∈ G.stage.toThickened.thickening, F x = x
caps_off_stage1 : Disjoint newCaps G.stage.toThickened.intSet
```
and `asymmetricContractGrope` must stop discarding the collar clause (:2702).

**B7 / E2 / E3 — TowerPermit.** Retype `kirbyBodyHomeo`/`stageHomeo` to `SliceDiscCarvedHandle4D.carvedBody`. Replace `body_disjoint_tower_away` by `Disjoint (body i) (T.totalBodyCarrier \ targetStage i) ∧ body i ∩ targetStage i = {transversePt i}`, and drop `baseMinus_in_body` or change it to `⊆ T.totalCarrier`. Relabel E3's theorems as "assembly over Data4D" in reports.

**S2.** Rename `Outer.modelH2EquivModelH3` and its two lemmas in `BKKPR20_Step2_CobordismSlide5D.lean:587–598` to `modelH2EquivModelH3R` (or make them `private`). There are three call sites in A and CobordismSlide.

**S3.** Export the fine scale from Prop. 16.1:
```lean
theorem exists_twoScale_prop16_1_output_fine … :
  ∃ OG : TwoScaleProp16_1Output P δ_out η_fill,
    ∀ k, HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 _)
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)
```
or run the existing builder at the fine radius and add `TwoScaleProp16_1Output.mono`.

**S5.** Add `belt_att_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4) …` to `BKKPR20Step2Data5D`, or record `A.R.hi.botEmb = pkg.R.hi.botEmb` so that `C_extra` can be chosen uniformly.

---

## 7. Progress (same ruler as Audit #1) and critical path

Same weights as Audit #1 (Layers 0+1 24%, DET 45%, Outer 29%, final 2%).

| Layer | Audit #1 | Audit #2 | Basis for the change |
|---|---|---|---|
| 0+1 | 95–100% | 95–100% | unchanged |
| DET | 28–36% | 28–34% | Gains: `hCollaredSeq` derived (Builder, Parallel); parallel collar adding; model-torus pieces. Losses: the live hP1B typing is the legacy spec (B4); Ch. 17–18 contributes ~0 to the 1B path (B3′); no Whitehead-level route (B6). Lower figure unchanged. |
| Outer | 55–62% | 55–62% | Step 2/3 pieces compiled, but nothing consumes them yet (S2, S5) |
| Final | 50% | 50% | F1 open |
| **Total** | **52–59%** | **52–58%, lower figure 52%** | 22.8+12.6+16.0+1.0 = 52.4 / 24+15.3+18.0+1.0 = 58.3 |

Critical path for hP1B, in order: B4 retype (a day of edits) → T1 + M1 (finish the torus model trace-exact) → B6 kinky model, with B5 as its precondition → the Ch. 17–18 producer of the parallel step (B3′: height raising, contraction with push-off, cap separation, squeezing into charts; carrying E1 and B5 as output clauses; A4′ decided) → the §28 design producers. The deepest unknown is still the Ch. 17–18 producer; the cheapest high-value action is B4 + S2 + A4′(i)-or-(ii) decision today.

---

## Appendix — the three derivations in one place

1. **(F1) filled-back.** carvedBody ∪ ⋃ ballEmb(H) = H. Attaching S¹×D² ⊂ ∂H with product framing; lk(S¹×{0}, S¹×{w}) = 0 in S³.
2. **Kinky child.** In κ ∪ (balls) ≅ ballEmb_p(H) ≅ D⁴: lk(∂C, ∂C_{induced}) = 0, while lk(∂C, ∂C_{fr_C}) = e(ν, fr_C) + 2μ = 2μ. Hence the induced framing is fr_C − 2μ.
3. **Surface parent.** Σ_1×D² ∪ h_α(t_α) ∪ h_β(t_β) ≅ D⁴. Rolfsen-cancel each dotted circle against its t-framed meridian: γ's two antiparallel strands get t full twists, its framing coefficient is unchanged (lk(γ, L) = 0), and γ becomes ∂(punctured torus with twisted, once-linked bands). Δ = 1 + t_α t_β (t^{1/2} − t^{−1/2})² ≠ 1 when t_α t_β ≠ 0, but γ must be the unknot S¹×{0}.
4. **Legacy genus.** Refill γ by its 0-longitude: carved side 0-surgery on γ ∪ L_ram, triple form t∧(Σx)∧(Σy); stage side Σ̂_g×S¹, form t∧Σ aᵢ∧bᵢ. These are not GL-equivalent for g ≥ 2.
