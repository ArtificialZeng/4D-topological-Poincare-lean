# Claude Opus 5.5 — adversarial interface audit, 2026-12-03

Scope: the four live obligations of `Final/MasterReduction.lean` (`hDET` = `hP1A` + `hP1B`, `hStep1B`,
`hStep2`, `hStep3`) and the in-flight pivots (Pillar 1A twisted model and push, Pillar 1B
non-contractible slice-disc model, Step 1B bounded spread).

Method and limits — read this first:
- Read-only. No `lake build`, no `lean`, no `#print axioms` re-run. Every "compiles"/"EXIT-0" below is
  the team's claim, not re-checked here.
- Several files were being edited while I read them (`BKKPR15_16Stage4PipingAndGluedMatch4D.lean`
  grew from 376 to 3577 lines during the audit; `BKKPR18_28KirbyStageHomeo4D.lean`,
  `BKKPR20_Step1_OneFourTradingAndSameLevel5D.lean`, `BKKPR20_Step1_ZeroFiveElimination5D.lean` and
  the new `BKKPR20_Step1_BoundedSpreadCobordism5D.lean` were all modified after 03:00 +08). Line
  numbers are as of about 03:26 +08 and will drift; declaration names are the stable reference.
- "VERIFIED" below means checked by hand (and for §1.1 also numerically, Appendix A) against the
  Lean definitions. "RISK" means I could not settle it and say what would settle it. Book
  references (BKKPR chapter numbers) are from memory of the text, not re-read today.
- Paths are relative to `poincare4d_modern/Poincare4DModern/`.

## 0. Verdict table

| ID | Sev | Seam | Finding (one line) |
|---|---|---|---|
| O1 | **P0** | Step 1B ↔ bridge | All three Outer obligations are still typed over `WallTrappedSelfIndexedStructure`, whose field `X_self_walls : HasAlternatingWallSigns …` is exactly what Obstruction B says cannot be kept. A bounded-spread adapter that outputs `Regular23…` does **not** discharge `hStep1B` as stated; the obligations must be retyped. |
| A3 | **P0 (gap)** | Pillar 1A | No producer of `Stage3CleanDualOutput`, `OuterCollarMatchesTwistedModel`, `Stage3FramingPushoutTubes` or `Prop16_2PieceControl` exists. The new 16.1/16.2 theorems are assemblies over these. |
| B3 | **P0 (gap)** | Pillar 1B | No producer of `SliceDiscTowerStep4D`, `SliceDiscCh28DesignExtension` or `Pillar1BSliceDiscDesignPackage4D`. These carry BKKPR Ch. 13.2 / 25 / 26 / 28 in full. |
| A4 | **P1, possibly P0** | Pillar 1A, Prop 16.2 | `TwoScaleProp16_2Stage4Data.sphere : CInfFramedSphere M OG.obstacleWExt` must avoid the *own* Whitney collar's closed outer half, which contains both double points p±. The standard Clifford-torus transverse sphere is therefore excluded; the meridian-cap alternative needs dual spheres disjoint from all Whitney handles, which no current structure provides. Settle against the book before anyone proves `Prop16_2PieceControl`. |
| A1 | P1 | Pillar 1A, Θ_model | Θ_model's core tube is disjoint from **thin** sheets (δ = 1/16) — VERIFIED — but **meets** the code's `thickModelSheetA'` and `thickModelSheetB` inside `ball 0 4`. The contract must name thin sheet sets explicitly; Stage 3 framings must be thin in model coordinates. |
| A2 | P1 | Pillar 1A, push | `FramingPushoutTube.fixed_on_axis` + `Stage3FramingPushoutTubes.covers` force every collar face crossed by a sheet to be saturated by that sheet's *extended* normal fibres. Stage 3 must build collars that way; nothing does yet. |
| O2 | P1 | Step 1B | Uniform `R_spread` must survive infinitely many local edits; spread can accumulate along chains of edited blocks. The `spread_of_gap_isolated_blocks` route must be checked to give a bound independent of the number of edits. |
| O3 | P1 | Step 2 | `BKKPR20Step2Data5D.R` keeps the middle-level **type** fixed (`BKKPR20MiddleLevel5D S`). Stabilisation (new cancelling 2/3 pairs) changes the middle level by `# S²×S²`; Step 2 must reach the Kronecker delta by slides/swindles alone or prove the level is unchanged up to diffeomorphism. |
| O4 | P1 | Step 3 | The last clause of `BKKPR20Step3Obligation5D` is universal over all C^∞ Whitney discs `discCInf` and all spheres `L`. It is satisfiable only if `S_big.ObsAll` is chosen to contain the dual-sphere south caps and neck bands that `DoubleTubedCliffordNeckFamily` later needs. Make those objects fields chosen *before* the discs. |
| I1 | P1 | Integration | `Poincare4DModern.Core.smoothClamp2D` / `smoothClamp2D_eq_self` are declared in both `Core/BKKPR15_16Stage3WhitneyDiscGlue4D.lean:63,89` (Pillar 1A chain) and `Core/SmoothGropeSurgeryAndKirby13_2.lean:5625,5642` (imported by Pillar 1B's `BKKPR18_28KirbyStageHomeo4D`). The final DET file must import both: guaranteed environment clash. |
| F1 | P1 | Final | `Final/MasterReduction.lean:1–2` imports `UniverseActualPunctureSmoothing` and `Poincare4D.Freedman.Proper.ActualBareProductConsumer`; `lakefile.toml` requires only Mathlib. The green build depends on an external `LEAN_PATH`. `ActualBareProductConsumer.lean` is in `stable435/formal/Poincare4D/Freedman/Proper/`; `UniverseActualPunctureSmoothing.lean` is **not** under the project root — it exists only in the Git worktrees (`~/Lean4D-worktrees/{integration,claude,claude-q,codex-desk,codex-arc-assembly}/research/git_codex/universe_actual_puncture_smoothing/`). |
| A5 | P2 | Pillar 1A | `twistedHeight` (`BKKPR15_16Stage4PipingAndGluedMatch4D.lean:15`) is piecewise linear (`min`/`max`), so Θ_model is a homeomorphism, not the "global diffeomorphism" of the design note. Harmless today (all Whitney charts are topological `flatChartOfEmbedding`); fatal if any consumer later asks for a C^∞ chart. |
| O5 | P2 | Step 1B | Two parallel bounded-spread structures (`BoundedSpreadMorseStructure5D` in `…OneFourTradingAndSameLevel5D.lean:183` and `BoundedSpreadPure23Data5D` in `…BoundedSpreadCobordism5D.lean:273`) with duplicated curve predicates (`IsPosCollinearCurve` vs `IsPosCollinearCurveBS`). Needs one converter and a joint-import probe. |
| B1 | P2 | Pillar 1B | `kirbyCollarAddingData_of_general_prop26_7_quotient` (`Core/BKKPR18_28SingleNhdSkyscraper4D.lean:606`) is a definitional repackaging; Prop. 26.7 itself lives in its hypotheses. Not wrong, but must not be reported as "Prop. 26.7 proved". |

Checked and found sound (details in the sections): Θ-tube vs thin sheets (§1.1); 3-hop diameter of
the pushed interiors including the two-disc case (§1.2); `IsSpinCompatibleWhitneyCollar` is
satisfiable because the middle level is spin (§4.1); the Step 2 Kronecker target is reachable
without stabilisation in the finite case (§3.5); `MasterReduction` matches `problem.md` in shape
(§4.3); no field of the new Pillar 1B carved-handle model secretly needs contractibility (§2.2).

---

## 1. Pillar 1A — Θ_model, Ψ_push, Prop. 16.1/16.2

### 1.1 Θ_model geometry (`twistedWhitneyModel`) — VERIFIED for thin sheets, FAILS for the code's thick sheets

Code: `twistedHeight t = 3/2 − (5/2)·clamp(8(|t| − 1/8))` (`…PipingAndGluedMatch4D.lean:15`),
`twistedWhitneyModel x = (x₂, x₀/8, twistedHeight x₂ + x₁/8, x₃)` (`:31`), collar domain
`ball 0 4 ∩ {‖u(Θ⁻¹x)‖ > 1}` (`:50`). So, with z = twistedHeight,

Θ({‖u‖ ≤ 1} × ℝ²) = T := { y : (8y₁)² + (8(y₂ − z(y₀)))² ≤ 1 }.

The finger field (`DiffTop/SmoothFlow.lean:828–940`): V = (0, 0, A·b₂(x₂), 0) with
A = 2·smoothTransition(1 − x₀² − x₁²)·b₃(x₃), b₂ = 1 on x₂ ∈ [0, 2] (support (−1, 3)),
b₃ = 1 on |x₃| ≤ 1/2 (support (−1, 1)). x₀, x₁, x₃ are constant along the flow; x₂ solves a 1-D
monotone ODE, so for x₂(0) ≠ 0 nothing new happens: x₂(1) ∈ [x₂(0), x₂(0) + A], and while
x₂ ∈ [−1/16, 2] the speed is ≥ A·b₂(−1/16) ≥ A·(1 − 4·10⁻⁷).

**Thin sheets** A'_thin = finger₁({|x₂| < 1/16, |x₃| < 1/16}), B_thin = {|y₀| < 1/16, |y₂ − 1| < 1/16}:
- T needs |y₁| ≤ 1/8. If |y₀| ≥ 1/4 then z = −1 and T needs y₂ ≤ −7/8, but A'-points have
  y₂ ≥ x₂(0) > −1/16. If |y₀| ≤ 1/4 then ρ² = x₀² + x₁² ≤ 5/64, so A ≥ 2·st(59/64) > 1.9999 and
  b₃ = 1; hence x₂(1) ≥ min(2, −1/16 + 1.9999) > 1.93 while z ≤ 3/2, so y₂ − z > 0.43 > 1/8.
  **A'_thin ∩ T = ∅.**
- B_thin has |y₀| < 1/16 ⇒ z(y₀) = 3/2 ⇒ T needs y₂ ∈ [11/8, 13/8], but B_thin has y₂ < 17/16.
  **B_thin ∩ T = ∅.** The B margin is set by where z crosses 1 ± 3/16: that happens at
  |y₀| ∈ (0.1406, 0.1594), so B's framing may have y₀-radius up to about 0.14, not more.
- The double points p± = (0, ±√½, 1, 0) give ‖u(Θ⁻¹p±)‖ = √(32 + 16) ≈ 6.93 ⇒ handle radius
  ≈ 0.874 > 1/2 (outer half), matching `twistedWhitneyModel_doublePoints` (`:82`).

**Thick sheets used by the code** — `thickModelSheetA = {|x₂| < 1/4}` with **no bound on x₃**,
`thickModelSheetB = {|x₂ − 1| < 1/4}` with **no bound on x₀** (`Core/BKKPR16_1GeometricCasson4D.lean:83–92`):
- B: take y = (0.15, 0, 1, 0): z(0.15) = 1, so y ∈ T, y ∈ thickModelSheetB, ‖y‖ < 4.
- A': take x = (0, 0, x₂, x₃) with x₃ ∈ (1/2, 1) chosen so that 2·b₃(x₃) ≈ 3/2 − x₂(0); then
  finger₁ x = (0, 0, 3/2, x₃) ∈ T ∩ thickModelSheetA' ∩ ball 0 4.

So Θ(core) meets `thickModelSheetA'` and `thickModelSheetB`. This does **not** break the proved
transfer lemma `twisted_matches` (it only uses chart points inside the collar domain), but it means:
1. `Stage3FramingPushoutTubes.avoids_inner_half` (`…PipingAndGluedMatch4D.lean:2976`) is satisfiable
   only if Stage 3's real sheet framings, read in finger-chart coordinates, are **thin**: A' normal
   radius < 1/2 in x₃ (so b₃ = 1) and < 3/8 in x₂; B normal radius < 0.14 in y₀ and < 3/16 in y₂.
2. The slabs are only upper bounds in `OuterCollarMatchesTwistedModel` (`:2669`); a prover who
   discharges it with whole slabs will not get `avoids_inner_half`.

**Fix blueprint (A1).** Add to the Stage 4 interface and prove once in ℝ⁴ (pure real analysis; a
good AGY leaf):
```lean
def thinModelSheetA' : Set (Euc 4) :=
  DiffTop.fingerIsotopy.homeo 1 '' {x | |x 2| < 1/16 ∧ |x 3| < 1/16}
def thinModelSheetB : Set (Euc 4) := {x | |x 0| < 1/16 ∧ |x 2 - 1| < 1/16}
theorem thinSheets_subset_twistedCollarDomain :
    Metric.ball 0 4 ∩ (thinModelSheetA' ∪ thinModelSheetB) ⊆ twistedWhitneyCollarDomain
```
and state `OuterCollarMatchesTwistedModel.moving_sheet/stationary_sheet` with the thin sets. Key
estimates for the proof: `fingerIsotopy_apply_of_two_eq_zero` generalised to arbitrary x₂(0)
(1-D comparison), `st(59/64) > 0.99995`, `b₂(−1/16) > 1 − 10⁻⁶`.

### 1.2 Ψ_push and the 3-hop diameter — VERIFIED (given the tube fields)

`collar_extension_of_flat_interior_of_controlled_push` (`:2832`) needs `hfix`, `hmove`, `havoid`,
`hsmall` at ε_int = chain(chain ε 3) 3, and outputs `W_full_small` at chain ε 3.
- Interior–interior: ψx → x → y → ψy, radii evaluated at hop starts (δ_3 at ψx, ε_int at x, δ_3 at y),
  all ≤ ε_int by `hscale`. Three hops ⇒ < chain ε 3 (ψx). ✓
- Interior–collar: route ψx → x → s → q with s a seam point in `collarMap '' outerCollarInnerOpen`
  ⊆ range W (fixed by ψ, since ψ = id on collars). Again three hops. ✓ (Do **not** route through
  ψs: that is a fourth hop.)
- Collar–collar: one hop. ✓
- Two discs: `Stage3FramingPushoutTubes.pairwise_disjoint` puts each point in at most one tube, so
  each x moves inside one tube of diameter < δ_3 (field `small`), which is what `hmove` asks. ✓

### 1.3 What the push actually requires of Stage 3 — RISK A2

`FramingPushoutTube` (`:2955`): `map : base × ball 0 radius → M`, open embedding, `radius > 1`,
`fixed_on_axis : map p ∈ pushoutFixedSet → p.2 = 0`; and `Stage3FramingPushoutTubes.covers`:
every framing point outside `pushoutFixedSet` has its disc parameter in `base`.
`pushoutFixedSet` contains every collar range (`collarMap '' annulus`, the whole closed annulus).

Consequence: for every disc parameter c, the extended normal fibre over c (minus the core point) is
either entirely inside the fixed set or entirely outside it. The sheets pass through the collars
(p± lie in the outer halves) and leave them through a collar face, so near every exit curve the
collar face must be a union of the sheet's extended normal fibres (radius up to `radius > 1`).
With a generic collar this fails at every exit curve. This is constructible (build the collar's
side faces out of the sheets' extended normal bundles near the exit curves), but it is a real
design constraint on Stage 3 that no current lemma provides, and it must be in the Stage 3
contract before anyone proves `Stage3FramingPushoutTubes`.

Also needed and not yet a field anywhere: framings of distinct discs disjoint outside the collars
(currently only implied by `OuterCollarMatchesTwistedModel.collisions_covered`, i.e. it depends on
the twisted chart covering every collision).

### 1.4 `TwoScaleProp16_2Stage4Data` clause by clause (`Core/BKKPR15_16Stage4SmoothGropeAndDual4D.lean:498`)

| Clause | Verdict |
|---|---|
| `grope`, `finiteDoublePoints` | Fine. |
| `innerCollar` (`:521`) | Consistent: stage 1 of the grope is the W_int disc; punctures sit in ‖u‖ < 1/4 (`punctureBall_norm_lt_quarter`), so the inner annulus 1/4 < ‖u‖ < 1/2 avoids them. |
| `ownClearance` (`:512`) | Consistent: the carrier meets the closed half only along the seam `range b_W`. |
| `crossClearance`, `bodiesDisjoint`, `capBodyDisjoint` | Standard; the outputs of a disjoint-neighbourhood construction. |
| `small` | Fine (local construction). |
| `sphere : CInfFramedSphere M OG.obstacleWExt` (`:506`) + `transverse` + `sphereBodyDisjoint` | **RISK A4 — see below.** |

**A4.** `obstacleWExt = obstacleW ∪ closedOuterAnnuli` (`Core/TwoScaleProp16Interface4D.lean:905`), and
`closedOuterAnnuli` includes the sphere's **own** collar k. `IsTransverseFramedSphereToStage1`
(`:1330`) puts the hemisphere at a stage-1 normal fibre with ‖u_dual‖ + ρ < 1/4 and forbids the rest
from meeting the body. The consumer `hP1B` additionally puts `range (S_W k).framing ⊆ interior (N₀ k)`
with `N₀ k` disjoint from every collar's outer half (`hN₀_outer`), so the restriction is intended.

The trouble: the transverse sphere of a Whitney disc in BKKPR Ch. 16/17 (as I remember it) is the
Clifford torus at one of the paired double points, surgered along the meridians of the two sheets
using their dual spheres. Here p± ∈ `collarMap '' outerCollarClosedHalf` (`whitneyPair_in_collar`),
and in the twisted chart the outer half is the whole chart ball minus the thin tube T. Any Clifford
torus at p± lies in the forbidden set. The alternative — the meridian of stage 1 at u_dual, capped
outside N(W_full) — needs the cap to kill [μ_A, μ_B] with parallel copies of the dual spheres
G'_A, G'_B, so it needs G' disjoint from every Whitney handle (W_int ∪ collar) and every other
grope body. `TwoScaleProp16_1Output` has no such field (`dual'` at `:788` is only constrained against
the discs), and generic Whitney discs meet dual spheres in points.

Why the sphere cannot be built locally from the grope (stage 2 + caps) instead: a regular
neighbourhood N of a capped grope is a 2-handle or a kinky handle, so H₂(N) = 0. Any sphere S ⊂ N
bounds a 3-chain in N, and stage 1 has its boundary on ∂N, so S · stage₁ = 0. A geometric
single intersection is impossible inside N. The sphere has to leave the grope's neighbourhood and
use classes from outside, in practice the dual spheres; that is exactly where the obstacle
`obstacleWExt` bites.

Settle before proving: (a) read the transverse-sphere construction BKKPR uses for Prop. 16.2 and
check where it sits relative to the Whitney collar. (b) If it is the Clifford torus, weaken the
contract: let `sphere k` meet its own collar's outer half away from the attaching region, and
replace `hN₀_outer` (own collar) by "disjoint from the part of the outer half that
`glueOuterCollar` actually uses after Ch. 17–18", provided the height-raising consumer only uses
`S_W k` inside `N₀ k` during the construction (check `Core/BKKPR17_18*`). (c) If the meridian-cap
route is kept, add to `TwoScaleProp16_1Output`:
```lean
dual'_avoid_whitney : ∀ i k, Disjoint (Set.range (dual' i).framing) (Set.range (whitney k).framing)
dual'_avoid_collar  : ∀ i k, Disjoint (Set.range (dual' i).framing) (Set.range (outerCollar k).collarMap)
```
and prove them in Stage 3 — I do not know a construction that gives them without a regress.

### 1.5 Prop. 16.1 producer status

- `exists_twoScale_prop16_1_output` (`Core/BKKPR15_16Stage4Prop16_1Builder4D.lean:860`) needs
  `S : Stage3CleanDualOutput`, `GluedChartsMatch` (Obstruction C: false for the plain chart), `hfill`.
- `exists_twoScale_prop16_1_output_of_stage3` (`…PipingAndGluedMatch4D.lean:3425`) replaces
  `GluedChartsMatch` by `OuterCollarMatchesTwistedModel` + `Stage3FramingPushoutTubes` + collar tubes +
  scale inequalities. That is the right shape. Remaining inputs with **no producer**: the Stage 3
  output itself, the twisted match, the push tubes (§1.3), the collar tubes.
- `one_connected_compl_eta` (Interface `:850`) removes the cores and the closed outer halves. π₁ is
  unaffected by the halves (each is a thickened circle, codimension 3) and the meridians of the cores
  die on the duals; looks satisfiable.

---

## 2. Pillar 1B — Ch. 13.2 / 17–18 ↔ Ch. 25–28

### 2.1 `kirbyCollarAddingData_of_general_prop26_7_quotient` is a repackaging (B1, P2)

`Core/BKKPR18_28SingleNhdSkyscraper4D.lean:606` takes as hypotheses the USC decomposition `D` of
`Ball4` with `S ≃ₜ Ball4/D`, the exact boundary equation `hbdry_eq` (D restricted to `c(·,0)` equals
the BW decomposition on the vertical solid torus), and a `CollaredDefiningSequence` whose
decomposition equals the repositioned decomposition **exactly** (`hCollaredSeq`), then calls
`KirbyCollarAddingData.ofRamifiedBW`. Nothing in it proves Prop. 26.7; nothing in it is false
either. No field of `KirbyCollarAddingData` (`Core/KirbySkyscraperDesign.lean:507`) mentions
contractibility or π₁.

### 2.2 The non-contractible model — no hidden contractibility found

`SliceDiscCarvedHandle4D` (`Core/BKKPR18_28KirbyStageHomeo4D.lean:1172`): carved 2-handles
`ballEmb i : D²×D² ↪ D²×D²` meeting ∂H exactly in `ballEmb i '' verticalBoundaryH`, avoiding the
attaching region; the slice disc is `{0} × D²` of each carved handle and the complement is
♮(S¹×D³). This is the correct Kirby picture of a grope/kinky-handle stage. `SliceDiscTowerStep4D`
(`:2957`) is internally consistent: `nextHomeo_compat` + `nextBody_mono` force next carved balls
inside previous open carves (`nextCarved_nested`), as written; bodies stay inside `T₀.carrier`
because later storeys live in cap charts inside `T₀.intSet` (`capChart_sub_int`).
Strict points to watch (P2): `carved_verticalTrace_range_eq` (`:2971`) asks for **set equality** of
the carved traces with `spec.emb p` — achievable by composing with an ambient isotopy, but every
stage homeomorphism must be post-composed accordingly; `hCollaredSeq` (`:4920`) and
`e_fin_collarMinus` are exact equalities as well.

### 2.3 Producers (B3, P0 gap)

There is no theorem producing `SliceDiscTowerStep4D`, `SliceDiscCh28DesignExtension` or
`Pillar1BSliceDiscDesignPackage4D` (grep for constructors and `Nonempty (…)` returns only the
structure files). `twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_sliceDiscDesign` (`:5274`)
is an assembly over them. What remains is, in BKKPR terms: the Ch. 13.2 stage homeomorphisms for
every stage of every tower (grope stages and kinky-handle stages), Ch. 18 squeezing into cap charts
with the `capChart_*` fields, Lemma 25.3 (`collaredSeq` with exact `hCollaredSeq`), and all of the
Ch. 28 design (`Design_S`, `D_fin`, `e_fin` with two-sided uniform continuity `hbasis_fwd/inv`,
gaps⁺ vs RBC holes). This is the deepest unproved block of the whole tree.

I did **not** audit the Ch. 17–18 height raising, 2-colour cap separation and squeezing files
(`Core/BKKPR17_18*`, `Core/BKKPR18_TowerPermitAndSqueezing4D.lean`) line by line; I cannot certify
that they discharge every hypothesis of Ch. 25–28.

### 2.4 Integration clash (I1, P1)

`smoothClamp2D` and `smoothClamp2D_eq_self` exist with different signatures in
`Core/BKKPR15_16Stage3WhitneyDiscGlue4D.lean:63,89` (used by `BKKPR15_16Stage3LocalMoves4D.lean:56`) and
`Core/SmoothGropeSurgeryAndKirby13_2.lean:5625,5642` (imported by `BKKPR17_18SmoothSurgeryCore4D`,
`BKKPR17_18UnconditionalHeightRaisingAndSqueezing4D`, `BKKPR18_28KirbyStageHomeo4D`). The final
`hDET` needs both chains in one environment. Fix: rename the Stage 3 pair to
`smoothClamp2DUnit` / `smoothClamp2DUnit_eq_self` (two call sites) or make them `private`. Two-minute
edit; give it to whoever owns Stage 3 right now, not to a prover mid-run.

---

## 3. Outer Step 1B ↔ Step 1A ↔ Step 2

### 3.1 O1 (P0): the obligations still demand alternating walls

`BKKPR20Step1BObligation5D` (`Outer/BKKPR20_ActiveEndToEndBridge5D.lean:21–35`) asks for
`∃ S : WallTrappedSelfIndexedStructure hU D eU δ_in`. That structure
(`Outer/WallTrappedSelfIndex5D.lean:8501`) contains
`slabCut_Ioo` (`:8516`), `X_self_walls : HasAlternatingWallSigns r_sm slabCut δ_wall true X_self`
(`:8551`) and `X_self_trapping_Icc` (`:8552`). `BKKPR20Step2Obligation5D` (`:128`) and
`BKKPR20Step3Obligation5D` (`:149`) are universally quantified over the same
`S : WallTrappedSelfIndexedStructure` and `Pure23RegularCobordismPackage5D S`, whose index types
`Σ n, Fin (S.slabCount 2 n)` are defined from `slabCut`
(`Outer/BKKPR20_Step1_SmoothMorseLayerCobordism5D.lean:290`).

If Obstruction B is right, `hStep1B` as stated has no proof route. The pivot only lands if the
bridge is retyped. `WallTrappedSelfIndexedStructure.toBoundedSpreadPure23`
(`Outer/BKKPR20_Step1_BoundedSpreadCobordism5D.lean:703`) goes the easy way (walls ⇒ spread 3);
the needed direction (spread ⇒ walls) is the one that is blocked.

### 3.2 Every wall consumer in Step 1A (exact)

| File:line | Declaration | Uses |
|---|---|---|
| `Outer/BKKPR20_Step1_SmoothMorseLayerCobordism5D.lean:381` | `exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d` | `S.slabCut*`, `S.δ_wall_bounds`, `S.crit_no_wall`, `hX_walls`; calls below at `:525, 554, 556, 558, 561, 569, 578`; slab bookkeeping `:158–267, 401–409, 539–541, 593–624` |
| `Outer/BKKPR20_Step1_SmoothMorseLayerExt5D.lean:1545` (`:1551`, proof `:2512`) | `exists_extended_capped_morse_data_5d` | produces `HasAlternatingWallSignsOn (rExt S) S.slabCut S.δ_wall true X_ext` from `S.X_self_walls` |
| `Outer/BKKPR20_Step1_SmoothMorseLayerAdaptedFlow5D.lean:303` (`:315`; field `:242`) | `exists_adapted_morse2_strip_data_5d`, `AdaptedMorse2StripData5D.X_glob_walls` | `hX_walls`, `wallFreeSlabOn` (`:30`) |
| `…AdaptedFlow5D.lean:1269` | `exists_obstacle_avoiding_flow_5d` | `slabCut`, `hslab_unbdd`, `hδ_pos` (no sign field) |
| `Outer/BKKPR20_Step1_SmoothMorseLayerTrajectories5D.lean:2880` | `exists_morse2_trajectories_data_5d` | `slabCut`, `hslab_unbdd`, `hδ_pos` |
| `Outer/BKKPR20_Step1_SmoothMorseLayerHandles5D.lean:3121` | `exists_lower2HandleLayer_of_morse2Trajectories_5d` | `slabCut`, `hslab_unbdd`, `hδ_pos` |
| `Outer/BKKPR20_Step1_SmoothMorseLayerRegularStrip5D.lean:90` | `HasAlternatingWallSignsOn` (def) | — |
| `…RegularStrip5D.lean:128, 325` | `selfTrappingWindowOn_backward_avoiding`, `…_forward_avoiding` | the two trapping lemmas everything else rests on |
| `…RegularStrip5D.lean:475` (`:486`), `:1040` (`:1051`) | `wallTrappedRegularStripData_5d`, `product_of_wallTrapped_regular_strip_5d` | `hX_walls` |
| `Outer/BKKPR20_Step1_SmoothMorseLayerUpper3Handles5D.lean:141, 340` (`:352`) | neg-wall shift lemma, `exists_upper3HandleLayer_of_morse3Strip_5d` | `hX_walls` |

`…AnnularAndModel5D.lean` has none. The `Step12_*` files have none.

### 3.3 Adapter blueprint (aligns with the scaffold already in `BKKPR20_Step1_BoundedSpreadCobordism5D.lean`)

Step A — replace the two trapping lemmas by one spread lemma (the only place signs are used):
```lean
theorem spreadTrapping_window {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] {r : X → ℝ} {Xv : SmoothVectorField 5 X} {L R : ℝ}
    (hspread : ∀ a b, a ≤ b → ∀ γ, IsPosCollinearCurveBS Xv γ a b → |r (γ b) - r (γ a)| ≤ L)
    (γ : ℝ → X) (hγ : Xv.IsIntegralCurve γ Set.univ ∨ Xv.neg.IsIntegralCurve γ Set.univ)
    (h0 : r (γ 0) ≤ R) : ∀ τ, 0 ≤ τ → r (γ τ) ≤ R + L
```
(backward integral curves are positive-collinear for `X.neg`; `X_self_spread_neg` already exists).
Step B — port the five consumers with `slabCut k := k`, `δ_wall` deleted, "compact slab" replaced by
`sublevel_compact` / `slab_compact` (already in the scaffold), and `hX_walls` replaced by
`hspread` + `spreadTrapping_window`. Output index types stay `Σ n, Fin (S.slabCount j n)` with
`slabCount` graded by `⌊r_sm⌋` (scaffold `:395, 408`). `Regular23SlabControl5D`
(`Outer/Regular23HandleHomologyToSlides5D.lean:1356`) needs only a constant `K`; take
`K = ⌈R_spread⌉ + 2`.
Step C — the main theorem:
```lean
theorem exists_boundedSpreadCobordismPackage_5d (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) : Nonempty (BoundedSpreadCobordismPackage5D S)
```
Step D — retype the bridge (this is the P0 part). Replace in `BKKPR20_ActiveEndToEndBridge5D.lean`:
`WallTrappedSelfIndexedStructure` → `BoundedSpreadPure23Data5D`,
`Pure23RegularCobordismPackage5D` → `BoundedSpreadCobordismPackage5D`,
`Nonempty (CappedBoundaryCollarData5D S)` → `Nonempty (BoundedSpreadPure23Collar5D S)`, and drop the
two pure-2/3 conjuncts (they are fields now). `BKKPR20MiddleLevel5D` and `exists_middleOrientation`
port mechanically: they use only `F_self`, `F_self_smooth_int`, the 5/2 regularity
(`regular_level_five_halves_5d S` → the scaffold's `BoundedSpreadPure23Data5D.regular_level_five_halves`)
and `Wctrl`. The call at bridge `:213` is replaced by the Step C theorem. Keep the old obligation as a lemma
`step1B_new_of_old := fun h … => (h …).map toBoundedSpreadPure23` so nothing proved is lost.
Do Step D **before** any Step 2/3 prover starts, or their work is typed against the dead structure.

### 3.4 O2, O5

O2: `X_self_spread` is one uniform constant. 0/5 elimination and 1/4 trading are infinitely many
local edits. A trajectory can pass through several edited blocks in sequence, and each passage can
add up to that block's diameter. `spread_of_gap_isolated_blocks` (`…OneFourTradingAndSameLevel5D.lean:785`),
`spread_of_height_band_edit` (`:944`) and `spread_of_piecewise_coarse_walls_5d` (`:1704`) look like
the right tools; check that their output constant does not depend on the number of blocks crossed
(it must come from F-height bands that each block uses up, or from gaps the flow cannot recross).
O5: provide `BoundedSpreadMorseStructure5D.toPure23 (hPure23) (hSameLevel) : BoundedSpreadPure23Data5D`
(the two curve predicates have identical bodies) and run one import probe of
`…OneFourTradingAndSameLevel5D` + `…BoundedSpreadCobordism5D` together.

### 3.5 Step 2 (`BKKPR20Step2Obligation5D`) — no falsity found; O3

- `perm : ι ≃ κ`: in the finite case #2 = #3 because χ(W, M₀) = 0; in the infinite case both are
  countably infinite. ✓
- Kronecker delta: for finite handle sets SL_n(ℤ) = E_n(ℤ), so slides plus orientation choices of
  the belt spheres reach the identity without new handles. ✓ For infinitely many handles, the
  controlled analogue needs either swindles inside the existing infinite index sets or
  stabilisation. Stabilisation adds S²×S² summands to the middle level, but `R`'s middle-level
  type is fixed as `BKKPR20MiddleLevel5D S` (`:77`). (O3) Either prove the reduction by slides
  and swindles alone, or identify the stabilised level with the original via an explicit
  diffeomorphism (only plausible when infinitely many S²×S² summands already exist).
- `∀ orient` (`:143`): harmless; the data may flip belt orientations per orientation. ✓
- Belt/attaching spheres embedded and C^∞ framed: standard. ✓

---

## 4. Outer Step 3 ↔ Step 5 ↔ Final ↔ Layer A

### 4.1 Step 3 (`BKKPR20Step3Obligation5D`, bridge `:149–199`)

- Quantifier order `∃ χ pairX pairY, ∀ δ_det, ∃ r …`: the excess pairing is fixed once, which is
  right (the intersection points are fixed). `r` is chosen **after** `δ_det`. With `r = σ ∘ r_base`
  and σ slow enough, every `HasControlDiameter r (chain δ_det …)` clause and the loop-filling clause
  `:187–193` become statements about local finiteness and proper π₁-nullity. That makes the
  obligation easier, and it is consistent with the DET statement (δ_geom uniform over all `M`, `r`),
  i.e. what is really used is a proper π₁-null DET (FQ 2013 Thm 5.4 style). Not a bug; worth
  stating explicitly in the docs so nobody spends time on "genuine" metric control.
- Loop filling needs the middle level simply connected at infinity in the controlled sense. True
  because P = Y∖{q} has a collared end S³×[0,∞) and W is properly homotopy equivalent to P. ✓
- `IsSpinCompatibleWhitneyCollar (C.φ k)` (`Outer/BKKPR20_Step3_UnconditionalFramedDiscs5D.lean:2756`) is
  universal over all immersions `g` with the given collar and all normal frames. The winding parity
  is independent of `g`: two choices glue to an immersed sphere Σ with
  e(ν_Σ) ≡ Σ·Σ ≡ ⟨w₂(M_mid), Σ⟩ (mod 2), and M_mid is spin because
  T M_mid ⊕ ε = TW|M_mid and w₂(W) = 0 (W ≃ P contractible). Frames differ by maps D² → SO(2),
  which have winding 0 on the boundary. So the clause reduces to choosing the collar framing
  correctly (boundary twisting). ✓
- Last clause (O4): `Nonempty (∀ discCInf L, hyp₁ → hyp₂ → DoubleTubedCliffordNeckFamily …)`
  (`:195–199`; structure at `Outer/BKKPR20_Step3_UnconditionalStep3Bridge5D.lean:2538`). Fields such as
  `disc_avoid_neck₁/₂`, `disc_gPos_north`, `disc_gNeg_south` constrain arbitrary discs that are only
  known to avoid `S_big.ObsAll` on ‖u‖ ≤ 63/64. They hold only if `S_big.ObsAll` already contains the
  neck bands and the south caps of the shifted dual spheres. `disc_g_cancel` is automatic (the disc
  boundary avoids the dual's framing by `G_disj_bdy`, so the two opposite parallel copies contribute
  opposite totals); transversality and finiteness are obtained by choosing the shifts `v₁`, `v₂`
  generically (the shifted family is a submersion, so parametric transversality applies). Fix
  blueprint: move `G`, `v₁`, `v₂`, `r₀` and the neck data into `AnnularSphereCollarDualSystem`
  (chosen before the discs), state `ObsAll ⊇ south caps ∪ neck bands` as a field, and keep only the
  disc-dependent parts inside the ∀.

### 4.2 Step 5

`product_of_regular23_and_annularGeomData_and_DET_5d` is reported compiled; consumed at bridge `:247`.
Not re-audited.

### 4.3 `Final/MasterReduction.lean` vs `problem.md`

- Binder list and conclusion at `:26–34` match `problem.md` verbatim (`{M : Type*}`,
  `[TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`,
  `h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`,
  `Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)`). No extra instance arguments. ✓
- It is `poincare_4d_topological_of_active_BKKPR20_pipeline` with four Prop hypotheses; the target
  name `poincare_4d_topological` is not yet a theorem. Report it as conditional.
- F1: the Layer A imports (`:1–2`) are not declared in `lakefile.toml`. Add a `[[require]]` for the
  `stable435/formal` package (`name = "poincare4d"`) and vendor (or `require`) the
  `research/git_codex/universe_actual_puncture_smoothing/` library from the integration worktree,
  pinning its commit. This tree shows as untracked (`??`) in the main checkout's `git status`, so
  the final theorem currently depends on a file that lives only in other checkouts. Record which copy the green build used, then rebuild once with an
  empty `LEAN_PATH` before calling the final file green. Note for whoever re-runs searches:
  `timeout` is not installed in this shell, so `timeout N find … 2>/dev/null` silently does nothing.
- The four obligations are closed Props over all `P` (no dependence on `M`), so the reduction is
  not vacuous by construction; none of the four was found false here. O1 and A4 are the two places
  where a stated obligation may have no proof.

---

## 5. Honest progress and critical path

Same ruler as my 2026-12-02 audit (weights from the old ledger regrouped: Layers 0+1 about 24%,
DET 45%, Outer 29%, final wiring 2%; the 24%/2% split is my approximation).

| Layer | 12-02 | 12-03 | Basis for the change |
|---|---|---|---|
| 0+1 (base, decomposition) | 95–100% | 95–100% | unchanged |
| DET (Pillar 1A + 1B) | 25–35% | 28–36% | 16.1 and 16.2 assemblies, slice-disc pipeline to `hP1B`; all deep producers still absent (A3, B3) |
| Outer (Steps 1–5) | 50–65% | 55–62% | Step 1A and Step 5 compiled; Step 3 type fixed; Step 1B pivot not yet wired (O1); Steps 2/3 geometric content open |
| Final wiring | 0% | 50% | reduction compiles conditionally; packaging F1 open |
| **Total** | **≈ 49–59% (reported "about 50%")** | **≈ 52–59%, lower figure 52%** | |

Arithmetic (lower / upper): 12-02 = 24·0.95 + 45·0.25 + 29·0.50 + 2·0 = 48.6 / 24 + 15.8 + 18.9 + 0 = 58.6;
12-03 = 22.8 + 12.6 + 16.0 + 1.0 = 52.4 / 24 + 16.2 + 18.0 + 1.0 = 59.2. Nothing in this audit was
closed by a machine check of mine; the DET and Outer increments are assemblies over open producers.

Distance to 100% by obligation (my estimate):
1. `hStep1B`: closest. Retype (O1) + port five lemmas (§3.2) + finish 0/5 and 1/4 in bounded
   spread. Mostly engineering. 1–2 weeks with one strong prover.
2. `hStep2`: algebra largely in `Regular23HandleHomologyToSlides5D`; geometric realisation of slides
   on annular framed spheres and O3 remain. 2–3 weeks.
3. `hStep3`: collars, duals, spin framing, necks for excess pairs; heavy. 3–5 weeks.
4. `hP1A`: Stage 1–3 producer + A1/A2/A4 contract repairs + 16.2 piece control. 4–8 weeks.
5. `hP1B`: Ch. 13.2 stage homeomorphisms, squeezing, Lemma 25.3, Ch. 28 design. The deepest block;
   6–12 weeks, and the largest uncertainty.
Basis: judgement only — the sizes of comparable compiled files (the Step 1A files that mention
walls total about 15k lines; the Pillar 1A Stage 4 files about 6.7k) and no measured prover rate on
this tree. Treat every figure as ±50%. These do not add up to "a few days"; the critical path is
Pillar 1B.

### Top 3 assignments

1. **Codex slot 1 — O1 retype + Step 1 adapter (§3.3, Steps A–D).** Highest leverage per hour: it
   fixes the types that Steps 2 and 3 will be proved against. Do Step D first (an hour of edits),
   then A–C. Acceptance: bridge and `MasterReduction` recompile with the new `hStep1B`; the old
   obligation implies the new one.
2. **Codex slot 2 — Pillar 1A contract freeze before proving Stage 3.** (a) the thin-sheet lemma
   of §1.1 (hand the ℝ⁴ estimate to an AGY prover as a leaf); (b) add the collar-face saturation
   requirement (A2) and the distinct-framing disjointness to the Stage 3 contract; (c) resolve A4
   against the book and change `TwoScaleProp16_2Stage4Data.sphere` / `hN₀_outer` if needed. Only
   then start the `Stage3CleanDualOutput` producer.
3. **Codex slot 3 — Pillar 1B feasibility on one stage.** Prove `Nonempty ModelPuncturedTorusSliceDiscModel`
   (`Core/BKKPR18_28KirbyStageHomeo4D.lean:2160`) and the kinky-handle analogue, i.e. the Ch. 13.2
   identification for one model stage with exact BW traces. This tests whether
   `SliceDiscTowerStep4D` is constructible before anyone builds the full tower.
   AGY in parallel: an independent attacker (Carbon) on `SliceDiscCh28DesignExtension`'s exact
   equalities (`hCollaredSeq`, `e_fin_collarMinus`) and the I1 rename as a two-line chore.

---

## Appendix A — numerical check of §1.1

Script: `/tmp/claude_audit_scripts/theta_check.py` (outside the repo; RK4 on the 1-D finger ODE,
Mathlib's `ContDiffBump`/`smoothTransition` formulas, random samples in `ball 0 4`). It reports the
minimum of ‖u(Θ⁻¹ y)‖ over each sheet set; the core tube is ‖u‖ ≤ 1 and the inner collar is
‖u‖ < 1/3 → 1 in euclidean handle coordinates.

Run of the focused variant `theta_check_fast.py` (40 RK4 steps; A'-samples restricted to
|x₀| ≤ 0.35, |x₁| ≤ 0.2, where the tube is; 20k–100k samples per set; 70 s):

```
A'_thin d=1/16                         min ||u_euc|| = 3.5017  at (-0.065, 0.008, 1.938, -0.039)
B_thin d=1/16                          min ||u_euc|| = 3.5009  at (-0.003, -0.005, 1.062, -0.053)
A'_thin d=1/4 (|x3|<1/4)               min ||u_euc|| = 1.9879  at (-0.099, -0.002, 1.748, -0.162)
thickModelSheetA' (|x2|<1/4, x3 free)  min ||u_euc|| = 0.1094  at (-0.019, -0.001, 1.486, 0.678)
thickModelSheetB                       min ||u_euc|| = 0.0222  at (0.159, -0.002, 0.829, 1.451)
```

Thin sheets stay at ‖u‖ ≥ 3.5 (outer half, far from the core tube ‖u‖ ≤ 1); the code's slabs
reach ‖u‖ ≈ 0.11 and 0.02, i.e. inside the core tube and inside the inner collar. The witnesses
match the hand counterexamples of §1.1 (x₃ ≈ 0.68 for A', y₀ ≈ 0.159 for B). Sampling is evidence,
not proof; the hand argument in §1.1 is the proof sketch for the Lean lemma.
