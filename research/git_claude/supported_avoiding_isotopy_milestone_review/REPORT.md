# REPORT — CL-SUPPORTED-AVOIDING-ISOTOPY-MILESTONE-REVIEW

- Contract: integration `fddc2c63c`.
- Reviewer: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/supported_avoiding_isotopy_milestone_review/`.
- ACK: `9f7fb82ce`. Date 2026-10-24.

**Disclosure.** I authored three suppliers this chain consumes:
- GP-a `110cc9b61`: `ActualArcAnnulusBadDifferenceProof.family`, consumed at `SupportedTranslationMain.lean:17`, and
  `finrank_complex_sq`, consumed at `FiniteChartAvoidanceMain.lean:18`;
- the finite-chart extension `cd351e59a`, consumed through the isotopy;
- the finite-chart isotopy `ba6b9c38b`: `ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds`, consumed at
  `FiniteChartAvoidanceMain.lean:26`.

My independence covers ROOT's proof bodies and assembly only, not the full dependency tree. This is not human-expert
acceptance.

The DG `Perturbation` reference module is byte-identically overlaid and is NOT counted as new mathematics.

## 1. Verdict

| root commit | scope | verdict |
|---|---|---|
| `ee6c86481` (handoff `0991b520e`) | actual_supported_translation | **PASS_WITH_SCOPE** |
| `4416b6a3f` (handoff `91f9be91b`) | actual_compact_supported_avoidance | **PASS_WITH_SCOPE** |
| `eb97d202e` (handoff `e0d4ce28a`) | actual_supported_cutoff_isotopy | **PASS_WITH_SCOPE** |
| `9fa54d4a3` (freeze `af3ed21ab`, handoff `fc68b897a`) | actual_finite_chart_avoiding_isotopy | **PASS_WITH_SCOPE** |

The proof commit of actual_finite_chart_avoiding_isotopy WAS present at read time, so it is reviewed here and is not
pending.

| what instantiating the consumer needs | status |
|---|---|
| native ANNULUS pieces (the terminal annular shadow in canonical chart coordinates) | **MISSING**: the first producer, §5 |
| native ARC pieces (the Casson-move arcs of changed `C_j`) | **BLOCKED** upstream on the 4.2 reembedding, §6 |

**What the chain proves**, on the SAME original finite quotient `FiniteKinkPlumbing.Space sign`:
- Take finitely many abstract arc pieces `a j : ℝ → Ambient` and annulus pieces `b k : ℝ × ℝ → Ambient`, each
  differentiable on a compact parameter set inside one actual canonical chart source `sourceSet i`.
- Assume their old intersections lie in an open core ball `ball c r`, with `closedBall c R ⊆ sourceSet i`.
- Then there is an actual ambient isotopy `H` with:
  - joint forward and inverse continuity;
  - `H 0 = id` and stationarity for `t ≥ 1`;
  - one common literal compact support;
  - the whole physical boundary fixed at all times;
  - the both-direction pointwise original chart marking;
  - `H 1` separating every chart image of an arc piece from every chart image of an annulus piece.

The underlying local move is produced from scratch: the cutoff, the shell bound, the small vector, the homeomorphism and
the jointly smooth isotopy.

**NOT claimed:**
- that the pieces are Freedman's native arcs and annuli;
- Stage PS, full general position, framing, the 2-disk case (0+1<2), Whitney/DET, 4.3–5.1, or the original theorem.

The original theorem remains OPEN. I give no completion percentage.

## 2. Evidence re-checked (no rebuild)

- **Receipts.** All 18 final receipts were re-hashed:
  - translation 5, compact 4, cutoff 4 plus the overlaid `Perturbation`, avoiding 4.
  - The source sha256 equals the blob at the proof commit and the live file. `exit_code 0`.
  - The logs have 0 `warning:`, 0 `error:` and 0 `sorry`.
  - Every receipt's `olean_sha256` equals the live olean.
- **Frozen sources.** Each frozen Target/Raw is byte-identical between its freeze commit (`be5eadbcc`, `8f2d41d2b`,
  `e1d66163e`, `af3ed21ab`), its proof commit and the live file.
- **Audit logs.**
  - The owned-declaration counts are ALL15, ALL7, ALL7 and ALL4.
  - The transitive closures are 41404, 47019, 47412 and 48134.
  - The axioms are exactly `propext`, `Classical.choice` and `Quot.sound`.
  - There is no owned axiom, unsafe, partial or implementedBy declaration.
  - The exactRaw consumer is present.
- **Supplier pins.**
  - The avoiding scope pins my `ChartIsotopy*` source hashes (`VERIFICATION.json`).
  - I re-checked that these equal the blobs at `ba6b9c38b`, and that all nine of my supplier oleans (isotopy,
    extension and GP-a) equal their receipt `olean_sha256`.
  - So the root consumed exactly my sealed objects.
- **The `Perturbation` overlay.**
  - `vendor/DifferentialGeometry/Topology/Diffeomorph/Perturbation.lean` is byte-identical (`cmp`, sha256 `0f82bacd…`)
    to `stable435/differential-geometry/DifferentialGeometry/Topology/Diffeomorph/Perturbation.lean`. It imports
    Mathlib only, and its compile has exit 0 and zero warnings.
  - The canonical DG build has no `Topology/Diffeomorph` oleans at all, so the overlay shadows nothing.
  - In the cutoff scope, `objects/DifferentialGeometry/` contains only this olean. Resolution therefore fails closed for
    any other DG module.
  - The avoiding scope uses a union overlay (`environment/reference_overlay.json`): read-only symlinks into the
    canonical DG tree, plus this one olean.
  - No other root of the avoiding LEAN_PATH contains a `Poincare4D` or `Mathlib` directory, so there is no shadowing.

## 3. Contract checks (source lines are root's files at the proof commits)

`T`/`C`/`M` abbreviate `SupportedTranslationTarget/Core/Main.lean`. `CA*`, `CI*` and `FA*` are the
CompactAvoidance, CutoffIsotopy and FiniteChartAvoidance files.

| # | contract check | evidence | verdict |
|---|---|---|---|
| 1 | Smallness actually gives invertibility | `C:28-40`. `L` comes from `ContDiff.lipschitzWith_of_hasCompactSupport`, with `η = 1/(L+1)`. Then `push_approximates` (`C:13-25`, `ApproximatesLinearOn` against `id` with constant `L‖v‖₊`) and `ApproximatesLinearOn.toHomeomorph` with `L‖v‖₊ < 1` (`C:37-40`) CONSTRUCT the homeomorphism. In the isotopy, `Diffeomorph.addLipschitzIsotopy hf hlip hc` (`CIMain:35`) has `hlip` proved at `CIMain:27-34` and `hc` at `:22-25`. Nothing is assumed. | PASS |
| 2 | The literal cutoff formula and both displacement bounds | `Move` (`T:23-27`): `h x = x + ρ x • v`, smooth `h`, `h = (·+v)` on `K`, `h = id` on `Wᶜ`, compact support of `h - id`, `dist (h x) x ≤ ‖v‖` and `dist (h.symm x) x ≤ ‖v‖`. Proved at `C:41-63`; the inverse bound comes from the forward one at `h.symm x` (`C:61-63`). The isotopy carries `Move ρ K W (smoothTransition t • v) (h t)` for EVERY `t` (`CITarget:15`, `CIMain:40-49`). | PASS |
| 3 | A generic finite-dimensional norm on ℂ×ℂ, not an inner-product product norm | Every theorem is over a generic `[NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]` (`T:32,43`, `CATarget:20-21`, `CITarget:22-23,29-30`). The cutoff for an arbitrary finite-dimensional norm is `exists_normed_ball_cutoff` (`CAMain:29-37`, `ContDiffBump` through `BumpFunction.FiniteDimension`). The only Euclidean clause is `T:35-38`, on `EuclideanSpace ℝ (Fin 4)`, which is a valid inner-product space; it is not used for ℂ×ℂ. `FAMain:17-18` instantiates `V := Ambient` with `finrank_complex_sq`. **Probe R1** shows `Ambient = ℂ × ℂ` by `rfl`, `‖p‖ = max ‖p.1‖ ‖p.2‖` (`Prod.norm_def`), and no `InnerProductSpace ℝ Ambient` instance. Balls are therefore sup-norm polydisks. | PASS |
| 4 | Compactness plus the old intersection in the OPEN core give a positive shell bound, including empty families | `compactShellTarget` (`CATarget:12-15`) assumes only compact `A`, closed `B`, open `U` and `A∩B ⊆ U`. Its proof (`CAMain:13-25`) applies `Metric.exists_pos_forall_lt_edist` to the compact `A \ U` and the disjoint closed `B`, which also holds when `A \ U` or `B` is empty. The consumer (`CAMain:43-54`, `CIMain:69-81`) builds `A`, `B` as finite unions of the compact images (empty when `ι`/`κ` is empty) and uses `U = ball c r`. The premise is `⋃∩⋃ ⊆ ball c r` (`CATarget:27`, `FATarget:22`). Points outside the core `closedBall c r` are outside `U`, so the bound applies (`CAMain:51-54`). | PASS |
| 5 | One vector across all pairs | `M:16-18`: one `v` from my GP-a `family … .2 (min η (min δ ε))`, with `havoid : ∀ i j, Disjoint ((·+v) '' I i) (b j '' J j)`. Every pair uses this same `v` (`M:26-37`), split by `a i s ∈ K` (exact translation) versus the shell bound (`‖v‖ < δ`). | PASS |
| 6 | Parameter-piece endpoints included | `I i`, `J j` are arbitrary (compact) sets, and `DifferentiableOn` is within-set (`T:47`, `CATarget:25-26`). Disjointness is over the WHOLE images `… '' I i`, `b j '' J j` (`T:51`, `CITarget:40`, `FATarget:41-42`). For example `I = Icc 0 1` includes both endpoints. | PASS |
| 7 | Cutoff closed support inside the requested OPEN outer ball | `Cutoff … ∧ tsupport ρ ⊆ W` (`T:17-18`) with `W = ball c R`. `CAMain:32-37` uses the bump with outer radius `(r+R)/2 < R`, so `tsupport = closedBall c ((r+R)/2) ⊆ ball c R`. | PASS |
| 8 | All-time identity for `t ≤ 0`; stationary for `t ≥ 1` | `IsotopyControl` (`CITarget:16`): `∀ t ≤ 0, h t = refl` and `∀ t ≥ 1, h t = h 1`, proved at `CIMain:50-57` from `smoothTransition.zero_of_nonpos/one_of_one_le`. On the quotient, `FATarget:33-34` states only `H 0 = refl` and `t ≥ 1 → H t = H 1`. **Probe R1** derives `∀ t ≤ 0, H t = refl` for the REAL producer from its marking and support outputs (`nonpos_refl`, `produced_nonpos_refl`; std3). | PASS (observation O1) |
| 9 | Genuine joint inverse smoothness | `ContDiff ℝ ∞ (fun z => (h z.1).symm z.2)` (`CITarget:18`) is discharged by the reference `Diffeomorph.contDiff_addLipschitzIsotopy_symm` (`CIMain:59`; `Perturbation.lean:195-197`). That lemma rests on `contDiff_addLipschitz_symm` (`Perturbation.lean:115`, implicit-function `ImplicitContDiff`), inside the std3 closure. The forward map uses `contDiff_addLipschitzIsotopy` (`:189-191`). On the topological quotient, the consumer correctly asks only for joint continuity (`FATarget:31-32`), obtained from the local `ContDiff.continuous` (`FAMain:28`). | PASS |
| 10 | The endpoint equals the avoiding map | `CIMain:83-86`: `H 1 = g`, by `Homeomorph.ext` through both literal formulas with `smoothTransition 1 = 1`, where `g` is the move whose avoidance was proved. The avoidance is then transported (`CIMain:87`). `FAMain:31-33` takes the quotient disjointness at `t = 1` from the same `havoid` through the extension's disjointness transport. | PASS |
| 11 | No arbitrary replacement of the original chart; no dropped physical boundary | `FATarget:13,26,29-30,35-38` use the literal `FiniteKinkPlumbing.Space sign`, `chartMap sign i`, `sourceSet i` and `FiniteKinkBoundary.boundarySet sign`. Boundary fixation at all times, both directions (`FATarget:38`), comes from my `ba6b9c38b` (via `chartMap_not_mem_boundary`). The support is the literal compact `chartMap '' (val⁻¹' closedBall c R)` (`FATarget:35-37`). There is no success, move or isotopy premise; `FAMain:17-28` constructs everything. | PASS |

**Inputs, not supplied by this family theorem.** Exactly the geometric premises remain:
- `FATarget:18`: `closedBall c R ⊆ sourceSet i`;
- `:19-21`: compact parameter sets, `DifferentiableOn`, and images in `sourceSet i`;
- `:22`: the localization `⋃∩⋃ ⊆ ball c r`.

The pieces `a`, `b` are ABSTRACT generic maps. No native arc or annulus is supplied.

## 4. Observations (none blocking)

- **O1.** The quotient target omits `∀ t ≤ 0, H t = refl`. It is derivable, as probe R1 shows.
- **O2.** A single `Move` (`T:23-27`) carries forward smoothness only. Joint inverse smoothness lives in
  `IsotopyControl` (`CITarget:18`), which is where the consumer needs it.
- **O3.** The shell bound `δ` is an INPUT of `supportedAvoidanceTarget` (`T:49`). It is discharged internally from
  compactness in `4416b6a3f`, `eb97d202e` and `9fa54d4a3`, so no success premise survives in the final consumer.
- **O4.** The four root audits check transitive std3, owned safety and exactRaw. They have no import whitelist and no
  REQUIRED-name list (unlike my gates). The suppliers' identity rests on the `VERIFICATION.json` source hashes. My
  olean-hash re-check (§2) closes that gap for this milestone.
- **O5.** In the cutoff scope, the gate's owned set includes `AuditCutoffIsotopy` with 0 named declarations (its checks
  are `example`s). This is consistent with its `MODULE … 0` line.

## 5. FIRST remaining ORIGINAL geometric producer: the terminal shadow in chart coordinates (MISSING)

**Source.** Freedman 1982 p.389:
- the upper boundary of `a^i` is the core circle of the i-th kinky handle;
- its shadow under the mapping-cylinder collapse of `T_4°` is the annulus `A^i`;
- `A^i` meets the intermediate levels `(∂T_4°)_k` in circles;
- "by general position (of points and arcs in a 2-disk and arcs and annuli in a C_j)" the slices `A^i ∩ C_j` are
  embedded annuli.

The arcs-and-annuli case in a 4-dimensional `C_j` (1+2<4) is exactly the case this consumer handles.

**What is canonical and native now (topological only).**

| object | source |
|---|---|
| `TerminalShadowFamily` with `circle`, `marked`, `annuli_embedded`, `endpoints`, `avoids_spine`, `avoids_negative`, `level_slices`, `annuli_disjoint` | `TerminalAnnularShadowsTarget.lean:19-45`, proved at `1ea969c9a` |
| `shadow T N γ r s = actualRay ∘ (γ, convexComb r s)` and `layer T N t = actualRay (·, t)` | `StageBoundaryLayersTarget.lean:17-24` |
| `actualRay` | `StageRaySeam.lean:70`; restriction to a block at `actualRay_local` `:82` |
| terminal blocks (`d = N`) use `blockRay` on `positiveLift`, valued in the SAME block (docstring `:66-67`) | `StageRayPieces.lean:68-78` |
| `blockRay sign (b,t) = FiniteKinkRetraction.homotopyFun sign (1−t, b)` | `KinkyBlockCylinderMap.lean:26-30` (`actual_kinky_block_mapping_cylinder`) |
| `homotopyFun` acts piecewise | `FiniteKinkRetraction.lean:77,96-108` |

The pieces of `homotopyFun`:
- outside and outer-mark pieces: `(base, normalContraction t n)` with `normalContraction t n = (1−t)•n`
  (`GlobalPlumbingRetraction.lean:23-28`, linear);
- local patch `k`: `localHomotopy = closedPlumbingHomeomorph⁻¹ ∘ localSDR.homotopy ∘ closedPlumbingHomeomorph`
  (`GlobalPlumbingRetraction.lean:52-58`).
  - `localSDR.homotopy` is `homotopyAmbient C (t,p) = lineMap p (retractionAmbient C p) t`
    (`LocalPlumbingRetraction.lean:67,112,135-150`).
  - Its clipped coefficient is `coefficient C a b = min 1 (max 0 (C(a−b)/a))` with `a = ‖p.1‖`, `b = ‖p.2‖`
    (`:22,38`).

The terminal circle is `coreCircle sign k = tube sign k (·, center sign k)` (`ExplicitFiniteGeneratorTubes.lean:112`).
In old coordinates it is `BoundaryPeriodicFamily.coreCircle (sign k) = periodicFamily (·, zeroTransverse)`
(`BoundaryPeriodicFamily.lean:157,177`). That family is pasted from a local-patch family and an outside family, so the
circle, and hence the annulus, crosses the local-patch, outside and seam charts (`ChartIndex`,
`FiniteOrientationTransitions.lean:59-78`).

**What is NOT available anywhere.** I checked `StageAnnularShadow.lean:17-64` and `TerminalAnnularShadowsMain.lean`.
- The shadow facts are derived abstractly, from `positive_injective` and `actualRay_away`.
- No lemma expresses `shadow` in canonical chart coordinates.
- No lemma places it in a chart source `sourceSet`, or in the block's physical interior.
- No differentiability statement exists.

**Bounded next signature.** This is PROPOSED, not frozen and not compiled. It supplies the consumer's `b` with native
data:

```lean
-- in a scope importing TerminalAnnularShadowsMain + FinitePhysicalInteriorCover
def terminalShadowChartPiecesTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ) (F : ActualTerminalAnnularShadows.TerminalShadowFamily T N)
    (q : ActualTerminalAnnularShadows.TerminalPort T N) (r s : unitInterval), 0 < r → r < s → s < 1 →
    ∃ (m : ℕ) (c : Fin m → FiniteOrientationTransitions.ChartIndex (T.kinkCount N q.1))
      (J : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → GlobalSelfPlumbing.Ambient)
      (θ : Fin m → ℝ × ℝ → loopCircle × unitInterval)
      (hb : ∀ e p, p ∈ J e → b e p ∈ FiniteOrientationTransitions.sourceSet (c e)),
      (∀ e, IsCompact (J e)) ∧ (∀ e, DifferentiableOn ℝ (b e) (J e)) ∧
      (∀ e, ContinuousOn (θ e) (J e)) ∧ (⋃ e, θ e '' J e) = Set.univ ∧
      ∀ e p (hp : p ∈ J e),
        ActualCorrectedInfiniteCasson.stageBlock T N N le_rfl q.1
            (FiniteOrientationTransitions.chartMap (T.sign N q.1) (c e) ⟨b e p, hb e p hp⟩) =
          ActualStageBoundaryLayers.shadow T N (F.circle q) r s (θ e p)
```

Its three obligations are genuinely native.

- **(M) Marking.** `shadow (F.circle q) r s (z,u)` must equal
  `stageBlock N v (homotopyFun (T.sign N v) (1 − convexComb r s u, coreCircle (T.sign N v) k z))`.
  - This follows from `F.marked` (`TerminalAnnularShadowsTarget.lean:21-22`), `actualRay_local` (`StageRaySeam.lean:82`),
    the `d = N` branch of `localRay` (`StageRayPieces.lean:75-78`) and `blockRay` (`KinkyBlockCylinderMap.lean:26`).
  - It is plumbing only, but it does not exist yet.
- **(L) Location.** `b e '' J e ⊆ sourceSet (c e)`. Since `chartMap_not_mem_boundary`, this FORCES the terminal rays
  at times in `[r,s] ⊆ (0,1)` to leave `FiniteKinkBoundary.boundarySet (T.sign N v)`.
  - This is NOT proved. The Stage-level `avoids_spine` and `avoids_negative` do not imply it.
  - On outside pieces, the ray only contracts the normal coordinate, so a circle point whose base coordinate lies on a
    base-boundary or corner piece would stay on the physical boundary. My `3576b7b30` found the original tube meets its
    own concave corner torus.
  - If that happens for `t ∈ (0,1)`, this producer is BLOCKED on that sub-arc, and the exact obstruction must be
    reported rather than the premise weakened.
- **(D) Differentiability.**
  - On outside and outer-mark charts, the formula is linear in the normal coordinate and inherits the smoothness of
    `periodicFamily`.
  - On the local-patch chart, the formula involves `min/max` clipping and `‖·‖`. It is NOT globally smooth, so each
    `J e` must be a closed region where one branch of `coefficient` holds (`DifferentiableOn` within that set), or a
    proof must show the annulus stays in one branch.
  - Chart transitions are affine (`hasFDerivAt_transition`, `FiniteOrientationTransitions.lean:148`).

The parameters `θ e` lift angles from `loopCircle`. The `J e` are compact rectangles split at chart and branch
transitions. `s < 1` excludes the top end, which lies on the positive (physical) boundary (`top_marked`). `0 < r`
excludes the zero-time spine, where the projection is not injective for negative kinks (my `04813b84e`).

## 6. What comes after this producer, in order

1. **(G2) Native ARCS: BLOCKED.**
   - Freedman's arcs are "the finite number of smooth arcs" along which `Q^j` differs from `C^{j−1}` (p.389; Addendum
     to Lemma 3.1), inside the changed `C_j = T_4^{j−1} − T_4^j`.
   - These exist only after the Theorem 4.2 reembedding. Root's `actual_reembedding_contract` handoff states its
     existence is NOT PROVED.
   - So no native arc family exists, and the consumer's `a` stays abstract until then.
2. **(G3) Localization and multi-chart composition.**
   - The consumer needs the old intersections in ONE ball `ball c r` with `closedBall c R ⊆ sourceSet i`.
   - The native annulus crosses several charts (§5). That needs a clustering of the intersections, and a finite
     composition of per-chart isotopies in which later moves do not recreate removed intersections.
   - Neither is provided. My `cd351e59a` clause (5) supplies a support ball at every interior point.
3. **(G4) Block-to-Stage transport.**
   - `H` acts on `FiniteKinkPlumbing.Space (T.sign N v)`.
   - Acting on `Stage T N` needs the off-seam open embedding of the supported region through `stageBlock`, plus the DG
     family extension.
   - This is assembly, not new geometry.
4. **Still open beyond these:** framing (p.378 zero framing), the 2-disk point/arc case, Stage PS, 4.3–5.1, infinite
   Casson/design/shrinking, embedded Whitney/DET, cancellation/product/smoothing, and the original theorem.

## 7. Probe

There is one discriminating probe, `build/probes/R1.lean`, archived as `runs/001-R1`. It used root's avoiding
environment verbatim (`environment/probe_environment.json`) and a 240 s / 6 GiB self-watchdog: exit 0, zero warnings,
std3, 3.0 s. See `PROBE_PROVENANCE.md`. It is not a receipt and not a new producer.
