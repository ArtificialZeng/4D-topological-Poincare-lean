# W2-FAB2 — handover (rewritten 2026-12-05T22:45Z)

Lane: **FAB2** (worker lane of the 4D TOPOLOGICAL Poincaré formalization,
`poincare4d_modern`). Running **unsupervised** per `coord_lead/W2/FAB2/GOALS.md`
(the project is paused for every other lane; FAB2 keeps running).

**Standing truth: the theorem is OPEN.** Nothing below claims closure of the Poincaré
theorem. Every "PROVED" here means: *a compiled Lean theorem exists in a FAB2 file whose
`#print axioms` shows only `propext, Classical.choice, Quot.sound`, with no `sorry`,
`admit`, `axiom`, `unsafe`, `implemented_by` or `native_decide`.*

## Goal status

| Goal | Status | Evidence |
| :--- | :--- | :--- |
| **G1** `Core/P1BFAB2_TowerAssembly4D.lean` + implication to the residual | **PROVED BUT VACUOUS** → **REPAIRED** | `P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly` (vacuous); the refutation `FAB2AssemblyData_inhabitation_refuted` proves *why*; the repaired chain is `Core/P1BFAB2_AssemblyDataV2.lean` + `Core/P1BFAB2_TowerAssemblyV2.lean` (non-vacuous) |
| **G2** residual #5 `P1BSeparatedGeometricTowerAssemblyV3` | **PARTIAL — geometric base compiled** | the model chart, the doubled-radius bridge, the linear model `FramedCircle` ingredients, the germ-freedom facts and the **architecture survey** are compiled. The **four-level tower in an ambient chart** and the **fixed collar** are NOT built |
| **G3** Pillar B body, two-level body implementation of `Accept/A9b.lean` | **OPEN** | A9 stopped without `Accept/A9b.lean`; its compiled modules are listed below |
| **G4** residual #4 `P1BHeight2CoreCapSeparationV3` + P1C's `P1CSelectedCrossingMeridianFills` | **PARTIAL** | two of the three missing fields of `V3BalancedCoreCaps` are now discharged in compiled form: `cap_balance` (injective-core case) and `coreBoundary_pair` (**fully derived** from the already-demanded pairwise framing disjointness). The general `cap_balance` (`k₊ = k₋`) and P1C's residual remain OPEN |
| **G5** `theorem fab2_closed : hP1B_v3` in `Accept/FAB2.lean` | **OPEN** | depends on G2 and G4 |

## Files (all FAB2-owned; compile status and last build)

Build command for every file below (unless stated otherwise):

```sh
zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/<FILE>.lean
```

| File | Status | Result |
| :--- | :--- | :--- |
| `Core/P1BFAB2_AssemblyData4D.lean` | COMPILES | exit 0 |
| `Core/P1BFAB2_TowerAssembly4D.lean` | COMPILES | exit 0 — but the reduction in it is **vacuous** |
| `Core/P1BFAB2_ModelChart4D.lean` | COMPILES | exit 0, 16 lemmas, axioms clean |
| `Core/P1BFAB2_GermRefutation4D.lean` | COMPILES | exit 0, axioms clean |
| `Core/P1BFAB2_AssemblyDataV2.lean` | COMPILES | exit 0, axioms clean |
| `Core/P1BFAB2_TowerAssemblyV2.lean` | COMPILES | exit 0, axioms clean |
| `Core/P1BFAB2_ModelFramedCircle4D.lean` | COMPILES | exit 0, 9 lemmas, axioms clean |
| `Core/P1BFAB2_SmoothModelChart4D.lean` | COMPILES | exit 0, 2 lemmas, axioms clean |
| `Core/P1BFAB2_DoubledRadiusBridge4D.lean` | COMPILES | exit 0, 5 lemmas, axioms clean |
| `Core/P1BFAB2_FramedCircle4D.lean` | COMPILES | exit 0, 6 lemmas, axioms clean |
| `Core/P1BFAB2_GermFreedom4D.lean` | COMPILES | exit 0, 5 lemmas, axioms clean |
| `Core/P1BFAB2_ArchitectureSurvey4D.lean` | COMPILES | exit 0, 4 theorems, axioms clean — **the dependency graph of G2/G3/G4** |
| `Core/P1BFAB2_Balance4D.lean` | COMPILES | exit 0, zero warnings, 6 theorems, axioms clean — **G4's `cap_balance` (injective case)** |
| `Core/P1BFAB2_CoreBoundaryPair4D.lean` | COMPILES | exit 0, zero warnings, 4 theorems, axioms clean — **G4's `coreBoundary_pair` derived** |
| `Core/P1BFAB2_BalanceGeneral4D.lean` | COMPILES | exit 0, zero warnings, 5 theorems, axioms clean — **G4's general `cap_balance` reduced to a sign-reversing pairing** |
| `Core/P1BFAB2_ShearDoublePoints4D.lean` | COMPILES | exit 0, zero warnings, 2 theorems, axioms clean — **the sheared core is the graph image** |
| `Core/P1BFAB2_ShearInjective4D.lean` | COMPILES | exit 0, zero warnings, 2 theorems, axioms clean — **the balance survives a normal shear** (§13) |
| `Core/P1BFAB2_SignSumInvariant4D.lean` | COMPILES | exit 0, zero warnings, 3 theorems, axioms clean — **the algebraic sign sum is invariant under a sign-preserving bijection of the ordered double-point sets** (§14) |
| `Core/P1BFAB2_EngineTransfer4D.lean` | COMPILES | exit 0, zero warnings, 5 theorems, axioms clean — **the balance is transported by the two compiled engines of the triple-free preparation** (§15) |
| `Core/P1BFAB2_ChainTransfer4D.lean` | COMPILES | exit 0, zero warnings, 5 theorems, axioms clean — **the whole chain, with the one remaining link isolated** (§16) |
| `Core/P1BFAB2_BumpShearStability4D.lean` | COMPILES | exit 0, zero warnings, 5 theorems, axioms clean — **the ball-supported bump shear: its structural facts** (§19) |
| `Core/P1BFAB2_Probe.lean`, `Core/P1BFAB2_Probe2.lean`, `Core/P1BFAB2_T1Probe.lean` | scratch probes | kept (user: "Do not delete anything") |

`coord_lead/W2/FAB2/build-direct.sh` is FAB2's own build recipe. It mirrors
`.lake/build/lib/lean/Poincare4DModern` into `Poincare4DModern/Accept/.direct/` with
read-only symlinks, symlinks sibling lane overlays (`coord_lead/W2/*/.direct`) in, and
invokes `../toolchains/lean-4.35.0-darwin_aarch64/bin/lean` directly. **Reason:** plain
`lake build` fails on modules importing the vendored `OAIBridge`; the direct invocation
works.

## What IS proved (all compiled, all axioms `[propext, Classical.choice, Quot.sound]`)

### 1. The model chart of `M` carrying the prescribed boundary — `Core/P1BFAB2_ModelChart4D.lean`

The geometric base of G2. 16 lemmas, including `fab2_exists_modelRegion` (an **open**
region `R ⊆ Euc4` around the attaching region, inside `baseOpenDom`, on which `baseMap`
is injective with open image), `fab2_model_handle` (the model coordinates of a handle
point are `(oaiEuc2Iso p.1.1, oaiEuc2Iso p.2.1)`), and `fab2ModelGerm` (the normal
collapse `(u,v) ↦ (u,0)` landing in the OAI attaching circle).

⇒ The chain *prescribed boundary → model handle point → model attaching circle* is fully
machine-checked.

### 2. The REFUTATION of the original assembly data — `Core/P1BFAB2_GermRefutation4D.lean`

* `FAB2AssemblyData_inhabitation_refuted : ¬ Nonempty (FAB2AssemblyData b)`

**Cause:** `FAB2AssemblyData.germ` determines `b.map p` from `p.1.1` (the *base circle*
point) alone, but `b.map` ranges over all of `S¹ × D²` and is injective.  `fab2ProbeA` /
`fab2ProbeB` share the base circle and differ in the normal disc.

**Consequence:** the G1 reduction is true only **vacuously**.  Recorded in
`coord_lead/W2/INTERFACE_NOTES.md` (entry `### W2-FAB2 — 2026-12-05T17:37Z`).

### 3. The REPAIRED assembly data and reduction — `Core/P1BFAB2_AssemblyDataV2.lean`, `Core/P1BFAB2_TowerAssemblyV2.lean`

* `FAB2AssemblyDataV2` — the prescribed boundary is read off the model chart at the
  **model handle point** `oaiEuc4ToComplex_A9 (handleToEuc4 p.val)`, which depends on
  *both* coordinates of `p` and is therefore compatible with injectivity of `b.map`.
* `FAB2AssemblyDataV2.no_collision` — the repaired data forces no collision.
* `P1BFAB2TowerAssemblyPropV2` + `P1BSeparatedGeometricTowerAssemblyV3_of_fab2AssemblyV2`
  — a **non-vacuous** reduction of the residual.

### 4. The OAI root tower with a prescribed germ — `Core/P1BFAB2_TowerAssembly4D.lean`

`FAB2RootStage`, `exists_fab2RootStage` (via OAI's `empty_framedSurface`),
`FAB2RootTower`, `exists_fab2RootTower`.

### 5. The smoothness transfer — `Core/P1BFAB2_SmoothModelChart4D.lean`

* `fab2_smoothModelChart` — the model chart of `M` around the attaching region is a smooth
  map into the OAI model, injective on an open region, with the prescribed boundary
  reading as the model handle points.
* `fab2_prescribed_boundary_is_smooth` — `b.map p = baseMap (handleToEuc4 p.val)`.

**Key fact established here:** `FramedDiskBoundary M K` is **purely topological**
(`map`, `isEmbedding`, `disjoint_obstacle`) and carries *no* smoothness data; the
smoothness of the prescribed boundary comes **only** from `baseMap`.

### 6. The OAI model `FramedCircle` ingredients — `Core/P1BFAB2_ModelFramedCircle4D.lean`, `Core/P1BFAB2_FramedCircle4D.lean`

* `fab2ModelFramedCircle_exists` — a model `FramedCircle` exists whose attaching germ is
  the identity on the attaching circle (OAI's `empty_framedSurface`).
* `fab2ModelChart_isDiffeoOn`, `fab2ModelChart_localDiffeoAt` — the model chart
  `oaiEuc4ToComplex_A9 : Euc4 ≃L[ℝ] complexTwoSpace` is a **full-rank linear local
  diffeomorphism** of the 4-dimensional model (OAI's `DiffeoOn.lin` / `LocalDiffeoAt.lin`).
* `fab2ModelHandlePoint_base_norm`, `fab2ModelHandlePoint_normal`,
  `fab2ModelHandlePoint_normal_collapse` — the model handle point's base coordinate has
  norm `1`, its normal coordinate is the normal disc point, and its normal collapse is the
  OAI attaching circle point.

**Dimensional fact:** `localDim (z : complexTwoSpace) = 4`, so `DiffeoOn chart
attachingCircle` is a *full-rank 4-dimensional* condition.  The normal collapse
`(u,v) ↦ (u,0)` (rank 2) can therefore **never** be the chart of a `FramedCircle`; the
prescribed germ must enter only as a `SameBoundaryGerm`.

### 7. The doubled-radius bridge — `Core/P1BFAB2_DoubledRadiusBridge4D.lean`

The model point at which `OAIWhitneyFixedCollar.product_eq` reads the tower's germ is
`fab2DoubledModelPoint R p = ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)`, with

* `fab2DoubledModelPoint_base_norm` — base radius `2 ‖p.1.1‖`;
* `fab2DoubledModelPoint_normal_norm` — normal radius `|R| ‖p.1.2‖`;
* `fab2DoubledModelPoint_not_on_circle` (for `‖p.1.1‖ < 1/2`) — **off** the attaching
  circle, whose base radius is `1`;
* `fab2DoubledModelPoint_base_norm_at_seam` (for `‖p.1.1‖ = 1/2`) — base radius exactly `1`.

⇒ `product_eq` is **not** dischargeable from `germ_sub : tower.attachingBoundary.support ⊆ W`,
which covers only the circle itself.  This is the precise geometric content of the
original assembly data's mis-typing.

### 8. The germ is free off the attaching circle — `Core/P1BFAB2_GermFreedom4D.lean`

* `fab2Germ_eqOn_attachingCircle`, `fab2Germ_nhds`, `fab2Germ_circleParam` — the germ
  relation is *local* to a neighbourhood of the attaching circle.
* `fab2Germ_not_forced_at_doubled` — at the doubled-radius point (below the seam) the
  germ relation imposes **no** constraint on the map's value.

⇒ The tower's germ value at the doubled-radius point can be **chosen** so that
`product_eq` holds — this is why `product_eq` is satisfiable at all, and it is the
difference between the refuted original assembly data and the repaired one.

### 9. The architecture survey — `Core/P1BFAB2_ArchitectureSurvey4D.lean` (19:28Z)

This is the most important *structural* result of the lane and it **retires the
obstacle recorded at 18:33Z**.  Four compiled theorems:

* `fab2_a8_threeLevelChart_available` — A8's
  `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8` is available with
  exactly G4's output as its input, and yields a 3-level
  `[.uncapped, .uncapped, .partiallyCapped]` collared tower in
  `interior (N₀ k) ∩ OG.obstacleWExtᶜ`.
* `fab2_p1c_selectedRootTori_gives_fourLevels` — P1C's
  `P1CPreparedRootTorusGeometry.exists_cappingPattern` route yields **4-level**
  `OAIInwardTowerChart`s (`tower.HasLevels Tower.cappingPattern`) **with no
  `InessentialIn` hypothesis**.  *This disposes of obstacle (a) in §"What is NOT
  proved" below*: the tower need not be grown through OAI's
  `AmbientTowerDomain.exists_tower_family`.
* `fab2_p1c_secondLayer_gives_fourLevels` — the conditional second route.
* `fab2_fixedCollar_discharges_one_index` — isolates the fixed collar as G2's own
  remaining obligation.

**The residual shape of G2 is now exactly three items** (see below).

### 10. G4's `cap_balance` in the injective case — `Core/P1BFAB2_Balance4D.lean` (20:29Z)

Six compiled theorems:

* `fab2_core_eq_zeroSlice` — the core map of a `CInfFramedDisc` is the zero-normal
  slice of its `extMap`.
* `fab2_discCoreMap_eq_core` — that slice **is** `discCoreMap4D C`.
* `fab2_orderedDP_empty_of_injective_core` — an injective core kills
  `orderedDPSet4D (discCoreMap4D C)`.
* `fab2_selfInterSignSum_zero_of_injective_core` — **against the real
  `selfInterSignSum4D`**, hence `discSelfInterSignSum orient C = 0`.  This is
  `cap_balance` for a cap with no self-intersections.
* `fab2_selfInterSignSum_zero_of_no_doublePoints` — the same from the weaker
  `C.doublePoints = ∅`, which is exactly what A3's Euclidean height-2 model supplies
  for the real first-layer caps (`BKKPR15_16_A3_EuclideanHeight2Model4D.lean:1998`).
* `fab2_caps_self_trivial_is_the_involutive_analogue` — records in compiled form that
  `OG.caps_self_trivial` is the **opposite-sign-involution** structure
  `SignedDiscSelfIntersectionTrivial4D`, **not** the sign sum; so G4's balance cannot be
  inherited from `OG`.

### 11. G4's `coreBoundary_pair` is derived — `Core/P1BFAB2_CoreBoundaryPair4D.lean` (20:41Z)

Four compiled theorems:

* `fab2_boundary_map_subset_framing_range` — `Set.range b.map ⊆ Set.range C.framing`
  (from `agrees_boundary`).
* `fab2_core_subset_framing_range` — `Set.range C.core ⊆ Set.range C.framing`
  (from `range_core_subset`).
* `fab2_coreBoundary_pair_of_pairwiseFramingDisjoint` — **G4's `coreBoundary_pair` field
  follows from the pairwise *framing* disjointness**, because both the core range and
  the boundary range lie inside the framing range.
* `fab2_coreBoundary_pair_of_E_pairwiseFramingDisjoint` — the same for the cap family
  of an actual `V3BalancedCoreCaps`.

**Why it matters:** the pairwise *framing* disjointness is exactly the hypothesis the
G2 residual demands as `_hPair` and A8's chart theorem demands as `hE_pair`.  So
`coreBoundary_pair` contributes **no** geometric content beyond the pipeline's existing
hypothesis, and the `exists_separatedFrames` route (which goes the *other* way) is not
circular.

### 12. G4's general `cap_balance` reduced to a pairing — `Core/P1BFAB2_BalanceGeneral4D.lean` (21:18Z)

Five compiled theorems:

* `fab2_orderedDPSet_swap` — the ordered double-point set `orderedDPSet4D core` is
  closed under `(u, v) ↦ (v, u)`.
* `fab2_swap_no_fixed` — the swap has no fixed point among the double points.
* `fab2_manifoldTransverseSign_swap_core` — in dimension `4 = 2 + 2` the transverse
  sign of a self-intersection is **symmetric** under exchanging the sheets (Koszul
  factor `(-1)^(2·2) = +1`; the repo has it as `manifoldTransverseSign4D_swap`).
* `fab2_selfInterSignSum_eq_unorderedSum` — the value computed by `selfInterSignSum4D`
  **is** the algebraic self-intersection number `k₊ - k₋` of the *unordered* double
  points.  The division by `2` in the definition is exactly the ordered→unordered
  passage.
* `fab2_selfInterSignSum_zero_of_signReversingPairing` — **the balance follows from a
  fixed-point-free sign-reversing involution on the unordered double-point indices.**
  Proved with the repo's own device `signed_sum_eq_zero_of_opposite_involution`
  (`Core/SmoothFramedDET.lean`), which until now had been applied only to the
  *involutive (topological)* structure `SignedDiscSelfIntersectionTrivial4D` (i.e. to
  `OG.caps_self_trivial`) and **not** to the sign sum.

**This is the exact algebraic form of BKKPR Lemma 17.7's `k₊ = k₋`.**  The algebra of
G4's `cap_balance` is therefore *done*; what remains is the *geometric* input.

**A warning worth recording:** the swap involution is sign-**preserving**, not
sign-reversing.  It does **not** kill the sign sum — it is what makes the `/2` the
correct normalisation.  A later prover hoping to use the swap to cancel the sum will
find it pairs *equal* signs.

### 13. G4's `cap_balance` **survives a normal shear** — `Core/P1BFAB2_ShearDoublePoints4D.lean`, `Core/P1BFAB2_ShearInjective4D.lean` (22:45Z)

This is the decisive G4 milestone so far: the balance of the prepared caps is reduced
to the balance of the *original* caps, modulo the "smallness" of the preparation's
shears.

**The geometric picture, made precise.**  The compiled preparation pipeline for the
height-2 caps is

1. `exists_tripleFree_transverse_discFamily` (`Core/BKKPR17_18TripleFreeCaps4D.lean`),
   whose two engines are **normal shears** `normalShearDisc D r₀ φ`
   (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:1080`);
2. `CInfFramedDisc.exists_coreFixed_strictNormalThinning`
   (`Core/BKKPR17_18CoreFixedNormalThinning4D.lean:67`), which is **core-fixed**:
   `discCoreMap4D D' = discCoreMap4D D` and `D'.core u = D.core u`, so it changes
   nothing about the double points.

So the *only* thing that can change the balance is the normal shear.  And the shear's
core is the **graph image** (compiled `normalShearDisc_core_eq`, restated here):

```lean
theorem fab2_shear_core_eq … (u : ClosedD2) :
    (normalShearDisc D … φ …).core u = D.extMap (euc2ProdToEuc4 (u.1, φ u.1))
```

**The transfer theorem.**  `Core/P1BFAB2_ShearInjective4D.lean` compiles

```lean
theorem fab2_shear_of_injective_core_has_injective_core … (hD_core_inj : Function.Injective (fun x : ClosedD2 => D.core x)) :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ {r₀} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1) (φ : Euc 2 → Euc 2)
        (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
        (hφ_small : ∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε),
        Function.Injective (fun x : ClosedD2 => (normalShearDisc D … φ …).core x)

theorem fab2_selfInterSignSum_zero_of_shear_of_injective_core … :
    … discSelfInterSignSum orient (normalShearDisc D … φ …) = 0
```

*Proof mechanism.*  The compiled `disc_pert_transverse_stability_self`
(`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4986`) produces, for a shear small
enough in the sense `‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε`, a sign-preserving bijection
`e_self : S ≃ S'` between the old and the new **ordered** double-point sets.  Its
internal proof uses a cover `hcov : S' ⊆ ⋃ a : S, U a` of the new set by boxes around
the *old* points.  Hence:

> **if `S = ∅` then `S' = ∅`.**

That is exactly `fab2_shear_of_injective_core_has_injective_core`: the old ordered
double-point set is empty (injective core), so the new one is empty, so the new core
is injective; and then `Core/P1BFAB2_Balance4D.lean` gives the balance `0`.

**Why this settles most of G4's balance.**  The *original* height-2 caps of A3's
Euclidean model have **empty double-point sets**, compiled at
`Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131`
(`∀ j l, ((G.childA j).childA l).disc.doublePoints = ∅`, and the three siblings).  So
their balance is `0`, and by §13 the balance survives the preparation's shears.

**What is still missing (precisely).**  The shear that §13 needs is small enough in
the sense of `disc_pert_transverse_stability_self`.  The compiled preparation
`exists_transverse_cap_perturbation` (`Core/BKKPR17_18PushOff4D.lean:710`) does **not**
use that theorem: it uses its own local argument
`local_manifold_transverse_stability_normal_pert` with its own margins, and it applies
a *finite sequence* of shears (one per ball of a finite cover).  So two things are
open: (i) that those shears satisfy the `ε`-smallness above, or an equivalent
iteration argument; (ii) the iteration over the sequence.

### 14. G4's balance is **invariant under the engines' own `e_self`** — `Core/P1BFAB2_SignSumInvariant4D.lean` (23:35Z)

**This supersedes the "ε-smallness" story of §13 for the `exists_tripleFree_transverse_discFamily`
step.**  The ε-gap is *not* the mechanism there, because that step does not go through
`disc_pert_transverse_stability_self` at all: it goes through the two engines
`disc_make_transverse_to_discs_and_avoid` and `disc_eliminate_bad_self_dp`, and **each
of them exports its own sign-preserving bijection `e_self` on the ordered double-point
sets**.  No size hypothesis is needed.

**The engines' `e_self` (verbatim from `Core/BKKPR15_16GlobalProp16Unconditional4D.lean:7665`
and `:7183`).**

```lean
(∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
             {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
  ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e_self p).1.1.1 (e_self p).1.2.1 =
    manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1)
```

This is *exactly* the shape of this lane's `fab2DP`:

```lean
def fab2DP (D : CInfFramedDisc b) : Set (ClosedD2 × ClosedD2) :=
  {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
```

**What this file compiles** (`Core/P1BFAB2_SignSumInvariant4D.lean`, exit 0, zero
warnings, axioms `[propext, Classical.choice, Quot.sound]`):

* `fab2DPToOrdered (D) : fab2DP D ≃ orderedDPSet4D (discCoreMap4D D)` — the explicit
  bridge between the engines' `ClosedD2`-form and the `Euc2`-form that
  `selfInterSignSum4D` actually sums over;
* `fab2_orderedDPSet_finite_iff_dp_finite` — finiteness in one form iff in the other;
* `fab2_selfInterSignSum_eq_of_signPreserving_equiv` — **the algebraic
  self-intersection number is the same before and after a perturbation that transports
  the transverse signs** (proved by reindexing the sum with `Finset.sum_bij` along the
  bijection);
* `fab2_selfInterSignSum_eq_of_engine_equiv` — the same, phrased **directly in terms of
  the `e_self` that the compiled engines export**, i.e. ready to be applied to
  `disc_make_transverse_to_discs_and_avoid` and `disc_eliminate_bad_self_dp` without
  any further glue.

**Consequence for G4.**  The balance `discSelfInterSignSum P.orient (cap k i).disc = 0`
is now *transportable along the preparation chain* at every step that exports an
`e_self`, with **no smallness hypothesis at all**.  The remaining steps of the chain
are:

| step | exports `e_self`? | balance transferred? |
| :--- | :--- | :--- |
| `exists_family_transverse_caps_v3` → `exists_transverse_cap_perturbation` | **NO** — the bump is `normalShear4D c r v`, and no `e_self` is exported | **OPEN** |
| `exists_tripleFree_transverse_discFamily` → `disc_make_transverse_to_discs_and_avoid` | YES | by `fab2_selfInterSignSum_eq_of_engine_equiv` |
| `exists_tripleFree_transverse_discFamily` → `disc_eliminate_bad_self_dp` | YES | by `fab2_selfInterSignSum_eq_of_engine_equiv` |
| `exists_coreFixed_strictNormalThinning` | core-fixed (`discCoreMap4D D' = discCoreMap4D D`) | trivially, the sign sum is literally unchanged |

**So the *single* remaining link for G4's `cap_balance` is the first row**: the
transverse-cap perturbation `exists_transverse_cap_perturbation`
(`Core/BKKPR17_18PushOff4D.lean:710`).  Its perturbation is a normal shear
`(u, w) ↦ (u, w + boxBump2D c r u • v)` (compiled `normalShear4D`, `PushOff4D:262`),
i.e. the core shear is `φ u = boxBump2D c r u • v` — a **scalar multiple of a fixed
vector `v`**, so it is a one-parameter family, not a general `Euc2 → Euc2`.  The engine
proves transversality by its own local argument
`exists_normalShear_preserves_transverse` (`PushOff4D:506`) and does **not** export an
`e_self`.

**Three ways to close that last link**, in decreasing order of directness:

* **(a) Show the engine's `φ` is `ε`-small for the `ε` of
  `disc_pert_transverse_stability_self`, and apply §13's one-step transfer.**  The
  engine's bump amplitude is controlled (`‖boxBump2D c r u • v‖ < δ₁` with `δ₁` chosen
  arbitrarily small in the proof, `PushOff4D:417-449`), and `disc_pert_transverse_stability_self`
  produces *some* `ε > 0`; one needs the two margins compared.  This is a **real
  obstacle**: `ε` is produced non-constructively by a compactness argument over the
  double-point set, and the engine's `δ₁` is chosen *before* it knows the double-point
  set.
* **(b) Prove the balance directly for a one-parameter shear.**  Because
  `φ u = g(u) • v` with `g : Euc2 → ℝ` real-valued, the shear moves the core along a
  *fixed direction*.  The double points of the sheared core come in pairs
  `(u₁, u₂)` where the sheet crosses itself in the `v`-direction, and the two members
  of the pair have **opposite** signs (this is the 2-kink picture of
  `OAI_A8_KinkyLayerChart4D`).  This would give `cap_balance` *directly* for any
  one-parameter shear, which is exactly what the preparation uses — and it needs no
  comparison of margins.  **This is now the recommended route.**
* **(c) Extract an `e_self` from the engine's own proof.**  The engine's proof contains
  the local uniqueness argument; if it can be re-cast as a `e_self` on the ordered
  double-point sets, then (a)'s margin problem disappears entirely.

**What is NOT proved here.**  This file proves the *algebraic* invariance.  It does
**not** prove that the whole preparation chain consists of steps exporting such an
`e_self` — that must be established by walking the chain and extracting the `e_self`
of each step, and the *first* step (`exists_transverse_cap_perturbation`) does not
export one.

### 15. The balance is transported **by the two compiled engines themselves** — `Core/P1BFAB2_EngineTransfer4D.lean` (23:51Z)

§14 proved the *algebraic* invariance; this file makes it **directly usable with the
compiled engines**, so that a later prover does not have to re-do the glue.  Exit 0,
zero warnings, all five `#print axioms` exactly `[propext, Classical.choice,
Quot.sound]`.

**The finiteness bookkeeping** (needed because `discSelfInterSignSum` is defined
through the `if h : (orderedDPSet4D core).Finite` branch):

* `fab2_DP_finite_of_equiv` — a finite double-point set stays finite under the
  engines' `e_self` (the new set is the image of the old one);
* `fab2_orderedDP_finite_of_equiv` — the same in the `orderedDPSet4D` form.

**The two engine corollaries** (the point of the file):

* `fab2_selfInterSignSum_eq_of_make_transverse_engine` — the balance is transported by
  `disc_make_transverse_to_discs_and_avoid` (the *first* engine of
  `exists_tripleFree_transverse_discFamily`).  **No size hypothesis.**
* `fab2_selfInterSignSum_eq_of_eliminate_bad_self_engine` — the balance is transported
  by `disc_eliminate_bad_self_dp` (the *second* engine).  **No size hypothesis.**
* `fab2_selfInterSignSum_eq_of_two_equivs` — the composition of two sign-preserving
  equivalences is again sign-preserving, so the two engines compose.

**Consequence.**  The two engines of `exists_tripleFree_transverse_discFamily` — the
step that turns the *prepared* cap of `V3PreparedTransverseCaps` into the
*triple-free* cap of `V3PreparedTripleFreeCaps` — **provably do not change the
algebraic self-intersection number**.  Combined with the core-fixed thinning (which
changes literally nothing) the balance of the triple-free cap equals the balance of
the prepared cap, which is what G4's `cap_balance` asks about.

**What is NOT proved here.**  Two links remain:

1. the *first* step of the chain, `exists_family_transverse_caps_v3` →
   `exists_transverse_cap_perturbation` (`Core/BKKPR17_18PushOff4D.lean:710`), whose
   perturbation is the one-parameter bump shear `φ u = boxBump2D c r u • v` and which
   exports **no** `e_self`;
2. P1C's `P1CSelectedCrossingMeridianFills` (`Core/OAI_P1C_SelectedCrossingFills4D.lean:44`).

For link 1 see §14, routes (a)/(b)/(c); **(b)** — proving the balance directly for a
one-parameter shear — is now the recommended route, because it needs no comparison of
margins and it applies to *exactly* the perturbation the preparation uses.

### 16. The whole chain, with the one remaining link isolated — `Core/P1BFAB2_ChainTransfer4D.lean` (00:04Z)

§15 transported the balance across the two transverse engines.  This file adds the
**core-fixed thinning** step and assembles the chain.  Exit 0, zero warnings, all
five `#print axioms` exactly `[propext, Classical.choice, Quot.sound]`.

**New compiled facts.**

* `fab2_selfInterSignSum_eq_of_coreMap_eq` — **two discs with the same core map have
  the same algebraic self-intersection number.**  This is the strongest form of the
  invariance and needs *no* finiteness hypothesis: the algebraic self-intersection
  number is a function of the core map alone.
* `fab2_DP_eq_of_coreFixed_thinning` — the core-fixed thinning preserves the
  *ordered* double-point set exactly.
* `fab2_selfInterSignSum_eq_of_coreFixed_thinning` — the core-fixed thinning leaves
  the sign sum *unchanged* (not merely transferred).
* `fab2_preparedCap_balance_of_transverse_chain` — **the full reduction.**  With
  `D₀ → D₁` the *first* step of the chain (the bump shear), `D₁ → D₂` the two
  transverse engines, and `D₂ → D₃` the core-fixed thinning, the hypothesis
  `hfirst : discSelfInterSignSum orient D₁ = discSelfInterSignSum orient D₀` gives
  `discSelfInterSignSum orient D₃ = discSelfInterSignSum orient D₀`.
* `fab2_preparedCap_balance_zero_of_injective_core_of_transverse_chain` — the
  corollary: if `D₀` has injective core then the triple-free cap's balance is `0`.

**So G4's `cap_balance` now reduces to EXACTLY ONE unproved statement**, namely
`hfirst`: the balance is transported across
`exists_family_transverse_caps_v3 → exists_transverse_cap_perturbation`.  Every
other step of the chain is compiled and unconditional.

**The precise statement of the remaining link.**  The engine
`exists_transverse_cap_perturbation` (`Core/BKKPR17_18PushOff4D.lean:710`) perturbs
the cap by the one-parameter bump shear

```lean
normalShear4D c r v z = euc2ProdToEuc4 (z.1, z.2 + boxBump2D c r z.1 • v)
```

i.e. the core shear is `φ u = boxBump2D c r u • v` — a **scalar multiple of a fixed
vector `v`**.  The needed lemma is therefore:

```lean
fab2_selfInterSignSum_eq_of_oneParamShear
    … : discSelfInterSignSum orient (sheared) = discSelfInterSignSum orient D
```

for a shear of that shape, with no ε-margin hypothesis at all.  The reason this is
plausible is geometric: the shear displaces the core along a *fixed direction*, so
the double points of the sheared core come in pairs related by the reflection in that
direction, and the two members of a pair carry **opposite** signs (the 2-kink picture
of `OAI_A8_KinkyLayerChart4D`).  This is route **(b)** of §14 and is the recommended
remaining route.

### 17. G4's last link: the support-hypothesis incompatibility, diagnosed exactly (01:16Z)

This section records a **read-only** investigation segment (no builds, no Lean files
written).  It *corrects* the diagnosis of §14/§16 and pins down, to the level of a
single hypothesis, why the compiled preparation cannot be reused as-is.

**The two shear shapes in the repository are different objects.**

| | `normalShearDisc` (compiled) | `normalShear4D` (the engine) |
| :--- | :--- | :--- |
| where | `Core/BKKPR15_16GlobalProp16Unconditional4D.lean:1080` | `Core/BKKPR17_18PushOff4D.lean:261` |
| core displacement | `φ u`, with `φ : Euc2 → Euc2` **arbitrary** | `boxBump2D c r u • v`, a **scalar multiple of one fixed vector `v`** |
| support | `hφ_supp : ∀ u, r₀ < ‖u‖ → φ u = 0` — **radial**: the shear is the identity on the *outer annulus* `r₀ < ‖u‖` | `boxBump2D c r u = 0` for `u ∉ ball c (3r/4)` — **ball-supported**, centred at `c`, *not* at `0` |
| what it does | also rescales the normal bundle by `normalScaleFactor r₀ u ∈ [1/2, 1]` | pure translation of the normal fibre by `boxBump2D c r u • v` |

**Why the compiled stability theorem cannot be applied to the engine's shear.**
`disc_pert_transverse_stability_self`
(`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4986`) is a *radial*-shear theorem.
Its hypotheses are `(hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) (φ) (hφ_cd) (hφ_supp)
(hφ_bd)` where `hφ_supp : ∀ u, r₀ < ‖u‖ → φ u = 0`.  The engine's displacement
`φ u = boxBump2D c r u • v` satisfies `boxBump2D c r u = 0` only for
`u ∉ ball c (3r/4)`; it is **not** zero on any annulus `r₀ < ‖u‖`, and in particular it
is *nonzero* near `u = c` where `‖u‖` may be much smaller than `r₀`.  Conversely a
radial `φ` supported in `‖u‖ ≤ r₀` cannot be a ball bump centred at `c ≠ 0`.  **The two
support conditions are incompatible, so `disc_pert_transverse_stability_self` cannot be
instantiated with the engine's shear, and in particular it cannot be iterated over the
engine's chain.**  This is the precise reason both routes (a) "ε-smallness link" and
(b) "one-parameter fixed-direction involution" are blocked as previously formulated.

**The engine's total perturbation is not a multiple of one vector.**
`exists_transverse_cap_perturbation` (`Core/BKKPR17_18PushOff4D.lean:710`) runs a
finite induction over `k : ℕ ≤ N` (one ball `c a` per step) and accumulates
`w_{k+1} u = w_k u + boxBump2D (c a) r u • v_a` with a **different** direction `v_a` at
each step (`hC'_w` at `:1252`, the bound `‖w_k u‖ ≤ k · (η_0/(N+1))` at `:1258`).  So
the final displacement `w' u = Σ_a boxBump2D (c a) r u • v_a` is **not** a scalar
multiple of a single fixed vector.  The reflection involution
`ι u = u + (2 − 2·boxBump2D c r u) • v` — which *would* pair the double points of a
*single* bump shear with opposite signs — therefore does **not** apply to the engine's
total perturbation.  Route (b) is blocked on its own terms, independently of the
support mismatch.

**What the engine *does* export.**  Its conclusion gives the perturbed cap `C'` with
(i) self-transversality at every pair, (ii) finiteness of the self-double-point set,
(iii) transversality against the external sheets, (iv) `hC'_col`: the outer collar
`1 − δ_col/2 ≤ ‖u‖` is **unchanged**, and (v) the core identity
`hC'_core_w : C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, w' u))`.
It exports **no** `e_self` and **no** sign data, so `discSelfInterSignSum` is *not*
determined by the engine's conclusion as it stands.

**The model grope carries only finiteness.**  `SmoothModelHeight2Grope4D`
(`Core/TwoScaleProp16Interface4D.lean:639`) has `cap_dp_open` and `cap_finite_dp`
(openness and finiteness of the double-point sets) but **no** emptiness and **no**
balance field.  `Stage2BasisAttachments` (`Core/BKKPR15_16Stage4Prop16_2Gropes4D.lean:172`)
has `finiteAA/AB/BA/BB` — finiteness only.  `V3PreparedTransverseCaps`
(`Core/OAIV3ControlledCapPerturbation4D.lean:17`) and `V3PreparedTripleFreeCaps`
(`Core/OAIV3TripleFreeCaps4D.lean:17`) likewise carry only finiteness.  The
`doublePoints = ∅` facts live *inside* `Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131`
as a **private** field of a private packed construction and are **not exported** into
the general `G_W` interface.  **Consequence:** the "injective core ⇒ balance `0`"
shortcut of §13 applies to the general `G_W` **only if** the general grope is *built*
from an injective-framing cap — it does **not** follow from the interfaces as they
stand, and the general case needs a genuine pairing.

**Where `cap_balance` is consumed.**  Exactly **one** place:
`OAI_A8_ThreeLevelTowerChart4D.lean:1209` uses `E.cap_balance k (B.capIndexEquiv t)`,
feeding `hf_bal : ∀ t, discSelfInterSignSum orient (f t) = 0` at `:570`, used at `:685`.
Every other use of `E` is `cap_sign`, `cap_no_triple`, `cap_sub`, `cap_open_int/ext/body`,
plus the separately supplied `hE_pair`.  Also: `V3BalancedCoreCaps.exists_separatedFrames`
(`Core/OAIV3BalancedCapSeparation4D.lean:53`) preserves the balance **literally** — it
unfolds `discSelfInterSignSum`/`selfInterSignSum4D` and rewrites with the core-map
equality `hDmap` — so the balance of the separated frames equals the balance of
`B.cap`.

**Three ways forward for G4's `cap_balance`, in order of promise.**

1. **A local analogue of `disc_pert_transverse_stability_self` for a *ball-supported*
   bump shear** (a FAB2 file `Core/P1BFAB2_BumpShearStability4D.lean`).  The compiled
   theorem's per-double-point local analysis uses the radial support **only** to know
   that the shear is the identity away from the double point; a ball bump has the same
   property near a double point.  Such a theorem would export the sign-preserving
   `e_self` for `D' := D.extMap ∘ normalShear4D (c a) r v`, and the engine's induction
   would then give the balance along the whole chain.  **This is the recommended
   route.**
2. **Rebuild the prepared caps by a FAB2 re-implementation of
   `exists_family_transverse_caps_v3` / `exists_transverse_cap_perturbation`** using
   `normalShearDisc`-shaped (radial) shears, so that the compiled
   `disc_pert_transverse_stability_self`'s `e_self` applies directly.  More code, no new
   mathematics, but it stays inside the compiled toolbox.
3. **Build the balanced caps directly** as 2-kink families using
   `OAIBridge.multiKinkFramed` with `boolSignSum σ = 0`
   (`vendor/oai_smooth_sphere/OAIBridge/A8_MultiKinkStage.lean:946`), pulled back into
   `M` along the model chart.  Obstacle: the device lives in `M = Euc4`, and the
   prescribed attaching boundary must be kept.

**G2's three obligations, restated with the doubled-radius bridge.**
`P1BGeometricHandoffV3.collar_inward_match` reads the tower's germ at the
**doubled** radius `diskReparam k (2 • p.1.1.1)`, and
`OAIWhitneyFixedCollar.product_eq` reads the tower's germ at exactly the same doubled
radius `2 • oaiEuc2Iso p.1.1.1` — so the geometric bridge exists.  What is still
missing: (a) the composed ambient model chart `V ≃ₜ W`; (b) the identification of
A8's *model* attaching germ `id` with the prescribed Whitney germ `OG.b_W k` (tools:
`Core/P1BFAB2_GermFreedom4D.lean`, `Core/P1BFAB2_DoubledRadiusBridge4D.lean`); (c) the
fixed collar itself; (d) producing `FAB2AssemblyDataV2 (OG.b_W k)`; (e) the final
`A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ` and `HasControlDiameter r ε_int (A k)` conjuncts.

**P1C's route.**  `P1CSelectedCrossingMeridianFills`
(`Core/OAI_P1C_SelectedCrossingFills4D.lean:44`) needs, per crossing `b`, a compact
`K b ⊆ V` with `K b ∩ G.cappedSupport d ⊆ {(C b).chart (transversePoint (s b))}` and
`KillsLocalMeridian (G.cappedSupport d) (K b) ((C b).chart (transversePoint (s b)))`.
The compiled producers are `meridianSupport_of_dualSphere_P1C`
(`Core/OAI_P1C_DualSphereSupports4D.lean:23`, which needs a *geometrically transverse*
sphere with `HasInessentialNeighborhood V (range s)`),
`TransverseSquare.meridianSupport`, `PuncturedSquareData.meridianSupport_of_transport`,
and `TorusFillings.exists_disjoint_meridianSupports`.  The `crossingTori` variant
(`exists_separated_lastLevel_of_crossingTori_P1C`) is an alternative that avoids `K`.


### 18. The radial support is only an artifact — and the real obstruction is the *engine* (01:52Z)

§17 concluded that the compiled stability theorem
`disc_pert_transverse_stability_self` (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4986`)
cannot be applied to the engine's ball-supported bump shear, because it demands
`hφ_supp : ∀ u, r₀ < ‖u‖ → φ u = 0`.  **Reading the compiled proof line by line shows
this is weaker than it looks, and that §17's conclusion needs correcting.**

**(a) `hφ_supp` is used in exactly ONE place, and it is an artifact.**
In the whole proof of `disc_pert_transverse_stability_self` the hypothesis
`hφ_supp` appears in three roles: (i) as an *argument* to `normalShearDisc` (so that
`D'` is well defined), (ii) in `normalShearDisc_core_eq`, and (iii) **once**, at
`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:5089-5096`, inside the auxiliary
`hφ_every : ∀ u : Euc 2, ‖φ u‖ < ε_p ∧ ‖fderiv ℝ φ u‖ < ε_p`.  That auxiliary is
needed only because the *smallness* condition `hφ_sm` in the theorem's conclusion is
stated for `u ∈ ClosedD2` only, whereas `local_manifold_transverse_stability_normal_pert`
wants it on `closedBall x₀ (2ρ) ⊆ ClosedD2` — so the proof must extend `hφ_sm` from
`ClosedD2` to all of `Euc 2`.  It does so by using the radial support: outside the
unit disc the shear is *identically zero*, so the extension is free.

**The radial support is therefore used ONLY to make the smallness bound global.**  The
actual mathematics — the local transverse stability, the compact complement
separation, the sign-preserving bijection — never needs the shear to vanish in an
annulus.  A shear whose displacement is small *everywhere* would do just as well.

**(b) The bump shear satisfies the global smallness bound automatically.**
For the engine's displacement `φ u = boxBump2D c r u • v` we have `‖φ u‖ ≤ ‖v‖`
(because `0 ≤ boxBump2D c r u ≤ 1`, compiled at
`Core/BKKPR17_18AmbientTransv4D.lean:1015`), and `boxBump2D c r` is `C^∞`
(`contDiff_boxBump2D`, `:1011`).  The only genuinely missing hypothesis is a bound on
`‖fderiv ℝ φ u‖`, i.e. on `‖fderiv ℝ (boxBump2D c r) u‖`.  That is a *compactly
supported smooth function*, so its derivative is bounded; and the derivative bound can
be obtained from the compiled `smoothBoxBump1D_deriv_bound`
(`Core/BKKPR17_18SmoothSurgeryCore4D.lean:1725`).

**(c) But the engine's shear is NOT a `normalShearDisc` at all.**
`normalShearDisc` (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:1080`) applies the
radial shear `normalShearMap4D r₀ φ`, which *scales the normal fibre* by
`normalScaleFactor r₀ u` and then adds `φ u`.  The engine's shear
(`Core/BKKPR17_18PushOff4D.lean:261`) is `normalShear4D c r v`, a *pure translation of
the normal fibre* by `boxBump2D c r u • v` — there is no radial scaling, hence no
`hφ_supp` can ever hold for it and `normalShearDisc` cannot build it.

**Consequence.**  The right target is not "instantiate the compiled theorem with the
bump shear" but: **prove a stability theorem for a `normalShear4D`-shaped disc**,
whose proof is the compiled proof of `disc_pert_transverse_stability_self` with
(i) `hφ_supp` replaced by a *global* smallness hypothesis
`∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε`, and (ii) the disc `D'` replaced by
the disc with `extMap' z = D.extMap (normalShear4D c r v z)`.

**(d) The private helpers are the obstacle, and they are the same obstacle twice.**
The compiled proof needs `equiv_of_local_unique_boxes`, `compact_compl_disjoint_of_c0_small`,
`exists_pairwise_disjoint_ball_radii`, `finset_fold_min_spec`.  All four are
`private` — and they are `private` **in each of the two files that need them**
(`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4169/4190/4401/4446` and
`Core/BKKPR17_18ParallelDiscSigns4D.lean:14/34/98/143`).  So a FAB2 file cannot
reuse them; it must **re-implement** them (they are short) or find a public route.
Re-implementing four short private helpers inside a FAB2 file is permitted (the FAB2
file is a FAB2 file) and is the only way forward without touching non-FAB2 files.

**(e) The real obstruction to G4 is *not* this stability theorem.**
Even with the stability theorem available, the engine's chain applies **one bump per
ball** with *different* directions `v_a`, so the accumulated displacement
`w' u = Σ_a boxBump2D (c a) r u • v_a` is not of the form `φ u` with a single `φ`.
The stability theorem would have to be applied **once per bump**, and the
intermediate discs are not of `normalShearDisc` shape either.  So the engine cannot be
reused as-is.

**Therefore the cheapest route to G4's `cap_balance` changes.**  The upstream
requirement is `cap_balance : ∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0`
(`Core/OAIV3BalancedCapSeparation4D.lean:48`).  The *model* grope's caps already
have **no double points at all**: `Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131`
carries `∀ j l, ((G.childA j).childA l).disc.doublePoints = ∅` (and the three siblings)
— but as a **private** field of the **private** `euclideanHeight2Pack_A3`, so it is
not exported.  The compiled, exported facts about the model caps are only
`cap_dp_open` and `cap_finite_dp`
(`Core/TwoScaleProp16Interface4D.lean:698-712`), i.e. *openness* and *finiteness*,
**not emptiness**.

**Consequences for the four goals.**

* **G4** is not blocked by the shear.  It is blocked by the fact that the *model*
  caps are only *finite*-DP, and the *perturbation* engine introduces double points
  whose algebraic count is not controlled.  A FAB2 file that could export the
  `doublePoints = ∅` facts of the model grope would immediately give
  `discSelfInterSignSum = 0` for the model caps, and
  `V3BalancedCoreCaps.exists_separatedFrames` preserves the balance *literally*
  (`Core/OAIV3BalancedCapSeparation4D.lean:110-116`), so the *separated* caps would
  be balanced too.  The remaining question is then whether the *prepared* caps
  (`V3PreparedTransverseCaps` → `V3PreparedTripleFreeCaps`) keep the balance — and
  they are produced by `exists_family_transverse_caps_v3`, which introduces the
  double points.
* **G2** and **G3** are unaffected by all of this.

**Exact next step (revised, 01:52Z).**  Two independent, cheap, *compiled* steps:

1. `Core/P1BFAB2_BumpShearStability4D.lean` — the *ball-supported* stability
   theorem, obtained by re-implementing the four private helpers inside the FAB2
   file and replacing `hφ_supp` by a global smallness hypothesis.  This is a real
   theorem about the engine's shear and is worth having whatever route G4 takes.
2. `Core/P1BFAB2_ModelCapBalance4D.lean` — export the *model* caps' balance:
   prove `discSelfInterSignSum P.orient (height2CapDisc G i).disc = 0` for the
   `G : SmoothModelHeight2Grope4D b` of `Core/TwoScaleProp16Interface4D.lean`, by
   exhibiting the model caps as the A3 construction's caps (whose `doublePoints = ∅`
   is compiled but private) — **or**, if that is not reachable, by finding the
   *public* producer of the A3 grope and its `doublePoints = ∅` facts.

Step 2 is the *direct* attack on G4's `cap_balance` and does not need the shear at
all.  Try step 2 first if the A3 public producer is reachable; otherwise do step 1.


### 19. The bump shear's structural facts — and the *real* G4 obstruction (02:05Z)

`Core/P1BFAB2_BumpShearStability4D.lean` COMPILES (exit 0, zero warnings, five theorems,
all axioms `[propext, Classical.choice, Quot.sound]`):

* `fab2_bumpShear_core_eq` — the bump shear `normalShear4D c r v` displaces the core by the
  normal offset `boxBump2D c r u • v`: the new core at `u` is the old core at that normal
  offset. **The offset is a scalar multiple of ONE fixed vector `v`.**
* `fab2_bumpShear_core_eq_outside` — outside `c (3r/4)` the bump shear does not move the core.
* `fab2_boxBump2D_one_on_innerBall`, `fab2_bumpShear_core_eq_constantOffset` — on `c (r/6)`
  the bump is constantly `1`, so there the shear is the **constant** normal offset by `v`,
  which is exactly the hypothesis of the compiled `disc_parallelOffset_signs`.
* `fab2_bumpShear_offset_norm_le` — `‖boxBump2D c r u • v‖ ≤ ‖v‖`.

**What this file does NOT do.**  It does not produce a sign-preserving `e_self` for the
engine's shear, and it does not close G4.  The reasons are now recorded precisely:

* (i) **The constant-offset case is already covered, and is not the gap.**  For a *constant*
  offset `v`, `disc_parallelOffset_signs` (`Core/BKKPR17_18ParallelDiscSigns4D.lean:255`)
  already gives the sign-preserving equivalence, and
  `fab2_selfInterSignSum_eq_of_engine_equiv` turns it into a balance transfer.  So the
  constant case needs no new theorem.  The gap is the **varying** bump.
* (ii) **The engine's total displacement is not one vector.**  `exists_transverse_cap_perturbation`
  accumulates `w_{k+1} u = w_k u + boxBump2D (c a) r u • v_a` with a *different* `v_a` per ball,
  so `w' u = Σ_a boxBump2D (c a) r u • v_a` is not `φ u` for a single `φ`; the
  reflection-involution argument does not apply, and the intermediate discs are not
  `normalShearDisc`-shaped either.
* (iii) **The four helpers are private in BOTH files.**  `equiv_of_local_unique_boxes`,
  `compact_compl_disjoint_of_c0_small`, `exists_pairwise_disjoint_ball_radii`,
  `finset_fold_min_spec` are `private` in `Core/BKKPR15_16GlobalProp16Unconditional4D.lean`
  and in `Core/BKKPR17_18ParallelDiscSigns4D.lean`.  A FAB2 file must re-implement them.

#### 19.1 THE KEY NEW FINDING: the balance is *not* actually needed at the A8 consumer

The A8 consumer of `cap_balance` is `exists_threeLevel_collaredTower_chart_A8`
(`Core/OAI_A8_ThreeLevelTowerChart4D.lean:570`, `hf_bal`), consumed at `:685` via
`kinkyDisc_oai_stage_in_outletDisk_open_A8`.  Reading that proof
(`Core/OAI_A8_LocalStageAttach4D.lean:487`):

```lean
have hsum_zero : OAIBridge.boolSignSum σ = 0 :=
  hσ_sum.trans (discSelfInterTwist_eq_zero_of_signSum_zero orient f h_bal)
```

so `h_bal` is used **once**, to conclude `boolSignSum σ = 0` for the *Boolean* sign array

```lean
σ i = decide (frameOrientSign4D orient f.extMap *
                manifoldTransverseSign4D orient (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) = 1)
```

of the **unordered** double points `(a i, b_pt i)` enumerated by the compiled
`exists_unordered_doublePoints_4D`.  `boolSignSum σ = 0` says: **the number of positive
unordered double points equals the number of negative ones.**

The crucial extra fact (compiled, in the repo) is that in dimension `4` the transverse
sign is **symmetric** under exchanging the two sheets:
`manifoldTransverseSign4D_swap` (`Core/P1BFAB2_BalanceGeneral4D.lean`, `fab2_manifoldTransverseSign_swap_core`).
Hence the *ordered* sum over `orderedDPSet4D` is `2 ×` the *unordered* sum, and
`discSelfInterSignSum orient f = 0` is **equivalent** to `boolSignSum σ = 0` for the
unordered enumeration.  So the balance condition that G4 must deliver is precisely:

> the prepared cap's unordered double points split evenly into `+1` and `-1`.

**That is the *same* condition as `discSelfInterSignSum = 0`, so G4 is not weakened — but
it also means the balance is an intrinsic property of the *prepared* cap, and the
preparation chain must preserve it.  This is exactly the one link of §16.**

#### 19.2 THE STRUCTURAL OBSTACLE, stated exactly

`exists_transverse_cap_perturbation` replaces the cap `C` by a cap `C'` whose core is

```lean
C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, w' u))
```

with `w' u = Σ_a boxBump2D (c a) r u • v_a` — the cap is **pushed off** the core by a
normal displacement field `w'`.  The double-point set of `C'` is therefore

```lean
{p | p.1 ≠ p.2 ∧ C.disc.extMap (euc2ProdToEuc4 (p.1.1, w' p.1.1))
        = C.disc.extMap (euc2ProdToEuc4 (p.2.1, w' p.2.1))}
```

which is **not** the double-point set of `C`.  So the engine genuinely *changes* the
double-point set, and the balance is NOT automatically preserved.  Whether it is
preserved is the mathematics of BKKPR Lemma 17.7 (`k₊ = k₋` survives the push-off), and
**it is not compiled anywhere in the repo**.

The good news, from §18 and from `disc_parallelOffset_signs`: the *single-bump, single-
direction* case is exactly the situation `disc_parallelOffset_signs` handles (a constant
offset `v`), and the *local* stability theory
(`local_manifold_transverse_stability_normal_pert`) handles the *small* case.  The
remaining work is to build the **general bump-shear stability** with a *sign-preserving*
bijection between the old and the new unordered double points, with the sign *reversed*
according to the sheet exchange — the same shape as `disc_parallelOffset_signs`, but with
the varying offset `boxBump2D c r u • v` instead of the constant `v`.

#### 19.3 The direct alternative: use the model's OWN caps

The model height-2 grope `G_W k` supplies the caps `height2CapDisc (G_W k) i`; the
prepared caps are *perturbations* of them.  The A3 Euclidean model
(`Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131`) has, compiled but **private**,
`((G.childA j).childA l).disc.doublePoints = ∅` for its top caps.  If that emptiness were
**public**, then the model's caps would have `discSelfInterSignSum = 0` and — since
`V3BalancedCoreCaps.exists_separatedFrames` preserves the balance *literally* — the
separated caps would be balanced too.  But the *prepared* (perturbed) caps are different
discs, so the emptiness of the model caps does **not** by itself give the balance of the
prepared caps.  **The link is still the engine.**

**Consequence: G4's `cap_balance` reduces to EXACTLY ONE mathematical question, which is
now stated in the sharpest possible form:**

> *Does the push-off of a disc by a small normal displacement field `w` preserve the
> algebraic self-intersection number?*

i.e. `discSelfInterSignSum orient C' = discSelfInterSignSum orient C` for the
`C'` produced by `exists_transverse_cap_perturbation`.  Everything else in G4 is
compiled.

**Note on the "injectivity shortcut".**  There is a *second*, independent way to kill the
balance: if the *prepared* cap's core is injective, then its double-point set is empty and
its balance is `0` trivially (`fab2_selfInterSignSum_zero_of_injective_core`).  The engine
`disc_eliminate_bad_self_dp` is precisely a machine for *making the double points
transverse*; the remaining question is whether it can be run so as to leave **no** double
points at all (which is what the A3 model's own caps have).  That is the *geometric*
version of the same link.


## What is NOT proved

### G2 — three obligations, exactly

1. **The ambient model chart** `chart : V ≃ₜ W` with `V ⊆ M`.  The V3 residual already
   supplies `W k`, `inv k`, `_hW_open`, `_hW_sub`, `_hW_inj`, `_hW_image`,
   `_hInv_smooth`, `_hInv_left`, `_hInv_right`, `_hInv_collar`
   (`Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:69-86`); **what is missing is
   the composition** of those with A8's chart, i.e. the fact that A8's chart and V3's
   `collarExt` agree on the collar.
2. **Identifying A8's *model* attaching germ `id` with the prescribed Whitney germ
   `OG.b_W k`.**  A8's chart carries `attaching_germ : SameBoundaryGerm
   ct.tower.attachingBoundary.chart id` — the *model* germ, not the prescribed one.
   The tools are `Core/P1BFAB2_GermFreedom4D.lean` and
   `Core/P1BFAB2_DoubledRadiusBridge4D.lean`.
3. **The fixed collar** `OAIWhitneyFixedCollar` — its `product_eq` clause reads the
   tower's germ at the *doubled* radius, and the seam roles of
   `OG.outerCollar k : OuterWhitneyCollar4D (b_W k) (b_W_K k)` are **swapped** relative
   to the needed `OuterWhitneyCollar4D innerBoundary b` with `b = OG.b_W k`.

Plus: producing `FAB2AssemblyDataV2 (OG.b_W k)` to discharge the last conjunct of
`P1BFAB2TowerAssemblyPropV2`.

### G4 — two obligations, exactly

1. **The geometric half of `cap_balance`.**  The *algebra* is done (§12): the balance
   `discSelfInterSignSum P.orient (cap k i).disc = 0` is **equivalent** to the
   existence of a fixed-point-free sign-reversing involution on the unordered
   double-point indices of the cap.  The *transfer* is now done too (§13): the balance
   survives a normal shear of an injective-core disc, and the original height-2 caps
   of A3's Euclidean model have `doublePoints = ∅` (compiled).  **What remains is
   exactly one link:** that the shears actually used by the compiled preparation
   `exists_transverse_cap_perturbation` are "small enough" in the sense of
   `disc_pert_transverse_stability_self` (i.e. satisfy
   `‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε` for the `ε` produced there), and that the
   *iteration* over the finite sequence of shears preserves the property.  Note that
   the preparation's engine uses its own local transversality argument
   (`local_manifold_transverse_stability_normal_pert`) with its own margins, so the
   `ε`-smallness is **not** automatic.
   Alternatively, one can bypass this link by exhibiting the sign-reversing pairing
   directly for the prepared cap — a repo-wide grep found exactly **one** compiled
   producer of such a statement for a concrete map:
   `OAI_A8_KinkyLayerChart4D.exists_balanced_2kink_disc_A8` (an explicit `Euc4` 2-kink
   example with `k₊ = k₋ = 1`).
2. **P1C's `P1CSelectedCrossingMeridianFills`** — must produce an actual
   `P1CPreparedRootTorusGeometry G` for the actual family.  This is P1C's residual;
   FAB2 can only supply the `G` it consumes.

### G3, G5 — open

* **G3.**  Lane A9 stopped at 15:42Z without creating `Poincare4DModern/Accept/A9b.lean`.
  Its compiled modules: `OAI_A9_IntrinsicStage4D.lean` (`exists_stage_seam_diffeo_A9`,
  `exists_stage_seam_glued_A9`, `exists_oaiHandleSites_scaledReparam_A9`,
  `exists_oaiNormalBridge_A9`), `OAI_A9_IntrinsicStageGlue4D.lean`
  (`exists_intrinsic_oai_stage_embedding_A9`, `pullback_by_oai_framedSurface_A9`),
  `OAI_A9_SeamGluing4D.lean` (`exists_glued_4d_annulus_seam_A9`,
  `exists_glued_4d_seam_A9`), `OAI_A9_SeamAndTorusBridge4D.lean`
  (`oaiEuc4ToComplex_A9`).  Remaining blueprint (A9's `REPORT.md` §5): Module 2C
  `OAI_A9_Stage2CollarGlue4D.lean`, Module 3 `OAI_A9_StandardBodyTower4D.lean`, Module 4
  `OAI_A9_BodyStagesRealization4D.lean`, Module 5 `OAI_A9_BodyStages_NonVacuity4D.lean`
  + `Accept/A9b.lean`.  The target structure is A8's
  `OAIBodyStagesWithOutletDisks_A8` (30-odd fields).
* **G5.**  `theorem fab2_closed : Poincare4DModern.Core.hP1B_v3` in
  `Poincare4DModern/Accept/FAB2.lean`, from G2 and G4 through
  `Poincare4DModern.Accept.p1b_closed` — **only** when both are really proved.

## Notes for a stranger

1. `Core/P1BFAB2_AssemblyData4D.lean` and `Core/P1BFAB2_TowerAssembly4D.lean` are **left in
   place unchanged** (never rename or delete existing declarations).  They are superseded
   for use by the `V2` files, but they are not wrong as *statements* — only the `germ`
   field is uninhabitable, and that is now refuted in a compiled theorem.
2. `OAIWhitneyFixedCollar.product_eq` is the clause to attack.  Its hypothesis is
   `t₀ ≤ ‖p.1.1‖` **and** `‖p.1.1‖ ≤ 1/2`; the doubled base radius is then `2‖p.1.1‖ ≤ 1`.
   `P1BGeometricHandoffV3.collar_inward_match` says that for `‖p.1.1‖ ≤ 1/2`
   `outerCollar k`'s map equals `baseMap` at the doubled-radius `Euc4` point
   `euc2ProdToEuc4 (diskReparam k (2 • p.1.1.1), p.1.2.1)` — the *same* doubled radius
   that `product_eq` uses.  **This is the geometric bridge**: the ambient collar's inner
   half and the tower's germ are read at the same point.
3. The **type coercions** in this lane are subtle and cost several build cycles to get
   right: `p.1.1` for `p : ↑attachingRegion` is a `ClosedD2` (a subtype of `Euc2`), not an
   `Euc2`; `p.val.1.1` is the `Euc2`; `p.val.2.1` is the normal `Euc2`.  Use
   `(fab2ProbeA.1.1 : Euc2)` to force the coercion.
4. A `def` that is used inside its own structure's field type must not mention the
   structure (`D.chart` inside `FAB2AssemblyDataV2` is an error). Express such facts via
   `chart.symm ⟨…, w_sub p⟩ = b.map p` instead.
5. For norms of `ℂ` use `rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]` then
   `simp`; `simp [norm_smul, …]` does not fire.
6. `handleToEuc4`'s domain is the *closed unit ball* product `ClosedUnitBall 2 × ClosedUnitBall 2`,
   not `Euc2 × Euc2` — `euc4ToEuc2Prod` has the wider type and cannot be fed to it.
7. `FramedImmersedDisc.agrees_boundary` is stated as `framing p.1 = b.map p` — the needed
   equality for `Set.range b.map ⊆ Set.range C.framing` is the statement **itself**,
   not its `symm`.
8. `Disjoint.mono` in Mathlib has the shape `Disjoint.mono (h₁ : a ≤ b) (h₂ : c ≤ d) :
   Disjoint b d → Disjoint a c` — note the *reversed* conclusion.
9. `discSelfInterSignSum orient f = selfInterSignSum4D orient f.extMap` and
   `selfInterSignSum4D orient F` computes over `orderedDPSet4D (fun x => F (euc2ProdToEuc4 (x,0)))`,
   whose predicate is `p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ core p.1 = core p.2`
   (projections `h.1`, `h.2.1`, `h.2.2.1`, `h.2.2.2`).

## Exact next step

**G4, the last link of the balance transfer.**  §13 proves the *one-step* transfer: a
normal shear small enough in the sense of `disc_pert_transverse_stability_self` keeps
the core injective and keeps `discSelfInterSignSum = 0`.  The link still missing is
between that theorem and the *compiled* preparation.

Concretely, the deliverable is a FAB2 lemma of the shape

```lean
fab2_preparedCap_balance
    (T : V3PreparedTripleFreeCaps (Cgen k)) (i : Height2CapIndex (G_W k)) :
    discSelfInterSignSum P.orient (T.cap … i).disc = 0
```

Two routes.

**Route A (recommended): the smallness link.**  Show that the shears used by
`exists_transverse_cap_perturbation` (`Core/BKKPR17_18PushOff4D.lean:710`) satisfy
the `ε`-smallness of `disc_pert_transverse_stability_self`, and that the balance can
be iterated over the finite sequence of shears.  Concretely one wants a FAB2 lemma

```lean
fab2_shear_smallness_of_perturbation
    … : ∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε
```

for the `φ` that the perturbation engine constructs, together with an iteration
principle `fab2_balance_iterated` : if `D₀` has injective core and
`Dᵢ₊₁ = normalShearDisc Dᵢ r₀ φᵢ` with `φᵢ` small enough *at step `i`*, then
`Dₙ` has injective core.  The obstacle: the engine's own local argument
`local_manifold_transverse_stability_normal_pert` works with its own margins and is
not the `ε` of `disc_pert_transverse_stability_self`; the two margins must be
compared.

**Route B (fallback): exhibit the pairing directly.**  Deliver a FAB2 lemma of the
shape

```lean
fab2_preparedCap_signReversingPairing
    (T : V3PreparedTripleFreeCaps (Cgen k)) (i : Height2CapIndex (G_W k)) :
    ∃ (k₂ : ℕ) (a b : Fin k₂ → Euc2) (inv : Fin k₂ → Fin k₂),
      … (the hypotheses of fab2_selfInterSignSum_zero_of_signReversingPairing) …
```

The ingredients available are: `T.cap_sign` (every double point is transverse, with
the *cross-cap* version available too), `T.cap_no_triple` (no three caps meet at a
point — this is what makes a sign-reversing involution well defined), `T.cap_finite`
(finitely many double points), and `T.cap_bdy_disjoint_other`.

**Why a pairing should exist here.**  The preparation perturbs the caps
*independently* (`exists_tripleFree_transverse_discFamily` perturbs one cap at a time
against the already-fixed ones).  The double points of a single perturbed cap are
therefore created by that cap's own perturbation, and the *signs* of the double points
of a generic perturbation of a cap whose original core is **injective** are, in the
dimension-4 count, one `+1` and one `-1` per crossing pair — this is the standard
"kink" picture.  That is exactly what `OAI_A8_KinkyLayerChart4D.exists_balanced_2kink_disc_A8`
records for the explicit example.  So the most promising route is:

> **Show that the perturbation used by `exists_transverse_cap_perturbation` creates
> double points in *opposite-sign pairs*,** i.e. that the perturbation is a composition
> of local "kinks" each contributing one `+1` and one `-1`.

This is a statement about the perturbation's construction, not about the abstract
`V3PreparedTripleFreeCaps` interface — so it will have to be proved at the level of
`exists_transverse_cap_perturbation` / `exists_family_transverse_caps_v3`, or as a
*separate* construction of the prepared caps that keeps the pairing data.

**Route C (fallback): build the balanced caps directly,** bypassing the generic
perturbation: e.g. produce a cap whose double points are explicitly a 2-kink family,
using the `multiKinkFramed` device of `OAI_A8_KinkyLayerChart4D`.  That would require
the cap to keep the prescribed attaching boundary — the device lives in `M = Euc4`, so
it would need to be pulled back into `M` along the model chart of §1.

**After that**, G2's three obligations (the composed ambient chart, the germ
identification, the fixed collar) are FAB2's remaining work, then G3, then G5.

## Exact next step (updated 01:16Z — supersedes the routes A/B/C above)

§17 diagnosed the obstruction precisely: the compiled stability theorem is a
*radial*-shear theorem and the engine's shear is *ball-supported*, so the two are
incompatible.  Route A (the ε-smallness link) is therefore **refuted as formulated**,
and Route B (one fixed direction) is **refuted on its own terms** (the engine's total
displacement is a sum of bumps with *different* directions).  Do not spend more time
on them.

**The deliverable now is `Core/P1BFAB2_BumpShearStability4D.lean`:** a FAB2 theorem
giving the *ball-supported* analogue of `disc_pert_transverse_stability_self`, i.e. for
the bump shear `normalShear4D c r v` of `Core/BKKPR17_18PushOff4D.lean:261`

```lean
theorem fab2_bumpShear_stability
    (orient : SmoothOrientation4D M) (horient_loc : …)
    (D : CInfFramedDisc b) (hD_bij : …) (hint : …) (htransv : …)
    (c : Euc2) (r : ℝ) (hr : 0 < r) (v : Euc2)
    (hD_inj : Function.Injective (fun x : ClosedD2 => D.core x))   -- or the finiteness+transversality of D's DP set
    (hε : …) :
    ∃ (D' : CInfFramedDisc b) (e : fab2DP D ≃ fab2DP D'),
      ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
          (e p).val.1.1 (e p).val.2.1
        = manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1.1 p.val.2.1
```

with `D'` the disc `D.extMap ∘ normalShear4D c r v` (or the corresponding
`CInfFramedDisc`).  The ingredients to reuse:

* `disc_pert_transverse_stability_self`
  (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:4986`) — its proof structure
  (`disc_uniform_local_inj`, `local_manifold_transverse_stability_normal_pert` at
  `:3191`, `equiv_of_local_unique_boxes`, `compact_compl_disjoint_of_c0_small`) is
  reusable **verbatim**; only the support hypothesis is to be replaced by the bump's
  ball support (`boxBump2D c r u = 0` for `u ∉ ball c (3r/4)`,
  `boxBump2D_eq_zero_outside`, `boxBump2D_eq_one_on_core` at
  `Core/BKKPR17_18AmbientTransv4D.lean:1021/1034`).
* the algebraic glue already compiled: `fab2_selfInterSignSum_eq_of_engine_equiv`
  (`Core/P1BFAB2_SignSumInvariant4D.lean:241`) and
  `fab2_selfInterSignSum_eq_of_coreMap_eq`
  (`Core/P1BFAB2_ChainTransfer4D.lean:82`);
* the chain assembly: `fab2_preparedCap_balance_of_transverse_chain`
  (`Core/P1BFAB2_ChainTransfer4D.lean:144`) — once `hfirst` is discharged, G4's
  `cap_balance` for the *injective-core* case follows from
  `fab2_preparedCap_balance_zero_of_injective_core_of_transverse_chain`;
* the general case additionally needs the *pairing*: the compiled
  `fab2_selfInterSignSum_zero_of_signReversingPairing`
  (`Core/P1BFAB2_BalanceGeneral4D.lean`) and the repo's
  `signed_sum_eq_zero_of_opposite_involution` (`Core/SmoothFramedDET.lean:130`).

Build command (after `ps -axo comm | grep -c -E '/lean$'` confirms ≤ 10 Lean jobs):

```sh
zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/P1BFAB2_BumpShearStability4D.lean
```

**If this route stalls for ~3 hours**, move to G2 (obligation (a): the composed ambient
model chart `V ≃ₜ W`), which is independent of G4 and uses the already compiled
`Core/P1BFAB2_ModelChart4D.lean` + `Core/P1BFAB2_SmoothModelChart4D.lean`.
