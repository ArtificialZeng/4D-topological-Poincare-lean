STATUS: OPEN (G1 PROVED-BUT-VACUOUS then REPAIRED with a compiled refutation; G2 PARTIAL — the model chart, the doubled-radius bridge, the linear model FramedCircle ingredients, the germ-freedom facts and the architecture survey are compiled, the composed ambient chart and the fixed collar are not; G3 OPEN; G4 PARTIAL — `coreBoundary_pair` is fully derived; the algebra of `cap_balance` is reduced to a sign-reversing pairing; the algebraic self-intersection number is compiled to be invariant under a sign-preserving bijection of the ordered double-point sets (and to depend only on the core map); and the WHOLE preparation chain is compiled — the two transverse engines (via their own `e_self`, no size hypothesis) and the core-fixed thinning (literally unchanged) — so `cap_balance` reduces to EXACTLY ONE unproved link, the balance transfer across the bump shear of `exists_transverse_cap_perturbation`. DIAGNOSIS 2026-12-06T04:35Z (compiled sources re-read again; no new theorems since 01:16Z): the compiled stability theorem `disc_pert_transverse_stability_self` is a RADIAL-shear theorem (`hφ_supp : ∀ u, r₀ < ‖u‖ → φ u = 0`) while the engine's shear is BALL-supported (`boxBump2D c r u • v`), so the two are incompatible and the engine's `e_self` is unobtainable as-is; furthermore the engine's total displacement sums bumps with DIFFERENT directions, so it is not a multiple of one vector and the reflection-involution argument does not apply either. Reading the upstream proof line by line shows the radial support hypothesis `hφ_supp` is used in EXACTLY ONE place — extending the smallness bound from `ClosedD2` to all of `Euc2` — so the radial support is an artefact, not mathematics, and a GLOBAL-smallness variant of the stability theorem applies to the engine's accumulated displacement (the bump vanishes off its ball, hence so does its derivative). Separately confirmed and now recorded: `V3BalancedCoreCaps.cap` is a FREE CHOICE of cap family (the residual `P1BHeight2CoreCapSeparationV3` asks only for `Nonempty (V3BalancedCoreCaps Q)`, not for the prepared caps), and the pipeline's model caps carry only FINITENESS of double points (`Stage2BasisAttachments.finiteAA/AB/BA/BB`), never emptiness — so the injective-core shortcut does not apply to `G_W`. `cap_balance` is consumed at exactly one place (`OAI_A8_ThreeLevelTowerChart4D.lean:1209`) and `exists_separatedFrames` preserves it literally. Next deliverable: `Core/P1BFAB2_PushOffBalance4D.lean`, the GLOBAL-smallness stability theorem giving a sign-preserving `e_self` for the engine's bump shear, and hence the balance transfer. P1C's `P1CSelectedCrossingMeridianFills` is not; G5 OPEN. The Poincaré theorem is NOT proved.)

# W2-FAB2 — Checkpoint Report

*Written 2026-12-05T18:33Z for an unsupervised long run (see `coord_lead/W2/FAB2/GOALS.md`;
the project is paused for every other lane).*

---

## 1. Summary of scope and open target

FAB2 is a worker lane on frontier residuals of the 4D TOPOLOGICAL Poincaré
formalization (`poincare4d_modern`). Its goals, in order:

| Goal | Target | Status |
| :--- | :--- | :--- |
| G1 | `Core/P1BFAB2_TowerAssembly4D.lean` + implication to the residual | **PROVED BUT VACUOUS → REPAIRED** |
| G2 | `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3` | **PARTIAL** |
| G3 | Pillar B body: the two-level body implementation of `Accept/A9b.lean` | **OPEN** |
| G4 | `Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3` + P1C's `P1CSelectedCrossingMeridianFills` | **OPEN** |
| G5 | `theorem fab2_closed : Poincare4DModern.Core.hP1B_v3` in `Poincare4DModern/Accept/FAB2.lean` | **OPEN** |

**The Poincaré theorem remains OPEN.** No file outside the FAB2 lane was edited; no
`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by` or `native_decide` appears in any
FAB2 file; every theorem listed below has a compiled `#print axioms` output of exactly
`[propext, Classical.choice, Quot.sound]`.

---

## 2. The single most important finding

**The FAB2 assembly data as originally typed is uninhabitable, and this is now a
compiled theorem, not a suspicion.**

```lean
theorem FAB2AssemblyData_inhabitation_refuted {M : Type} [TopologicalSpace M]
    {K : Set M} (b : FramedDiskBoundary M K) : ¬ Nonempty (FAB2AssemblyData b)
```

Cause: the `germ` field reads `b.map p` off the tower's attaching chart at the **base
circle** point `p.1.1` alone, while `b.map` ranges over the whole attaching region
`S¹ × D²` and is injective (`b.isEmbedding`).  Two explicit witnesses
(`fab2ProbeA`, `fab2ProbeB`) share the base circle and differ in the normal disc.

Consequence: the G1 reduction `P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly` was
true only vacuously.  This was published to `coord_lead/W2/INTERFACE_NOTES.md` at 17:37Z.

Repair (rule 1 of `GOALS.md` applied exactly): `Core/P1BFAB2_AssemblyDataV2.lean` states
and proves the repaired structure `FAB2AssemblyDataV2` — the prescribed boundary is read
off the model chart at the **model handle point** `oaiEuc4ToComplex_A9 (handleToEuc4 p.val)`,
which depends on *both* coordinates of `p` — together with the compiled
`FAB2AssemblyDataV2.no_collision` lemma, and
`Core/P1BFAB2_TowerAssemblyV2.lean` gives the **non-vacuous** reduction
`P1BSeparatedGeometricTowerAssemblyV3_of_fab2AssemblyV2`.

---

## 3. G2 — what is compiled and what is missing

### 3.1 The residual's exact shape

`P1BSeparatedGeometricTowerAssemblyV3` concludes

```lean
∃ A : OG.κ → Set M,
  Pairwise (fun i j => Disjoint (A i) (A j)) ∧
  (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
  (∀ k, HasControlDiameter r ε_int (A k)) ∧
  ∃ C : OG.κ → OAIInwardTowerChart M,
    (∀ k, (C k).V ⊆ A k) ∧
    (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))
```

### 3.2 Compiled ingredients

* `Core/P1BFAB2_ModelChart4D.lean` — 16 lemmas: the model chart of `M` around the
  attaching region, an **open** region `R` on which `baseMap` is injective with open
  image, and the model handle coordinates of the prescribed boundary.
* `Core/P1BFAB2_SmoothModelChart4D.lean` — `fab2_smoothModelChart` and
  `fab2_prescribed_boundary_is_smooth`: the smoothness of the prescribed boundary comes
  **only** from `baseMap` (`FramedDiskBoundary` is purely topological).
* `Core/P1BFAB2_ModelFramedCircle4D.lean` / `Core/P1BFAB2_FramedCircle4D.lean` — the
  model `FramedCircle`; the model chart `oaiEuc4ToComplex_A9 : Euc4 ≃L[ℝ] complexTwoSpace`
  is a **full-rank linear local diffeomorphism** of the 4-dimensional model (OAI's
  `DiffeoOn.lin` / `LocalDiffeoAt.lin`).
* `Core/P1BFAB2_DoubledRadiusBridge4D.lean` — the exact model point at which
  `OAIWhitneyFixedCollar.product_eq` reads the tower's germ, and its radius bookkeeping.
* `Core/P1BFAB2_GermFreedom4D.lean` — the germ relation is local to a neighbourhood of
  the attaching circle, so the tower's germ **value** at the doubled-radius point is free
  and `product_eq` is satisfiable.

### 3.3 The two remaining obstacles (both structural, not Lean difficulties)

1. **The four-level tower.**  OAI's `AmbientTowerDomain.exists_tower_family` grows
   `[.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]` but demands
   `InessentialIn V V` — an ambient triviality condition — and `admitsCornerTori`.  The
   V3 hypotheses do not supply these.
2. **The swapped seam roles.**  The existing ambient collar is
   `OG.outerCollar k : OuterWhitneyCollar4D (b_W k) (b_W_K k)` — inner seam `b_W k`,
   outer seam `b_W_K k`.  The fixed collar needs `OuterWhitneyCollar4D innerBoundary b`
   whose **outer** seam is `b` = `OG.b_W k`.  The roles are exchanged, so the fixed collar
   must run *inward* from the prescribed boundary.  (Recorded in
   `coord_lead/W2/INTERFACE_NOTES.md` at 18:45Z.)

**The geometric bridge that does match:** `P1BGeometricHandoffV3.collar_inward_match` says
that for `‖p.1.1‖ ≤ 1/2` the ambient collar's map equals `baseMap` at the **doubled**
radius `euc2ProdToEuc4 (diskReparam k (2 • p.1.1.1), p.1.2.1)` — the same doubled radius
`product_eq` uses.  The ambient side and the tower germ are read at the same point.

---

## 4. G3, G4, G5 — not started

* **G3.**  Lane A9 stopped at 15:42Z without creating `Poincare4DModern/Accept/A9b.lean`;
  its compiled modules are `OAI_A9_IntrinsicStage4D.lean`, `OAI_A9_IntrinsicStageGlue4D.lean`,
  `OAI_A9_SeamAndTorusBridge4D.lean`, `OAI_A9_SeamGluing4D.lean`.  The remaining blueprint
  (A9's `REPORT.md` §5) is Module 2C `OAI_A9_Stage2CollarGlue4D.lean`, Module 3
  `OAI_A9_StandardBodyTower4D.lean`, Module 4 `OAI_A9_BodyStagesRealization4D.lean`, Module 5
  `OAI_A9_BodyStages_NonVacuity4D.lean` + `Accept/A9b.lean`.
* **G4.**  `V3PreparedTransverseCaps.exists_preparedTripleFreeCaps` supplies everything for
  `V3BalancedCoreCaps` except `cap_balance` (`discSelfInterSignSum = 0`) and
  `coreBoundary_pair`; `V3BalancedCoreCaps.exists_separatedFrames` is compiled for the
  thickening step.  FAB2 has now compiled: `coreBoundary_pair` **derived** from the
  already-demanded pairwise framing disjointness; the **algebra** of `cap_balance`
  reduced to a sign-reversing pairing on the unordered double points; and the
  **transfer** `fab2_selfInterSignSum_zero_of_shear_of_injective_core`, i.e. the
  balance survives a normal shear of an injective-core disc.  Since the original
  height-2 caps of A3's Euclidean model have `doublePoints = ∅` (compiled), the
  remaining G4 link was at first thought to be the smallness of the preparation's
  actual shears plus the iteration over them.
  **That diagnosis was wrong, and is now corrected by three more compiled files.**
  `Core/P1BFAB2_SignSumInvariant4D.lean` compiles the *algebraic* invariance of the
  self-intersection sign sum under a sign-preserving bijection of the ordered
  double-point sets; `Core/P1BFAB2_EngineTransfer4D.lean` applies it to the two
  engines of `exists_tripleFree_transverse_discFamily`, each of which exports its
  **own** sign-preserving `e_self` (so no size hypothesis is needed at all); and
  `Core/P1BFAB2_ChainTransfer4D.lean` adds the core-fixed thinning (which leaves the
  sign sum literally unchanged) and assembles the chain.  **G4's `cap_balance` now
  reduces to exactly one unproved statement:** the balance is transported across
  `exists_family_transverse_caps_v3 → exists_transverse_cap_perturbation`, whose
  perturbation is the one-parameter bump shear `φ u = boxBump2D c r u • v`.
* **G5.**  Only after G2 and G4 are really proved.

---

## 5. Exact next step

**G2, ingredient 2 — the ambient model chart and the four-level tower.**  Build, for each
Whitney index, the open `V ⊆ M`, the homeomorphism `chart : V ≃ₜ W` into the OAI model,
the tower with `HasLevels Tower.cappingPattern`, the inward neighbourhood `U`, and then
the fixed collar.  Route to try first: root the tower at OAI's `empty_framedSurface` with
the identity germ (already compiled as `FAB2RootTower`) and attach the three further
levels by `Tower.attach`; settle whether the tower can be grown inside a chosen `W`
without `AmbientTowerDomain`'s `InessentialIn` hypothesis — if not, the residual must be
repaired.

---

## 6. Single next step on resume

Read `coord_lead/W2/FAB2/HANDOVER.md` (rewritten 2026-12-05T18:33Z) and start from
`Core/P1BFAB2_DoubledRadiusBridge4D.lean` and `Core/P1BFAB2_FramedCircle4D.lean`.
Build with:

```sh
zsh coord_lead/W2/FAB2/build-direct.sh Poincare4DModern/Core/<FILE>.lean
```

(after `ps -axo comm | grep -c -E '/lean$'` confirms fewer than 10 running Lean jobs).
