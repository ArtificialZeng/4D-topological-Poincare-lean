import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_DualVacuousClauses
import Poincare4DModern.Outer.BKKPR20_Step3_DoubleTubeCrossTransport5D

/-! **Lane FAB3, part 8: the `dual_g*` clauses of `SmoothDoubleTubedCliffordNeckFamily` are
CROSS-INDEX statements, and the neck core is *exactly* the partner push-off caps plus the `L`
belt plus the two neck bands.**

## Why this file exists

Lane file #7 (`Outer/BKKPR20_Step3_FAB3_DualVacuousClauses.lean`) discharges the six `dual_g*`
clauses and `dual_g_cancel` of `SmoothDoubleTubedCliffordNeckFamily`
(`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`) from

```
hDisj : ∀ k₁ k₂ : χ,
  Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core) (Set.range (G k₂).framing)
```

— a hypothesis taken over **all** `k₁ k₂`. That hypothesis is **false**, and it is false for a
structural reason that is visible in the model:

* `SmoothDoubleTubeNeckData.extMapRaw`
  (`Outer/BKKPR20_Step3_SmoothDoubleTubeModel5D.lean:1418`) sends the north cap of the neck to
  `(G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth u, v)` and the south cap to
  `((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).extMap (doubleCapSouth u, v)`
  (see `extMapRaw_eq_north` at :1447 and `extMapRaw_eq_south` at :1556).
* Hence the neck core range **contains** the partner's positive resp. negative push-off core
  range, so `Disjoint (range (N k).core) (range (G k).framing)` is unsatisfiable at `k₁ = k₂`.

File #7's theorems remain true as implications, but their hypothesis can never be discharged, so
they are geometrically vacuous. This file provides the two corrections:

1. **Part B** — a *compiled refutation* of file #7's hypothesis at the same index
   (`step3_neckCore_notDisj_partner_FAB3`), so that the situation is recorded as a theorem and
   not as an omission.
2. **Part C** — the **cross-index** versions of the six `dual_g*` clauses and of `dual_g_cancel`,
   i.e. the version the family actually states: every `dual_g*` clause of the family carries the
   hypothesis `k₁ ≠ k₂`, and the cross-index disjointness

   ```
   hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
     Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core) (Set.range (G k₂).framing)
   ```

   is the geometrically plausible one (different collars, different Whitney discs).

## The geometric content (Parts A and D)

Part A identifies the three zones of the neck core *exactly*:

* the north cap zone (`9/16 < w.1 2`) is the partner's **positive push-off core**;
* the belt zone (`|w.1 2| < 3/8`) is the `L` core itself;
* the south cap zone (`w.1 2 < -9/16`) is the partner's **negative push-off core**.

Consequently (Part D) the cross-index condition `hDisjX` follows from four separate conditions,
one per part of the decomposition `SmoothDoubleTubeNeckData.range_core_subset_step3`
(`Outer/BKKPR20_Step3_DoubleTubeCoreDecomposition5D.lean:28`):

* the `L` core of index `k₁` misses the partner framing of index `k₂` — **this part is FREE**,
  because S3's compiled `exists_step3_alignedPartnerDuals` puts `L k`'s framing inside the
  closed raw thick-collar union while the partner framing avoids it (see lane file #1/#2,
  `step3_L_disjoint_alignedPartner_FAB3`);
* the positive push-off core of index `k₁` misses the partner framing of index `k₂`;
* the negative push-off core of index `k₁` misses the partner framing of index `k₂`;
* the two neck bands of index `k₁` miss the partner framing of index `k₂`.

This file does **not** prove the last three; it isolates them as the exact remaining geometric
obligation of G1/G2, and it proves the reduction rigorously. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

section DualCrossIndex

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {χ : Type}
  {orient : SmoothOrientation4D M}
  {L : χ → AnnularCInfFramedSphere M ∅}
  {G : χ → AnnularCInfFramedSphere M ∅}
  {v₁ v₂ : χ → Euc 2} {r₀ : χ → ℝ} {hr₀ : ∀ k, 0 < r₀ k}
  {hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1} {hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1}
  {N : ∀ k : χ, SmoothDoubleTubeNeckData (L k) (G k)
    (v₁ k) (v₂ k) (r₀ k) (hr₀ k) (hb₁ k) (hb₂ k)}

/-! ## Part A: the exact three-zone identification of the neck core -/

/-- **The north cap zone of the neck core IS the partner's positive push-off core.**

For `w : SphereS2` with `9 / 16 < w.1 2`,
`(N k).toAnnularCInfFramedSphere.core w` is the point
`((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core ⟨doubleCapNorth w.1, _⟩`. -/
theorem step3_neckCore_eq_gPos_core_FAB3 (k : χ) (w : SphereS2) (hw : 9 / 16 < w.1 2) :
    (N k).toAnnularCInfFramedSphere.core w =
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core
        ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩ := by
  have hwne : w.1 ≠ 0 := by
    intro h
    have hn := mem_sphere_zero_iff_norm.mp w.2
    rw [h, norm_zero] at hn
    norm_num at hn
  have hcap := (N k).extMapRaw_eq_north (p := (w.1, (0 : Euc 2))) hwne
    (by rw [unitVec3_of_mem_sphere w.2]; exact hw) (by norm_num)
  change (N k).extMapRaw (w.1, 0) = _
  rw [hcap, unitVec3_of_mem_sphere w.2]
  exact (G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k) |>.extMap_eq
    ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩
    ⟨0, mem_closedBall_self zero_le_one⟩

/-- **The belt zone of the neck core IS the `L` core.** For `w : SphereS2` with
`|w.1 2| < 3 / 8`, `(N k).toAnnularCInfFramedSphere.core w` is the point
`(L k).core ⟨doubleBeltMid w.1, _⟩`. -/
theorem step3_neckCore_eq_L_core_FAB3 (k : χ) (w : SphereS2) (hw : |w.1 2| < 3 / 8) :
    (N k).toAnnularCInfFramedSphere.core w =
      (L k).core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (by linarith)⟩ := by
  have hwne : w.1 ≠ 0 := by
    intro h
    have hn := mem_sphere_zero_iff_norm.mp w.2
    rw [h, norm_zero] at hn
    norm_num at hn
  have hw16 : |w.1 2| < 7 / 16 := by
    have := (abs_lt.mp hw)
    linarith
  have hcap := (N k).extMapRaw_eq_mid (p := (w.1, (0 : Euc 2))) hwne
    (by rw [unitVec3_of_mem_sphere w.2]; linarith [(abs_lt.mp hw16).1])
    (by rw [unitVec3_of_mem_sphere w.2]; linarith [(abs_lt.mp hw16).2]) (by norm_num)
  change (N k).extMapRaw (w.1, 0) = _
  rw [hcap, unitVec3_of_mem_sphere w.2]
  exact (L k).extMap_eq
    ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (by linarith)⟩
    ⟨0, mem_closedBall_self zero_le_one⟩

/-- **The south cap zone of the neck core IS the partner's negative push-off core.**

For `w : SphereS2` with `w.1 2 < -9 / 16`, `(N k).toAnnularCInfFramedSphere.core w` is the point
`(((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).core
⟨doubleCapSouth w.1, _⟩`. -/
theorem step3_neckCore_eq_gNeg_core_FAB3 (k : χ) (w : SphereS2) (hw : w.1 2 < -9 / 16) :
    (N k).toAnnularCInfFramedSphere.core w =
      (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).core
        ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩ := by
  have hwne : w.1 ≠ 0 := by
    intro h
    have hn := mem_sphere_zero_iff_norm.mp w.2
    rw [h, norm_zero] at hn
    norm_num at hn
  have hcap := (N k).extMapRaw_eq_south (p := (w.1, (0 : Euc 2))) hwne
    (by rw [unitVec3_of_mem_sphere w.2]; exact hw) (by norm_num)
  change (N k).extMapRaw (w.1, 0) = _
  rw [hcap, unitVec3_of_mem_sphere w.2]
  exact ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D |>.extMap_eq
    ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩
    ⟨0, mem_closedBall_self zero_le_one⟩

/-! ## Part B: the compiled REFUTATION of lane file #7's hypothesis at the same index -/

/-- **REFUTATION of the same-index disjointness hypothesis of lane file #7.**

For every `k : χ` and every `w : SphereS2` with `9 / 16 < w.1 2`, the neck core range and the
partner framing range are **not** disjoint: they share the point
`((G k).shiftFrame (v₁ k) …).core ⟨doubleCapNorth w.1, _⟩`.

This is the compiled reason why the hypothesis of
`Outer/BKKPR20_Step3_FAB3_DualVacuousClauses.lean` cannot be discharged: it is false. The
family's `dual_g*` clauses are cross-index statements and are therefore unaffected. -/
theorem step3_neckCore_notDisj_partner_FAB3 (k : χ) (w : SphereS2) (hw : 9 / 16 < w.1 2) :
    ¬ Disjoint (Set.range (N k).toAnnularCInfFramedSphere.core) (Set.range (G k).framing) := by
  intro hd
  let w' : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩
  have hcap : (N k).toAnnularCInfFramedSphere.core w =
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core w' :=
    step3_neckCore_eq_gPos_core_FAB3 k w hw
  have hmem : ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core w'
      ∈ Set.range (G k).framing :=
    step3_pushoff_core_mem_framing_FAB3 (G k) (v₁ k) (r₀ k) (hr₀ k) (hb₁ k) w'
  have hNmem : (N k).toAnnularCInfFramedSphere.core w
      ∈ Set.range (N k).toAnnularCInfFramedSphere.core :=
    step3_annular_core_mem_coreRange_FAB3 (D := (N k).toAnnularCInfFramedSphere) w
  have hNmem' : (N k).toAnnularCInfFramedSphere.core w ∈ Set.range (G k).framing := by
    rw [hcap]; exact hmem
  exact (Set.disjoint_left.mp hd hNmem hNmem').elim

/-- **The same-index NECK-vs-`gPos` intersection set is NONEMPTY.** This is the same-index
counterpart of `step3_dual_gPos_set_empty_FAB3` of lane file #7. -/
theorem step3_dual_gPos_sameIndex_nonempty_FAB3 (k : χ) (w : SphereS2) (hw : 9 / 16 < w.1 2) :
    {q : SphereS2 × SphereS2 | (N k).toAnnularCInfFramedSphere.core q.1 =
        ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2} ≠ ∅ := by
  intro hE
  have hmem : (w, ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩) ∈
      {q : SphereS2 × SphereS2 | (N k).toAnnularCInfFramedSphere.core q.1 =
        ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2} := by
    refine Set.mem_ofPred_eq.mpr ?_
    rw [step3_neckCore_eq_gPos_core_FAB3 k w hw]
  exact (hE ▸ hmem).elim

/-! ## Part C: the CROSS-INDEX versions of the `dual_g*` clauses -/

/-- **The NECK-vs-`gPos` intersection set is EMPTY at CROSS indices.**

This is the cross-index hypothesis the family actually needs:
`∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (range (N k₁).core) (range (G k₂).framing)`. -/
theorem step3_dual_gPos_set_empty_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) :
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅ := by
  ext q
  constructor
  · intro hq
    exfalso
    have hGmem : ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2
        ∈ Set.range (G k₂).framing :=
      step3_pushoff_core_mem_framing_FAB3 (G k₂) (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂) q.2
    have hNmem : (N k₁).toAnnularCInfFramedSphere.core q.1
        ∈ Set.range (N k₁).toAnnularCInfFramedSphere.core :=
      step3_annular_core_mem_coreRange_FAB3 (D := (N k₁).toAnnularCInfFramedSphere) q.1
    have hNmem' : (N k₁).toAnnularCInfFramedSphere.core q.1 ∈ Set.range (G k₂).framing := by
      rw [hq]
      exact hGmem
    exact Set.disjoint_left.mp (hDisjX k₁ k₂ hne) hNmem hNmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The NECK-vs-`gNeg` intersection set is EMPTY at CROSS indices.** -/
theorem step3_dual_gNeg_set_empty_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) :
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅ := by
  ext q
  constructor
  · intro hq
    exfalso
    have hGmem : (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2
        ∈ Set.range (G k₂).framing :=
      step3_reversePushoff_core_mem_framing_FAB3 (G k₂) (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂) q.2
    have hNmem : (N k₁).toAnnularCInfFramedSphere.core q.1
        ∈ Set.range (N k₁).toAnnularCInfFramedSphere.core :=
      step3_annular_core_mem_coreRange_FAB3 (D := (N k₁).toAnnularCInfFramedSphere) q.1
    have hNmem' : (N k₁).toAnnularCInfFramedSphere.core q.1 ∈ Set.range (G k₂).framing := by
      rw [hq]
      exact hGmem
    exact Set.disjoint_left.mp (hDisjX k₁ k₂ hne) hNmem hNmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The `dual_gPos_north` clause of the family, from cross-index disjointness.** -/
theorem step3_dual_gPos_north_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2) :
    (N k₁).toAnnularCInfFramedSphere.core w₁ =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ → -1 / 4 < w₂.1 2 := by
  intro hEq
  have hmem : (w₁, w₂) ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : (w₁, w₂) ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gPos_set_empty_cross_FAB3 hDisjX k₁ k₂ hne ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_gNeg_south` clause of the family, from cross-index disjointness.** -/
theorem step3_dual_gNeg_south_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2) :
    (N k₁).toAnnularCInfFramedSphere.core w₁ =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ →
      w₂.1 2 < 1 / 4 := by
  intro hEq
  have hmem : (w₁, w₂) ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : (w₁, w₂) ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gNeg_set_empty_cross_FAB3 hDisjX k₁ k₂ hne ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_gPos_fin` clause of the family, from cross-index disjointness.** -/
theorem step3_dual_gPos_fin_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) :
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite := by
  rw [step3_dual_gPos_set_empty_cross_FAB3 hDisjX k₁ k₂ hne]
  exact Set.finite_empty

/-- **The `dual_gNeg_fin` clause of the family, from cross-index disjointness.** -/
theorem step3_dual_gNeg_fin_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) :
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite := by
  rw [step3_dual_gNeg_set_empty_cross_FAB3 hDisjX k₁ k₂ hne]
  exact Set.finite_empty

/-- **The `dual_gPos_tr` clause of the family, from cross-index disjointness.** -/
theorem step3_dual_gPos_tr_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (q : SphereS2 × SphereS2) :
    (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
        (annularSphereLocalCoreMap4D
          ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  intro hEq
  have hmem : q ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gPos_set_empty_cross_FAB3 hDisjX k₁ k₂ hne ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_gNeg_tr` clause of the family, from cross-index disjointness.** -/
theorem step3_dual_gNeg_tr_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (q : SphereS2 × SphereS2) :
    (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
        (annularSphereLocalCoreMap4D
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  intro hEq
  have hmem : q ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gNeg_set_empty_cross_FAB3 hDisjX k₁ k₂ hne ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_g_cancel` clause of the family, from cross-index disjointness.**

This is the exact clause of `SmoothDoubleTubedCliffordNeckFamily` (with the `Fintype` instances
installed from the finiteness hypotheses, as the family does). -/
theorem step3_dual_g_cancel_cross_FAB3
    (hDisjX : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) :
    (let D1 := (N k₁).toAnnularCInfFramedSphere
     let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
     let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
     letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2} :=
       (step3_dual_gPos_fin_cross_FAB3 hDisjX k₁ k₂ hne).fintype
     letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2} :=
       (step3_dual_gNeg_fin_cross_FAB3 hDisjX k₁ k₂ hne).fintype
     (∑ q : {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2},
       manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1.1)
         (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
     (∑ q : {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2},
       manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1.1)
         (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  have hEP : IsEmpty {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (SphereS2 × SphereS2)) :=
      step3_dual_gPos_set_empty_cross_FAB3 hDisjX k₁ k₂ hne ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  have hEN : IsEmpty {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (SphereS2 × SphereS2)) :=
      step3_dual_gNeg_set_empty_cross_FAB3 hDisjX k₁ k₂ hne ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  letI : Fintype {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
      (step3_dual_gPos_fin_cross_FAB3 hDisjX k₁ k₂ hne).fintype
  letI : Fintype {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
      (step3_dual_gNeg_fin_cross_FAB3 hDisjX k₁ k₂ hne).fintype
  letI : IsEmpty {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := hEP
  letI : IsEmpty {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := hEN
  show (∑ q : {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2},
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1.1)
        (annularSphereLocalCoreMap4D
          ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2},
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1.1)
        (annularSphereLocalCoreMap4D
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
  exact zero_add 0

/-! ## Part D: the exact reduction of the cross-index condition to its four parts -/

/-- **The cross-index disjointness follows from the four-part decomposition of the neck core.**

It suffices to prove, for `k₁ ≠ k₂`:

* the `L` core of index `k₁` misses the partner framing of index `k₂`;
* the positive push-off core of index `k₁` misses the partner framing of index `k₂`;
* the negative push-off core of index `k₁` misses the partner framing of index `k₂`;
* the two neck bands of index `k₁` miss the partner framing of index `k₂`.

The first of these is FREE for S3's aligned partner (the `L` framing lies in the closed raw
thick-collar union, the partner framing avoids it); the other three are the exact remaining
geometric obligation of G1/G2. -/
theorem step3_dual_crossIndex_of_parts_FAB3
    (hL : ∀ (k₁ k₂ : χ), Disjoint (Set.range (L k₁).core) (Set.range (G k₂).framing))
    (hP : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
      Disjoint (Set.range ((G k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)).core)
        (Set.range (G k₂).framing))
    (hN : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
      Disjoint (Set.range (((G k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D).core)
        (Set.range (G k₂).framing))
    (h₁ : ∀ (k₁ k₂ : χ), Disjoint (N k₁).core_neckBand₁ (Set.range (G k₂).framing))
    (h₂ : ∀ (k₁ k₂ : χ), Disjoint (N k₁).core_neckBand₂ (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core) (Set.range (G k₂).framing) := by
  intro k₁ k₂ hne
  exact (N k₁).disjoint_core_of_parts (K := Set.range (G k₂).framing)
    (hL := hL k₁ k₂) (hP := hP k₁ k₂ hne) (hN := hN k₁ k₂ hne)
    (h₁ := h₁ k₁ k₂) (h₂ := h₂ k₁ k₂)

end DualCrossIndex

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_neckCore_eq_gPos_core_FAB3
#print axioms Poincare4DModern.Outer.step3_neckCore_eq_L_core_FAB3
#print axioms Poincare4DModern.Outer.step3_neckCore_eq_gNeg_core_FAB3
#print axioms Poincare4DModern.Outer.step3_neckCore_notDisj_partner_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_sameIndex_nonempty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_set_empty_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_set_empty_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_north_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_south_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_fin_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_fin_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_tr_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_tr_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_g_cancel_cross_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_crossIndex_of_parts_FAB3
