import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_EmptySumAlgebra
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeFamily5D

/-! **Lane FAB3, part 7: the emptiness of the NECK-vs-partner intersection sets makes the
`dual_g*` clauses of `SmoothDoubleTubedCliffordNeckFamily` vacuous.**

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
states, besides the `L_g*` and `disc_g*` clauses, the six `dual_g*` clauses

```
dual_gPos_north : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ w₁ w₂,
  (N k₁).toAnnularCInfFramedSphere.core w₁ = gP.core w₂ → -1 / 4 < w₂.1 2
dual_gNeg_south : … → w₂.1 2 < 1 / 4
dual_gPos_fin    : {q : SphereS2 × SphereS2 | (N k₁).toAnnular.core q.1 = gP.core q.2}.Finite
dual_gNeg_fin    : … (for gN)
dual_gPos_tr     : … manifoldTransverseSign4D … ≠ 0
dual_gNeg_tr     : … manifoldTransverseSign4D … ≠ 0
```

together with `dual_g_cancel` (the signed sum over those two intersection sets), plus the two
avoidance clauses `dual_avoid_neck₁/₂` and the zone clause `dual_L_mid`.

**All of them are consequences of the emptiness of the corresponding intersection sets**, exactly
as the `L_g*` clauses were in `BKKPR20_Step3_FAB3_LGVacuousClauses.lean` and the `disc_g*` clauses
were in `BKKPR20_Step3_FAB3_DiscVacuousClauses.lean`.

The empty-sum algebra is the same machinery as in file #3 (`step3_L_g_cancel_of_empty_FAB3`), but
the index set is now `{q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
gP.core q.2}` — the *neck* core against the *partner* push-off, i.e. the `dual` counterpart of the
`disc` counterpart of file #5.

The hypothesis used here is the natural one:

```
hDisj : ∀ k₁ k₂ : χ,
  Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core) (Set.range (G k₂).framing)
```

i.e. the *core* of the neck sphere of index `k₁` never meets the *framing* of the partner sphere
of index `k₂`. Since a partner push-off's core lies in the partner's framing range
(`step3_pushoff_core_mem_framing_FAB3`), this hypothesis makes both `dual_g*` intersection sets
empty, and hence all six `dual_g*` clauses and `dual_g_cancel` vacuous.

This file compiles that consequence generically; it does not assert the hypothesis for any
particular partner. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: generic vacuity of the DUAL(neck)-vs-partner zone / finiteness /
transversality / cancellation clauses -/

section DualVacuous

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

/-- **The core of any annular framed sphere is a point of its own core range.** -/
lemma step3_annular_core_mem_coreRange_FAB3 {K : Set M}
    {D : AnnularCInfFramedSphere M K} (w : SphereS2) :
    D.core w ∈ Set.range D.core :=
  ⟨w, rfl⟩

/-- **The NECK-vs-`gPos` intersection set is EMPTY** whenever the neck core range is disjoint
from the partner framing range. -/
lemma step3_dual_gPos_set_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ),
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅ := by
  intro k₁ k₂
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
    exact Set.disjoint_left.mp (hDisj k₁ k₂) hNmem hNmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The NECK-vs-`gNeg` intersection set is EMPTY** whenever the neck core range is disjoint
from the partner framing range. -/
lemma step3_dual_gNeg_set_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ),
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅ := by
  intro k₁ k₂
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
    exact Set.disjoint_left.mp (hDisj k₁ k₂) hNmem hNmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The `dual_gPos_north` clause is vacuous when the intersection set is empty.** -/
theorem step3_dual_gPos_north_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2),
      (N k₁).toAnnularCInfFramedSphere.core w₁ =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ → -1 / 4 < w₂.1 2 := by
  intro k₁ k₂ hne w₁ w₂ hEq
  have hmem : (w₁, w₂) ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : (w₁, w₂) ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gPos_set_empty_FAB3 (hDisj := hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_gNeg_south` clause is vacuous when the intersection set is empty.** -/
theorem step3_dual_gNeg_south_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2),
      (N k₁).toAnnularCInfFramedSphere.core w₁ =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ →
        w₂.1 2 < 1 / 4 := by
  intro k₁ k₂ hne w₁ w₂ hEq
  have hmem : (w₁, w₂) ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : (w₁, w₂) ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gNeg_set_empty_FAB3 (hDisj := hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_gPos_fin` clause holds when the intersection set is empty.** -/
theorem step3_dual_gPos_fin_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂),
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite := by
  intro k₁ k₂ hne
  rw [step3_dual_gPos_set_empty_FAB3 (hDisj := hDisj) k₁ k₂]
  exact Set.finite_empty

/-- **The `dual_gNeg_fin` clause holds when the intersection set is empty.** -/
theorem step3_dual_gNeg_fin_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂),
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite := by
  intro k₁ k₂ hne
  rw [step3_dual_gNeg_set_empty_FAB3 (hDisj := hDisj) k₁ k₂]
  exact Set.finite_empty

/-- **The `dual_gPos_tr` clause is vacuous when the intersection set is empty.** -/
theorem step3_dual_gPos_tr_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (q : SphereS2 × SphereS2),
      (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
        (annularSphereLocalCoreMap4D
          ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  intro k₁ k₂ hne q hEq
  have hmem : q ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gPos_set_empty_FAB3 (hDisj := hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_gNeg_tr` clause is vacuous when the intersection set is empty.** -/
theorem step3_dual_gNeg_tr_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (q : SphereS2 × SphereS2),
      (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
        (annularSphereLocalCoreMap4D
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  intro k₁ k₂ hne q hEq
  have hmem : q ∈
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (SphereS2 × SphereS2)) :=
    step3_dual_gNeg_set_empty_FAB3 (hDisj := hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `dual_g_cancel` clause of `SmoothDoubleTubedCliffordNeckFamily` holds whenever both
NECK-vs-partner intersection sets are empty.** The `Fintype` instances are installed exactly as
the family clause installs them, from the finiteness hypotheses `hfinP` and `hfinN`. -/
theorem step3_dual_g_cancel_of_empty_FAB3
    (hfinP : ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂),
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite)
    (hfinN : ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂),
      {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite)
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (G k₂).framing))
    (k₁ k₂ : χ) (hne : k₁ ≠ k₂) :
    (let D1 := (N k₁).toAnnularCInfFramedSphere
     let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
     let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
     letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2} :=
       (hfinP k₁ k₂ hne).fintype
     letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2} :=
       (hfinN k₁ k₂ hne).fintype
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
      step3_dual_gPos_set_empty_FAB3 (hDisj := hDisj) k₁ k₂ ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  have hEN : IsEmpty {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (SphereS2 × SphereS2)) :=
      step3_dual_gNeg_set_empty_FAB3 (hDisj := hDisj) k₁ k₂ ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  letI : Fintype {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
      (hfinP k₁ k₂ hne).fintype
  letI : Fintype {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
      (hfinN k₁ k₂ hne).fintype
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

/-- **The `dual_L_mid` clause is vacuous when the neck core range is disjoint from the `L` core
range.** -/
theorem step3_dual_L_mid_of_empty_FAB3
    (hDisjL : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core) (Set.range (L k₂).core)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2),
      (N k₁).toAnnularCInfFramedSphere.core w₁ = (L k₂).core w₂ → |w₂.1 2| < 3 / 4 := by
  intro k₁ k₂ hne w₁ w₂ hEq
  have hNmem : (N k₁).toAnnularCInfFramedSphere.core w₁
      ∈ Set.range (N k₁).toAnnularCInfFramedSphere.core :=
    step3_annular_core_mem_coreRange_FAB3 (D := (N k₁).toAnnularCInfFramedSphere) w₁
  have hLmem : (L k₂).core w₂ ∈ Set.range (L k₂).core := ⟨w₂, rfl⟩
  have hNmem' : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈ Set.range (L k₂).core := by
    rw [hEq]
    exact hLmem
  exact False.elim ((Set.disjoint_left.mp (hDisjL k₁ k₂) hNmem hNmem').elim)

/-- **The `dual_avoid_neck₁` / `dual_avoid_neck₂` clauses hold when the neck core ranges are
pairwise disjoint.** -/
theorem step3_dual_avoid_neck_of_disjoint_FAB3
    (hDisjN : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (N k₁).toAnnularCInfFramedSphere.core)
        (Set.range (N k₂).toAnnularCInfFramedSphere.core)) :
    ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2),
      (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂ := by
  intro k₁ k₂ hne w₁ w₂ hEq
  have h₁ : (N k₁).toAnnularCInfFramedSphere.core w₁
      ∈ Set.range (N k₁).toAnnularCInfFramedSphere.core :=
    step3_annular_core_mem_coreRange_FAB3 (D := (N k₁).toAnnularCInfFramedSphere) w₁
  have h₂ : (N k₂).toAnnularCInfFramedSphere.core w₂
      ∈ Set.range (N k₂).toAnnularCInfFramedSphere.core :=
    step3_annular_core_mem_coreRange_FAB3 (D := (N k₂).toAnnularCInfFramedSphere) w₂
  have h₁' : (N k₁).toAnnularCInfFramedSphere.core w₁
      ∈ Set.range (N k₂).toAnnularCInfFramedSphere.core := by
    rw [hEq]
    exact h₂
  exact False.elim ((Set.disjoint_left.mp (hDisjN k₁ k₂ hne) h₁ h₁').elim)

end DualVacuous

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_annular_core_mem_coreRange_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_set_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_set_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_north_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_south_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_fin_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_fin_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gPos_tr_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_gNeg_tr_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_g_cancel_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_L_mid_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_dual_avoid_neck_of_disjoint_FAB3
