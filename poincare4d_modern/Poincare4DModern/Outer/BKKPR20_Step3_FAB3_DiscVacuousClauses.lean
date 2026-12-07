import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_LGCancelEmpty
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeFamily5D

/-! **Lane FAB3, part 5: the emptiness of the DISC-vs-partner intersection sets makes SEVEN MORE
clauses of `SmoothDoubleTubedCliffordNeckFamily` vacuous.**

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
states, besides the `L_g*` clauses, the seven clauses

```
disc_gPos_north : ∀ k₁ k₂ (u : ClosedD2) (w : SphereS2),
  (discCInf k₁).core u = gP.core w → -1 / 4 < w.1 2
disc_gNeg_south : … → w.1 2 < 1 / 4
disc_gPos_fin    : ∀ k₁ k₂, {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2}.Finite
disc_gNeg_fin    : … (for gN)
disc_gPos_tr     : … → manifoldTransverseSign4D … ≠ 0
disc_gNeg_tr     : … → manifoldTransverseSign4D … ≠ 0
disc_g_cancel    : (∑ q : {q | disc.core q.1 = gP.core q.2}, …) + (∑ q : {q | disc.core q.1 = gN.core q.2}, …) = 0
```

**All seven are consequences of the emptiness of the two intersection sets**, exactly as the
`L_g*` clauses were in `BKKPR20_Step3_FAB3_LGVacuousClauses.lean`.

On the A6 concrete model (`BKKPR20_Step3_A6_PartnerAndCharts5D.lean`) the partner `G_of_delta_A6`
IS disjoint from the Whitney disc core (`G_of_delta_A6_disj_disc`), so these clauses are genuinely
empty there. On the general `L`-side geometry the partner's framing is disjoint from the CLOSED
raw thick-collar union while the *outer* part of the disc core lies inside it — but the disc core
has an inner HOLE (the part with `‖u‖ ≤ 63/64`), and the partner may meet it there. This file is
therefore stated for an ARBITRARY partner with the explicit disjointness hypothesis, so it applies
verbatim wherever that hypothesis is available and is otherwise vacuous by the hypothesis itself.

This file compiles that consequence generically; it does not assert the hypothesis for any
particular partner. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: generic vacuity of the DISC-vs-partner zone / finiteness / transversality /
cancellation clauses -/

section DiscVacuous

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
  {belt : ι₁ → AnnularCInfFramedSphere M ∅}
  {att : ι₂ → AnnularCInfFramedSphere M ∅} {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
  {pairX : χ → ι₁} {pairY : χ → ι₂}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
    ι₁ ι₂ χ belt att perm p pairX pairY)
  (orient : SmoothOrientation4D M)
  (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
  (G : χ → AnnularCInfFramedSphere M ∅)
  (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
  (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1)

/-- The core of the prepared Whitney disc is a point of its own core range. -/
lemma step3_disc_core_mem_coreRange_FAB3 (k : χ) (u : ClosedD2) :
    (discCInf k).core u ∈ Set.range (discCInf k).core :=
  ⟨u, rfl⟩

/-- **The DISC-vs-`gPos` intersection set is EMPTY** whenever the disc core range is disjoint
from the partner framing range. -/
lemma step3_disc_gPos_set_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ),
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅ := by
  intro k₁ k₂
  ext q
  constructor
  · intro hq
    exfalso
    have hGmem : ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2
        ∈ Set.range (G k₂).framing :=
      step3_pushoff_core_mem_framing_FAB3 (G k₂) (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂) q.2
    have hdmem : (discCInf k₁).core q.1 ∈ Set.range (discCInf k₁).core :=
      step3_disc_core_mem_coreRange_FAB3 C discCInf k₁ q.1
    have hGmem' : (discCInf k₁).core q.1 ∈ Set.range (G k₂).framing := by
      rw [hq]
      exact hGmem
    exact Set.disjoint_left.mp (hDisj k₁ k₂) hdmem hGmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The DISC-vs-`gNeg` intersection set is EMPTY** whenever the disc core range is disjoint
from the partner framing range. -/
lemma step3_disc_gNeg_set_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ),
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅ := by
  intro k₁ k₂
  ext q
  constructor
  · intro hq
    exfalso
    have hGmem : (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2
        ∈ Set.range (G k₂).framing :=
      step3_reversePushoff_core_mem_framing_FAB3 (G k₂) (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂) q.2
    have hdmem : (discCInf k₁).core q.1 ∈ Set.range (discCInf k₁).core :=
      step3_disc_core_mem_coreRange_FAB3 C discCInf k₁ q.1
    have hGmem' : (discCInf k₁).core q.1 ∈ Set.range (G k₂).framing := by
      rw [hq]
      exact hGmem
    exact Set.disjoint_left.mp (hDisj k₁ k₂) hdmem hGmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The `disc_gPos_north` clause is vacuous when the intersection set is empty.** -/
theorem step3_disc_gPos_north_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2),
      (discCInf k₁).core u =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w → -1 / 4 < w.1 2 := by
  intro k₁ k₂ u w hEq
  have hmem : (u, w) ∈
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : (u, w) ∈ (∅ : Set (ClosedD2 × SphereS2)) :=
    step3_disc_gPos_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₁:=v₁) (r₀:=r₀)
      (hr₀:=hr₀) (hb₁:=hb₁) (hDisj:=hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `disc_gNeg_south` clause is vacuous when the intersection set is empty.** -/
theorem step3_disc_gNeg_south_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2),
      (discCInf k₁).core u =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w →
        w.1 2 < 1 / 4 := by
  intro k₁ k₂ u w hEq
  have hmem : (u, w) ∈
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : (u, w) ∈ (∅ : Set (ClosedD2 × SphereS2)) :=
    step3_disc_gNeg_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₂:=v₂) (r₀:=r₀)
      (hr₀:=hr₀) (hb₂:=hb₂) (hDisj:=hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `disc_gPos_fin` clause holds when the intersection set is empty.** -/
theorem step3_disc_gPos_fin_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ),
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite := by
  intro k₁ k₂
  rw [step3_disc_gPos_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₁:=v₁) (r₀:=r₀)
      (hr₀:=hr₀) (hb₁:=hb₁) (hDisj:=hDisj) k₁ k₂]
  exact Set.finite_empty

/-- **The `disc_gNeg_fin` clause holds when the intersection set is empty.** -/
theorem step3_disc_gNeg_fin_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ),
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite := by
  intro k₁ k₂
  rw [step3_disc_gNeg_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₂:=v₂) (r₀:=r₀)
      (hr₀:=hr₀) (hb₂:=hb₂) (hDisj:=hDisj) k₁ k₂]
  exact Set.finite_empty

/-- **The `disc_gPos_tr` clause is vacuous when the intersection set is empty.** -/
theorem step3_disc_gPos_tr_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (q : ClosedD2 × SphereS2),
      (discCInf k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
          (annularSphereLocalCoreMap4D
            ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
          q.1.1 (sphereLocalCoord4D q.2) ≠ 0 := by
  intro k₁ k₂ q hEq
  have hmem : q ∈
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (ClosedD2 × SphereS2)) :=
    step3_disc_gPos_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₁:=v₁) (r₀:=r₀)
      (hr₀:=hr₀) (hb₁:=hb₁) (hDisj:=hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `disc_gNeg_tr` clause is vacuous when the intersection set is empty.** -/
theorem step3_disc_gNeg_tr_of_empty_FAB3
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing)) :
    ∀ (k₁ k₂ : χ) (q : ClosedD2 × SphereS2),
      (discCInf k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
          (annularSphereLocalCoreMap4D
            (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
          q.1.1 (sphereLocalCoord4D q.2) ≠ 0 := by
  intro k₁ k₂ q hEq
  have hmem : q ∈
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_ofPred_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (ClosedD2 × SphereS2)) :=
    step3_disc_gNeg_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₂:=v₂) (r₀:=r₀)
      (hr₀:=hr₀) (hb₂:=hb₂) (hDisj:=hDisj) k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `disc_g_cancel` clause of `SmoothDoubleTubedCliffordNeckFamily` holds whenever both
DISC-vs-partner intersection sets are empty.** The `Fintype` instances are installed exactly as
the family clause installs them, from the finiteness hypotheses `hfinP` and `hfinN`. -/
theorem step3_disc_g_cancel_of_empty_FAB3
    (hfinP : ∀ k₁ k₂ : χ,
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite)
    (hfinN : ∀ k₁ k₂ : χ,
      {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite)
    (hDisj : ∀ k₁ k₂ : χ,
      Disjoint (Set.range (discCInf k₁).core) (Set.range (G k₂).framing))
    (k₁ k₂ : χ) :
    (let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
     let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
     letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2} :=
       (hfinP k₁ k₂).fintype
     letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2} :=
       (hfinN k₁ k₂).fintype
     (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2},
       manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
         (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
     (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2},
       manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
         (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) := by
  have hEP : IsEmpty {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (ClosedD2 × SphereS2)) :=
      step3_disc_gPos_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₁:=v₁) (r₀:=r₀)
      (hr₀:=hr₀) (hb₁:=hb₁) (hDisj:=hDisj) k₁ k₂ ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  have hEN : IsEmpty {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (ClosedD2 × SphereS2)) :=
      step3_disc_gNeg_set_empty_FAB3 (C:=C) (discCInf:=discCInf) (G:=G) (v₂:=v₂) (r₀:=r₀)
      (hr₀:=hr₀) (hb₂:=hb₂) (hDisj:=hDisj) k₁ k₂ ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := (hfinP k₁ k₂).fintype
  letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
      (hfinN k₁ k₂).fintype
  letI : IsEmpty {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := hEP
  letI : IsEmpty {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := hEN
  show (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D
          ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.1.2)
        q.1.1.1 (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.1.2)
        q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
  exact zero_add 0

end DiscVacuous

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_disc_gPos_set_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gNeg_set_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gPos_north_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gNeg_south_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gPos_fin_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gNeg_fin_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gPos_tr_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_gNeg_tr_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_disc_g_cancel_of_empty_FAB3
