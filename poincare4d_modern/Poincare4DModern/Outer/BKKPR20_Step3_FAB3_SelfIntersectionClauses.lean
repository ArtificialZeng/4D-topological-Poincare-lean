import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_EmptySumAlgebra

/-! **Lane FAB3, part 6: the partner's framing injectivity makes the SELF-INTERSECTION clauses of
`SmoothDoubleTubedCliffordNeckFamily` vacuous.**

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
states, besides the `L_g*` and `disc_g*` clauses, the ten clauses

```
hPP_zone : ∀ k (w₁ w₂ : SphereS2), w₁ ≠ w₂ → gP.core w₁ = gP.core w₂ → -1/4 < w₁.1 2 ∧ -1/4 < w₂.1 2
hNN_zone : … (gN)
hPN_zone : ∀ k (wP wN : SphereS2), gP.core wP = gN.core wN → -1/4 < wP.1 2 ∧ wN.1 2 < 1/4
hfin_PP : ∀ k, {q | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2}.Finite
hfin_NN : … (gN)
hfin_PN : ∀ k, {q | gP.core q.1 = gN.core q.2}.Finite
htr_PP / htr_NN / htr_PN : … transversality
hsum_G   : (∑ over PP) + (∑ over NN) + 2 * (∑ over PN) = 0
```

**All ten are consequences of the partner's framing being INJECTIVE**, because the core of a
pushoff is the *parallel pushoff* of the partner (compiled lemma
`AnnularCInfFramedSphere.shiftFrame_core_eq_parallelPushoff`), and the parallel pushoff at a
*fixed* normal offset takes distinct points of the partner to distinct points of the framing.
Hence:

* `hPP_zone` and `hNN_zone` are vacuous: `gP.core w₁ = gP.core w₂` with `w₁ ≠ w₂` is impossible.
* `htr_PP`, `htr_NN` are vacuous for the same reason.
* `hfin_PP`, `hfin_NN` hold because the corresponding sets are EMPTY.
* `hPN_zone`, `htr_PN`, `hfin_PN`, `hsum_G` need the *positive* and *negative* pushoffs to be
  disjoint, which holds when the two normal offsets `v₁ k` and `v₂ k` are separated by more than
  the pushoff radius `r₀ k` (compiled lemma `AnnularCInfFramedSphere.shiftFrame_disjoint_of_sep`,
  which yields disjoint FRAMING ranges; the cores are subsets of those ranges).

This file compiles the generic implication "the framing is injective and the two pushoff framings
are disjoint ⇒ the ten clauses hold". -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: the core of a pushoff is a fixed parallel push-off of the partner -/

/-- **The core of the pushoff at the fixed normal offset `v₀` is the partner's parallel push-off
at `v₀`.** -/
lemma step3_pushoff_core_eq_framing_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1)
    (w : SphereS2) :
    (G.shiftFrame v₀ r₀ hr₀ hball).core w =
      G.framing (w, ⟨v₀, mem_closedBall_zero_iff.mpr (by linarith [hball, hr₀])⟩) := by
  rw [AnnularCInfFramedSphere.shiftFrame_core_eq_parallelPushoff G v₀ r₀ hr₀ hball]
  rfl

/-- **The core of the positive pushoff is injective** when the partner framing is injective. -/
lemma step3_pushoff_core_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Function.Injective ((G.shiftFrame v₀ r₀ hr₀ hball).core) := by
  intro w₁ w₂ hEq
  rw [step3_pushoff_core_eq_framing_FAB3 G v₀ r₀ hr₀ hball w₁] at hEq
  rw [step3_pushoff_core_eq_framing_FAB3 G v₀ r₀ hr₀ hball w₂] at hEq
  have h2 := hGinj hEq
  exact congrArg Prod.fst h2

/-- **The core of the negative (orientation-reversed) pushoff is injective** when the partner
framing is injective. -/
lemma step3_reversePushoff_core_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Function.Injective (((G.shiftFrame v₀ r₀ hr₀ hball).reverseOrientZ4D).core) := by
  intro w₁ w₂ hEq
  have hEq' : (G.shiftFrame v₀ r₀ hr₀ hball).core (reflectZSphereS2 w₁) =
      (G.shiftFrame v₀ r₀ hr₀ hball).core (reflectZSphereS2 w₂) := by
    simpa only [AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq
  have hc : reflectZSphereS2 w₁ = reflectZSphereS2 w₂ :=
    step3_pushoff_core_injective_FAB3 G hGinj v₀ r₀ hr₀ hball hEq'
  exact reflectZSphereS2.injective hc

/-! ## Section 2: the two pushoff cores are disjoint when the offsets are separated -/

/-- **The two pushoff FRAMING ranges are disjoint** when the normal offsets are separated by more
than the pushoff radius. -/
lemma step3_pushoff_framing_disjoint_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖) :
    Disjoint (Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).framing)
      (Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).framing) :=
  AnnularCInfFramedSphere.shiftFrame_disjoint_of_sep G hGinj (v₁ := v₁) (v₂ := v₂)
    (r₁ := r₀) (r₂ := r₀) hr₀ hr₀ hb₁ hb₂ hsep

/-- **The positive and negative pushoff CORES take different values.** This is the key
geometric fact behind the `PN` clauses: the two push-off framings are disjoint, so no point of
the positive core can coincide with a point of the negative core. -/
lemma step3_pushoff_core_ne_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖)
    (wP wN : SphereS2) :
    (G.shiftFrame v₁ r₀ hr₀ hb₁).core wP ≠
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core wN := by
  intro hEq
  have hcore : (G.shiftFrame v₁ r₀ hr₀ hb₁).core wP ∈
      Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).framing :=
    ⟨(wP, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hcore' : ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core wN ∈
      Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).framing := by
    rw [AnnularCInfFramedSphere.reverseOrientZ4D_core]
    exact ⟨(reflectZSphereS2 wN, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hdfr : Disjoint
      (Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).framing)
      (Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).framing) :=
    step3_pushoff_framing_disjoint_FAB3 G hGinj v₁ v₂ r₀ hr₀ hb₁ hb₂ hsep
  exact (Set.disjoint_left.mp hdfr) hcore (hEq ▸ hcore')

/-- **The positive and negative pushoff CORES are disjoint** when the two normal offsets are
separated by more than the pushoff radius. -/
lemma step3_pushoff_core_disjoint_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖) :
    Disjoint (Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).core)
      (Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core) := by
  rw [Set.disjoint_left]
  intro p hp hn
  obtain ⟨wP, h1⟩ := hp
  obtain ⟨wN, h2⟩ := hn
  exact (step3_pushoff_core_ne_FAB3 G hGinj v₁ v₂ r₀ hr₀ hb₁ hb₂ hsep wP wN
    (h1.trans h2.symm)).elim

/-! ## Section 3: the ten self-intersection clauses -/

/-- **The `hPP_zone` clause is vacuous: the positive pushoff core is injective.** -/
theorem step3_hPP_zone_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₁ : ‖v₁‖ + r₀ ≤ 1)
    (w₁ w₂ : SphereS2) (hw : w₁ ≠ w₂)
    (hEq : (G.shiftFrame v₁ r₀ hr₀ hb₁).core w₁ =
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core w₂) :
    -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2 := by
  have hc : w₁ = w₂ :=
    step3_pushoff_core_injective_FAB3 G hGinj v₁ r₀ hr₀ hb₁ hEq
  exact False.elim (hw hc)

/-- **The `hNN_zone` clause is vacuous: the negative pushoff core is injective.** -/
theorem step3_hNN_zone_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₂ : ‖v₂‖ + r₀ ≤ 1)
    (w₁ w₂ : SphereS2) (hw : w₁ ≠ w₂)
    (hEq : ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core w₁ =
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core w₂) :
    w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4 := by
  have hc : w₁ = w₂ :=
    step3_reversePushoff_core_injective_FAB3 G hGinj v₂ r₀ hr₀ hb₂ hEq
  exact False.elim (hw hc)

/-- **The `hPN_zone` clause is vacuous: the two pushoff cores are disjoint.** -/
theorem step3_hPN_zone_of_disjoint_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖)
    (wP wN : SphereS2)
    (hEq : (G.shiftFrame v₁ r₀ hr₀ hb₁).core wP =
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core wN) :
    -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4 := by
  exact False.elim
    (step3_pushoff_core_ne_FAB3 G hGinj v₁ v₂ r₀ hr₀ hb₁ hb₂ hsep wP wN hEq)

/-- **The `hfin_PP` clause holds: the `PP` self-intersection set is EMPTY.** -/
theorem step3_hfin_PP_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₁ : ‖v₁‖ + r₀ ≤ 1) :
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite := by
  have hempty : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      have hc : q.1 = q.2 :=
        step3_pushoff_core_injective_FAB3 G hGinj v₁ r₀ hr₀ hb₁ hq.2
      exact hq.1 hc)
  rw [hempty]
  exact Set.finite_empty

/-- **The `hfin_NN` clause holds: the `NN` self-intersection set is EMPTY.** -/
theorem step3_hfin_NN_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₂ : ‖v₂‖ + r₀ ≤ 1) :
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2}.Finite := by
  have hempty : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      have hc : q.1 = q.2 :=
        step3_reversePushoff_core_injective_FAB3 G hGinj v₂ r₀ hr₀ hb₂ hq.2
      exact hq.1 hc)
  rw [hempty]
  exact Set.finite_empty

/-- **The `hfin_PN` clause holds: the `PN` intersection set is EMPTY.** -/
theorem step3_hfin_PN_of_disjoint_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖) :
    {q : SphereS2 × SphereS2 |
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2}.Finite := by
  have hempty : {q : SphereS2 × SphereS2 |
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      exact (step3_pushoff_core_ne_FAB3 G hGinj v₁ v₂ r₀ hr₀ hb₁ hb₂ hsep q.1 q.2 hq).elim)
  rw [hempty]
  exact Set.finite_empty

/-- **The `htr_PP` clause is vacuous.** -/
theorem step3_htr_PP_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (orient : SmoothOrientation4D M)
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₁ : ‖v₁‖ + r₀ ≤ 1)
    (q : SphereS2 × SphereS2) (hne : q.1 ≠ q.2)
    (hEq : (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2) :
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1)
      (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  have hc : q.1 = q.2 :=
    step3_pushoff_core_injective_FAB3 G hGinj v₁ r₀ hr₀ hb₁ hEq
  exact False.elim (hne hc)

/-- **The `htr_NN` clause is vacuous.** -/
theorem step3_htr_NN_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (orient : SmoothOrientation4D M)
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₂ : ‖v₂‖ + r₀ ≤ 1)
    (q : SphereS2 × SphereS2) (hne : q.1 ≠ q.2)
    (hEq : ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2) :
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1)
      (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  have hc : q.1 = q.2 :=
    step3_reversePushoff_core_injective_FAB3 G hGinj v₂ r₀ hr₀ hb₂ hEq
  exact False.elim (hne hc)

/-- **The `htr_PN` clause is vacuous.** -/
theorem step3_htr_PN_of_disjoint_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (orient : SmoothOrientation4D M)
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖)
    (q : SphereS2 × SphereS2)
    (hEq : (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2) :
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1)
      (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  exact False.elim
    (step3_pushoff_core_ne_FAB3 G hGinj v₁ v₂ r₀ hr₀ hb₁ hb₂ hsep q.1 q.2 hEq)

/-- **The `hsum_G` clause of `SmoothDoubleTubedCliffordNeckFamily` holds** whenever the partner
framing is injective and the two pushoff framings are disjoint. The `Fintype` instances are
installed exactly as the family clause installs them, from the finiteness hypotheses
`hfinPP`, `hfinNN`, `hfinPN`. -/
theorem step3_hsum_G_of_injective_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (orient : SmoothOrientation4D M)
    (G : AnnularCInfFramedSphere M K)
    (hGinj : Function.Injective G.framing)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) (hsep : r₀ + r₀ < ‖v₁ - v₂‖)
    (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
    (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2}.Finite)
    (hfinPN : {q : SphereS2 × SphereS2 |
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2}.Finite) :
    (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := hfinPP.fintype
     letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := hfinNN.fintype
     letI : Fintype {q : SphereS2 × SphereS2 |
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := hfinPN.fintype
     (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
     (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1.1)
          (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
     2 * (∑ q : {q : SphereS2 × SphereS2 |
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.1)
          (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  have hEP : IsEmpty {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := by
    constructor
    intro x
    have hxm : (↑x : SphereS2 × SphereS2) ∈
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
            (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := x.property
    have hx : (x.1.1 ≠ x.1.2 ∧
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core x.1.1 =
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core x.1.2) := Set.mem_ofPred_eq.mp hxm
    have hc : x.1.1 = x.1.2 :=
      step3_pushoff_core_injective_FAB3 G hGinj v₁ r₀ hr₀ hb₁ hx.2
    exact hx.1 hc
  have hEN : IsEmpty {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := by
    constructor
    intro x
    have hxm : (↑x : SphereS2 × SphereS2) ∈
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
            ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := x.property
    have hx : (x.1.1 ≠ x.1.2 ∧
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core x.1.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core x.1.2) := Set.mem_ofPred_eq.mp hxm
    have hc : x.1.1 = x.1.2 :=
      step3_reversePushoff_core_injective_FAB3 G hGinj v₂ r₀ hr₀ hb₂ hx.2
    exact hx.1 hc
  have hEPN : IsEmpty {q : SphereS2 × SphereS2 |
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := by
    constructor
    intro x
    have hxm : (↑x : SphereS2 × SphereS2) ∈
        {q : SphereS2 × SphereS2 |
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
            ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := x.property
    have hx : ((G.shiftFrame v₁ r₀ hr₀ hb₁).core x.1.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core x.1.2) := Set.mem_ofPred_eq.mp hxm
    exact (step3_pushoff_core_ne_FAB3 G hGinj v₁ v₂ r₀ hr₀ hb₁ hb₂ hsep x.1.1 x.1.2 hx).elim
  letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := hfinPP.fintype
  letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := hfinNN.fintype
  letI : Fintype {q : SphereS2 × SphereS2 |
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := hfinPN.fintype
  letI : IsEmpty {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := hEP
  letI : IsEmpty {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := hEN
  letI : IsEmpty {q : SphereS2 × SphereS2 |
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2} := hEPN
  show (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
        ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1.1)
          (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    2 * (∑ q : {q : SphereS2 × SphereS2 |
        (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
          ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.1)
          (annularSphereLocalCoreMap4D ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.univ_eq_empty, Finset.sum_empty]
  ring

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_pushoff_core_eq_framing_FAB3
#print axioms Poincare4DModern.Outer.step3_pushoff_core_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_reversePushoff_core_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_pushoff_framing_disjoint_FAB3
#print axioms Poincare4DModern.Outer.step3_pushoff_core_ne_FAB3
#print axioms Poincare4DModern.Outer.step3_pushoff_core_disjoint_FAB3
#print axioms Poincare4DModern.Outer.step3_hPP_zone_of_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_hNN_zone_of_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_hPN_zone_of_disjoint_FAB3
#print axioms Poincare4DModern.Outer.step3_hfin_PP_of_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_hfin_NN_of_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_hfin_PN_of_disjoint_FAB3
#print axioms Poincare4DModern.Outer.step3_htr_PP_of_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_htr_NN_of_injective_FAB3
#print axioms Poincare4DModern.Outer.step3_htr_PN_of_disjoint_FAB3
#print axioms Poincare4DModern.Outer.step3_hsum_G_of_injective_FAB3
