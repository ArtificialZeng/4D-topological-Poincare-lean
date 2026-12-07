import Poincare4DModern.Outer.BKKPR20_Step3_SelectedA7RawNecks5D
import Poincare4DModern.Outer.BKKPR20_Step3_PartnerDualClearance5D
import Poincare4DModern.Outer.BKKPR20_Step3_A6_PartnerAndCharts5D

/-!
# Swarm Adversarial Audit — Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`) & `L_g_cancel`

Machine-checked audit of Step 3's frontier residual
`Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D`
(`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) and FAB3's claim that the `L_g_cancel`
clause of `SmoothDoubleTubedCliffordNeckFamily` is an empty sum.

Main compiled results (0 `sorry`, 0 anonymous `instance`, standard axioms
`[propext, Classical.choice, Quot.sound]`):
1. `step3_L_g_cancel_empty_of_alignedPartner`: Independent machine verification (using only
   gated S3 definitions, NO FAB3 imports) that whenever `G` avoids the closed thick-collar
   union (as produced unconditionally by `exists_step3_alignedPartnerDuals`), both `L`-vs-`gPos`
   and `L`-vs-`gNeg` intersection sets are empty, so all 7 `L_g*` clauses (including `L_g_cancel`)
   and `G_disj_bdy` hold for free — **without** forcing `IsEmpty χ`.
2. `step3_A6_nonempty_excess_with_empty_LG_cancel`: On A6's gated `S² × S²` hyperbolic-pair
   model (`χ = Unit`, strictly nonempty!), `Step3PreparedNeckInput5D` is genuinely inhabited AND
   the `L`-vs-`gPos` / `L`-vs-`gNeg` intersection sets are both empty (`L_g_cancel` is `0 + 0 = 0`),
   confirming that `L_g_cancel` being an empty sum is benign geometry, NOT a vacuity defect.
3. `step3_A7_dual_pole_isolated_from_self_and_others`: Proves directly from
   `Step3GeometricDualPackage_A7` (`hit`, `hit_out_sph`, `unique_hit_sph`) that every dual
   hit point `(G.dual i).core (G.pole i)` is automatically free of self-intersections of `G.dual i`
   and disjoint from every other dual `(G.dual j).core` (`j ≠ i`), confirming the cap-isolation
   soundness of `Step3SelectedA7RawNeckProducerResidual5D`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-! ## Section 1: Independent Audit of `L_g_cancel` Empty-Sum Geometry -/

/-- For any `Step3PreparedNeckInput5D` and aligned partner family `G` avoiding the closed
thick-collar union (the exact property exported by `exists_step3_alignedPartnerDuals`),
both `L`-vs-`gPos` and `L`-vs-`gNeg` intersection sets are empty for all `k₁ k₂ : χ`,
discharging `G_disj_bdy`, `L_gPos_zone`, `L_gNeg_zone`, `L_gPos_fin`, `L_gNeg_fin`,
`L_gPos_tr`, `L_gNeg_tr`, and `L_g_cancel` unconditionally (for arbitrary, possibly nonempty `χ`). -/
theorem step3_L_g_cancel_empty_of_alignedPartner
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅} {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (orient : SmoothOrientation4D M)
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (I : Step3PreparedNeckInput5D orient C S_big)
    (G : χ → AnnularCInfFramedSphere M ∅)
    (hG : ∀ k, Disjoint (Set.range (G k).framing)
      (⋃ l : χ, closure (C.φ l '' whitneyModelOuterThickOpen)))
    (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
    (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1) :
    (∀ k l : χ, Disjoint (Set.range (G k).framing) (Set.range (C.b_int l).map)) ∧
    (∀ k₁ k₂ : χ,
      let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
      let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
      {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gP.core q.2} = ∅ ∧
      {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gN.core q.2} = ∅) ∧
    (∀ k₁ k₂ : χ,
      let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
      let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
      ∃ (hfP : {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gP.core q.2}.Finite)
        (hfN : {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gN.core q.2}.Finite),
        letI : Fintype {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gP.core q.2} := hfP.fintype
        letI : Fintype {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gN.core q.2} := hfN.fintype
        (∑ q : {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gP.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (I.L k₁) q.1.1)
            (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
        (∑ q : {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gN.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (I.L k₁) q.1.1)
            (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  have hEmpty : ∀ k₁ k₂ : χ,
      let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
      let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
      {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gP.core q.2} = ∅ ∧
      {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gN.core q.2} = ∅ := by
    intro k₁ k₂
    constructor
    · ext ⟨w₁, w₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hEq
      have hLmem : (I.L k₁).core w₁ ∈ ⋃ l : χ, closure (C.φ l '' whitneyModelOuterThickOpen) :=
        mem_iUnion.mpr ⟨k₁, subset_closure (I.L_sub_thick k₁
          ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)⟩
      have hGmem : (I.L k₁).core w₁ ∈ Set.range (G k₂).framing := by
        rw [hEq]
        exact (G k₂).shiftFrame_range_subset (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
          ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (hG k₂) hGmem hLmem
    · ext ⟨w₁, w₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hEq
      have hLmem : (I.L k₁).core w₁ ∈ ⋃ l : χ, closure (C.φ l '' whitneyModelOuterThickOpen) :=
        mem_iUnion.mpr ⟨k₁, subset_closure (I.L_sub_thick k₁
          ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)⟩
      have hGmem : (I.L k₁).core w₁ ∈ Set.range (G k₂).framing := by
        rw [hEq]
        have h1 : (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ ∈
            Set.range (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).framing :=
          ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing] at h1
        exact (G k₂).shiftFrame_range_subset (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂) h1
      exact Set.disjoint_left.mp (hG k₂) hGmem hLmem
  refine ⟨?_, hEmpty, ?_⟩
  · intro k l
    rw [Set.disjoint_left]
    rintro x hGx ⟨q, rfl⟩
    have hmem : (C.b_int l).map q ∈ ⋃ l' : χ, closure (C.φ l' '' whitneyModelOuterThickOpen) := by
      refine mem_iUnion.mpr ⟨l, subset_closure ?_⟩
      refine ⟨whitneyInnerParam q.1,
        whitneyModelOuterCollar_subset_outerThickOpen'
          (whitneyInnerParam_mem_outerCollar_of_attaching q), rfl⟩
    exact Set.disjoint_left.mp (hG k) hGx hmem
  · intro k₁ k₂
    have hP : {q : SphereS2 × SphereS2 |
        (I.L k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅ :=
      (hEmpty k₁ k₂).1
    have hN : {q : SphereS2 × SphereS2 |
        (I.L k₁).core q.1 =
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅ :=
      (hEmpty k₁ k₂).2
    have hfP : {q : SphereS2 × SphereS2 |
        (I.L k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite := by
      rw [hP]; exact Set.finite_empty
    have hfN : {q : SphereS2 × SphereS2 |
        (I.L k₁).core q.1 =
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite := by
      rw [hN]; exact Set.finite_empty
    refine ⟨hfP, hfN, ?_⟩
    have hEmptyP : ∀ q : {q : SphereS2 × SphereS2 |
        (I.L k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2},
        False := fun q => Set.notMem_empty q.1 (hP ▸ q.2)
    have hEmptyN : ∀ q : {q : SphereS2 × SphereS2 |
        (I.L k₁).core q.1 =
          (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2},
        False := fun q => Set.notMem_empty q.1 (hN ▸ q.2)
    rw [Finset.sum_eq_zero (fun q _ => (hEmptyP q).elim),
      Finset.sum_eq_zero (fun q _ => (hEmptyN q).elim), add_zero]

/-! ## Section 2: Non-Vacuity Check on A6's `S² × S²` Hyperbolic-Pair Model -/

section A6NonVacuityCheck

private local instance instChartedSpaceS2xS2_SwarmStep3 :
    ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
private local instance instIsManifoldS2xS2_SwarmStep3 :
    IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7

/-- **Non-Vacuity Verification of `L_g_cancel` Empty Sum**:
On A6's concrete `S² × S²` hyperbolic-pair model (`χ = Unit`, strictly nonempty!),
`Step3PreparedNeckInput5D` is genuinely inhabited AND `L` is disjoint from BOTH parallel
pushoffs `gPos` and `gNeg` of the partner sphere `G_of_delta_A6`, confirming that `L_g_cancel`
being an empty sum (`0 + 0 = 0`) is NOT a vacuity defect. -/
theorem step3_A6_nonempty_excess_with_empty_LG_cancel :
    Nonempty Unit ∧
    ∃ (I : Step3PreparedNeckInput5D orientS2xS2_A6 collar_A6 S_big_A6)
      (G : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅)
      (hr₀ : (0 : ℝ) < 1 / 4)
      (hb₁ : ‖v1_A6‖ + 1 / 4 ≤ 1)
      (hb₂ : ‖v2_A6‖ + 1 / 4 ≤ 1),
      ∀ k₁ k₂ : Unit,
        let gP := (G k₂).shiftFrame v1_A6 (1 / 4) hr₀ hb₁
        let gN := ((G k₂).shiftFrame v2_A6 (1 / 4) hr₀ hb₂).reverseOrientZ4D
        {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gP.core q.2} = ∅ ∧
        {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 = gN.core q.2} = ∅ := by
  have hδ : (0 : ℝ) < 1 / 4 := by norm_num
  have hr₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hr₀_le : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hv1 : ‖v1_A6‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v1_A6]
  have hv2 : ‖v2_A6‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v2_A6]
  have hb₁ : ‖v1_A6‖ + 1 / 4 ≤ 1 := by linarith
  have hb₂ : ‖v2_A6‖ + 1 / 4 ≤ 1 := by linarith
  refine ⟨⟨()⟩, mkPreparedInput_A6 hδ hr₀ hr₀_le, fun _ => G_of_delta_A6 hδ, hr₀, hb₁, hb₂, ?_⟩
  intro k₁ k₂
  constructor
  · ext ⟨w₁, w₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hEq
    have hmem : ((G_of_delta_A6 hδ).shiftFrame v1_A6 (1 / 4) hr₀ hb₁).core w₂ ∈
        Set.range (G_of_delta_A6 hδ).framing :=
      (G_of_delta_A6 hδ).shiftFrame_range_subset v1_A6 (1 / 4) hr₀ hb₁
        ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    rcases hmem with ⟨⟨w', v'⟩, hG⟩
    exact G_of_delta_A6_disj_L hδ hr₀ hr₀_le w₁ w' v' (hEq.trans hG.symm)
  · ext ⟨w₁, w₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hEq
    have h1 : (((G_of_delta_A6 hδ).shiftFrame v2_A6 (1 / 4) hr₀ hb₂).reverseOrientZ4D).core w₂ ∈
        Set.range (((G_of_delta_A6 hδ).shiftFrame v2_A6 (1 / 4) hr₀ hb₂).reverseOrientZ4D).framing :=
      ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing] at h1
    have hmem := (G_of_delta_A6 hδ).shiftFrame_range_subset v2_A6 (1 / 4) hr₀ hb₂ h1
    rcases hmem with ⟨⟨w', v'⟩, hG⟩
    exact G_of_delta_A6_disj_L hδ hr₀ hr₀_le w₁ w' v' (hEq.trans hG.symm)

end A6NonVacuityCheck

/-! ## Section 3: Automatic Pole Isolation of `Step3GeometricDualPackage_A7` -/

/-- In any `Step3GeometricDualPackage_A7`, the unique hit point `(G.dual i).core (G.pole i)` is
automatically free of self-intersections of `G.dual i` AND disjoint from every other dual
`(G.dual j).core` (`j ≠ i`). Together with `dual_framing_lf`, this confirms that Möbius-shrinking
the excised cap around `G.pole i` isolates the excised zone from all self- and mutual
intersections of dual spheres in `Step3SelectedA7RawNeckProducerResidual5D`. -/
theorem step3_A7_dual_pole_isolated_from_self_and_others
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (G : Step3GeometricDualPackage_A7 belt att)
    (i : ι ⊕ κ) :
    (∀ x : SphereS2, (G.dual i).core x = (G.dual i).core (G.pole i) → x = G.pole i) ∧
    (∀ j : ι ⊕ κ, j ≠ i → ∀ x : SphereS2, (G.dual j).core x ≠ (G.dual i).core (G.pole i)) := by
  have hhit_in_union : (G.dual i).core (G.pole i) ∈
      ⋃ k : ι ⊕ κ, Set.range (SmoothOuterCollarSystem.sph belt att k).core := by
    rw [← G.hit i]
    exact mem_iUnion.mpr ⟨i, ⟨G.s_dual i, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    exact G.unique_hit_sph i x (hx.symm ▸ hhit_in_union)
  · intro j hne x hx
    have hxp : x = G.pole j := G.unique_hit_sph j x (hx.symm ▸ hhit_in_union)
    subst hxp
    rw [← G.hit j, ← G.hit i] at hx
    exact G.hit_out_sph i (mem_iUnion₂.mpr ⟨j, hne, ⟨G.s_dual j, hx⟩⟩)

#print axioms Poincare4DModern.Final.step3_L_g_cancel_empty_of_alignedPartner
#print axioms Poincare4DModern.Final.step3_A6_nonempty_excess_with_empty_LG_cancel
#print axioms Poincare4DModern.Final.step3_A7_dual_pole_isolated_from_self_and_others

end Poincare4DModern.Final
