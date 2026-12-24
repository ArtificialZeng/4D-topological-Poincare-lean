import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_05B_PairTagAndFibers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Swarm V5 Final M3 Part 5: Clause-6 Cancellation & Full 30-Field Closer

Assembles fields #29 (`distinct_pair_fill`) and #30 (`self_pair_fill`) by combining verbatim
Type-UU fillings from `fb.U` with the Type-SU, Type-US, and Type-SS fiber involutions and
upgraded filling discs proved in `05B`, and exports the flagship 30/30 closer theorems:
1. `swarmV5FinalM3_exists_of_repairedFill`: literal `SwarmV5TubedCapsPackage m2.S3'`.
2. `swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired`: literal
   `P1AWhitneyCompletionHyp_v5_canon` modulo only `SwarmV5FinalM2RepairedHyp`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Clause6Closer

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Type-UU sign equality at any unpushed `UU` intersection point `(x, y)`. -/
private lemma uu_sign_eq
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hEq : swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y) :
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap) x.1 y.1 =
    manifoldTransverseSign4D P.orient
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (if b' then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
      x.1 y.1 := by
  have hx_seg := swarmV5FinalM3_U_dp_mem_segSet fb hne hEq
  have hy_seg := swarmV5FinalM3_U_dp_mem_segSet fb hne.symm hEq.symm
  obtain ⟨hxh, hyh⟩ := swarmV5FinalM3_U_inter_lt_half fb hne hEq
  have hEvx := ((S.caps k b).coreMap_outer_ev x (by linarith) (swarmV5FinalM3_cap_eq_U_on_segSet S k b x hx_seg).1).trans
    ((S.ψ_fix_USeg_ev k b x hx_seg).1.fun_comp (discCoreMap4D (swarmV5FinalUDisc fb k b)))
  have hEvy := ((S.caps l b').coreMap_outer_ev y (by linarith) (swarmV5FinalM3_cap_eq_U_on_segSet S l b' y hy_seg).1).trans
    ((S.ψ_fix_USeg_ev l b' y hy_seg).1.fun_comp (discCoreMap4D (swarmV5FinalUDisc fb l b')))
  rw [swarmV5FinalM3_sign_congr_nhds P.orient hEvx hEvy,
      swarmV5FinalUDisc_discCoreMap, swarmV5FinalUDisc_discCoreMap]; rfl

/-- **Field #29 (`distinct_pair_fill`)** from `SwarmV5FinalM3Clause6Setup`. -/
theorem swarmV5FinalM3_distinct_pair_fill
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (hne : (k, b) ≠ (l, b')) :
    ∃ inv : {p : ClosedD2 × ClosedD2 | (S.caps k b).D_cap.core p.1 = (S.caps l b').D_cap.core p.2} →
            {p : ClosedD2 × ClosedD2 | (S.caps k b).D_cap.core p.1 = (S.caps l b').D_cap.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap)
          (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap)
          p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | (S.caps k b).D_cap.core p.1 = (S.caps l b').D_cap.core p.2},
        ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (S.caps k b).D_cap.core (S.caps l b').D_cap.core
            p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  have hne3 : ∀ x y : ClosedD2, (k, b, x) ≠ (l, b', y) := fun _ _ h =>
    hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  obtain ⟨invP, hI, hF, hS, hP⟩ := swarmV5FinalM3_partition_involution
    (swarmV5FinalM3PairTagOf S k l b b') (swarmV5FinalM3PairSgn S k l b b') (SwarmV5FinalM3PairFillProp S k l b b') fun tag => by
    cases tag with
    | uu =>
      let invU := Classical.choose (fb.U.distinct_pair_fill k l b b' hne)
      obtain ⟨hUI, hUF, hUS, hUP⟩ := Classical.choose_spec (fb.U.distinct_pair_fill k l b b' hne)
      let eUU : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .uu} ≃
          {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2} :=
        { toFun := fun q => ⟨q.1.1, by
            have ht := (swarmV5FinalM3_pairTagOf_eq_uu S q.1).mp q.2
            have hEq := q.1.2.2
            rw [(S.caps k b).core_outer q.1.1.1 ht.1, (S.caps l b').core_outer q.1.1.2 ht.2] at hEq
            have hx_s := swarmV5FinalM3_U_dp_mem_segSet fb (hne3 _ _) hEq
            have hy_s := swarmV5FinalM3_U_dp_mem_segSet fb (hne3 _ _).symm hEq.symm
            have hx : (⟨S.ψ k b q.1.1.1.1, S.sd.toCapDodge.maps_closedD2 k b q.1.1.1⟩ : ClosedD2) = q.1.1.1 :=
              Subtype.ext (by
                have hfx : (S.ψ k b).symm (S.ψ k b q.1.1.1.1) = S.ψ k b q.1.1.1.1 :=
                  (S.ψ_fix_USeg_ev k b _ hx_s).2.2
                rw [(S.ψ k b).symm_apply_apply] at hfx; exact hfx.symm)
            have hy : (⟨S.ψ l b' q.1.1.2.1, S.sd.toCapDodge.maps_closedD2 l b' q.1.1.2⟩ : ClosedD2) = q.1.1.2 :=
              Subtype.ext (by
                have hfy : (S.ψ l b').symm (S.ψ l b' q.1.1.2.1) = S.ψ l b' q.1.1.2.1 :=
                  (S.ψ_fix_USeg_ev l b' _ hy_s).2.2
                rw [(S.ψ l b').symm_apply_apply] at hfy; exact hfy.symm)
            change swarmV5FinalUCore fb k b ⟨S.ψ k b q.1.1.1.1, _⟩ =
              swarmV5FinalUCore fb l b' ⟨S.ψ l b' q.1.1.2.1, _⟩ at hEq
            rwa [hx, hy] at hEq⟩
          invFun := fun p =>
            let hxs := swarmV5FinalM3_cap_eq_U_on_segSet S k b p.1.1 (swarmV5FinalM3_U_dp_mem_segSet fb (hne3 _ _) p.2)
            let hys := swarmV5FinalM3_cap_eq_U_on_segSet S l b' p.1.2 (swarmV5FinalM3_U_dp_mem_segSet fb (hne3 _ _).symm p.2.symm)
            ⟨⟨p.1, hne3 _ _, by rw [hxs.2, hys.2]; exact p.2⟩,
             (swarmV5FinalM3_pairTagOf_eq_uu S _).mpr ⟨fun h => (hxs.1 h).le, fun h => (hys.1 h).le⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine swarmV5FinalM3_equiv_involution eUU invU hUI hUF (fun q => swarmV5FinalM3PairSgn S k l b b' q.1)
        (fun q₁ q₂ => SwarmV5FinalM3PairFillProp S k l b b' q₁.1 q₂.1)
        (fun p => by
          change decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap)
              (invU p).1.1.1 (invU p).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap)
              p.1.1.1 p.1.2.1))
          rw [uu_sign_eq S (hne3 _ _) (invU p).2, uu_sign_eq S (hne3 _ _) p.2]; exact hUS p)
        fun p => ?_
      obtain ⟨D, hDb, hDav, hDsm⟩ := hUP p
      refine ⟨D, fun z => ?_, hDav, hDsm⟩
      rw [hDb z]; unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      by_cases hz : (0 : ℝ) ≤ z.1 1
      · simp only [hz, ↓reduceIte]
        refine (swarmV5FinalM3_cap_eq_U_on_segSet S k b (closedD2SegPath p.1.1 (invU p).1.1 (swarmV5FinalBdyParam z)) ?_).2.symm
        left; left
        exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨b', mem_iUnion.mpr ⟨hne, mem_iUnion.mpr ⟨p, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩
      · simp only [hz, ↓reduceIte]
        refine (swarmV5FinalM3_cap_eq_U_on_segSet S l b' (closedD2SegPath p.1.2 (invU p).1.2 (swarmV5FinalBdyParam z)) ?_).2.symm
        left; right
        exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hne, mem_iUnion.mpr ⟨p, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩
    | su h => exact swarmV5FinalM3_fiber_su S k l b b' h
    | us h' => exact swarmV5FinalM3_fiber_us S k l b b' h'
    | ss h₁ h₂ => exact swarmV5FinalM3_fiber_ss S k l b b' h₁ h₂
  let eAll : {p : ClosedD2 × ClosedD2 | (S.caps k b).D_cap.core p.1 = (S.caps l b').D_cap.core p.2} ≃
      SwarmV5FinalM3PairSet S k l b b' :=
    { toFun := fun p => ⟨p.1, hne3 _ _, p.2⟩, invFun := fun p => ⟨p.1, p.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact swarmV5FinalM3_equiv_involution eAll invP hI hF
    (fun p => swarmV5FinalM3PairSgn S k l b b' (eAll p))
    (fun p q => ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (S.caps k b).D_cap.core (S.caps l b').D_cap.core
          p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2 z) ∧
      Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    hS hP

/-- **Field #30 (`self_pair_fill`)** from `SwarmV5FinalM3Clause6Setup`. -/
theorem swarmV5FinalM3_self_pair_fill
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k : fb.B.S3.S.κ) (b : Bool) :
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.caps k b).D_cap.core p.1 = (S.caps k b).D_cap.core p.2} →
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.caps k b).D_cap.core p.1 = (S.caps k b).D_cap.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps k b).D_cap)
          (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps k b).D_cap)
          p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (S.caps k b).D_cap.core (S.caps k b).D_cap.core
            p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  have hne_iff : ∀ x y : ClosedD2, (k, b, x) ≠ (k, b, y) ↔ x ≠ y := fun _ _ =>
    ⟨fun h hxy => h (by rw [hxy]), fun h h3 => h (congrArg (fun t => t.2.2) h3)⟩
  obtain ⟨invP, hI, hF, hS, hP⟩ := swarmV5FinalM3_partition_involution
    (swarmV5FinalM3PairTagOf S k k b b) (swarmV5FinalM3PairSgn S k k b b) (SwarmV5FinalM3PairFillProp S k k b b) fun tag => by
    cases tag with
    | uu =>
      let invU := Classical.choose (fb.U.self_pair_fill k b)
      obtain ⟨hUI, hUF, hUS, hUP⟩ := Classical.choose_spec (fb.U.self_pair_fill k b)
      let eUU : {p : SwarmV5FinalM3PairSet S k k b b // swarmV5FinalM3PairTagOf S k k b b p = .uu} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} :=
        { toFun := fun q => ⟨q.1.1, (hne_iff _ _).mp q.1.2.1, by
            have ht := (swarmV5FinalM3_pairTagOf_eq_uu S q.1).mp q.2
            have hEq := q.1.2.2
            rw [(S.caps k b).core_outer q.1.1.1 ht.1, (S.caps k b).core_outer q.1.1.2 ht.2] at hEq
            have hneψ : (k, b, (⟨S.ψ k b q.1.1.1.1, S.sd.toCapDodge.maps_closedD2 k b q.1.1.1⟩ : ClosedD2)) ≠
                (k, b, ⟨S.ψ k b q.1.1.2.1, S.sd.toCapDodge.maps_closedD2 k b q.1.1.2⟩) :=
              (hne_iff _ _).mpr fun h => ((hne_iff _ _).mp q.1.2.1)
                (Subtype.ext ((S.ψ k b).injective (congrArg Subtype.val h)))
            have hx_s := swarmV5FinalM3_U_dp_mem_segSet fb hneψ hEq
            have hy_s := swarmV5FinalM3_U_dp_mem_segSet fb hneψ.symm hEq.symm
            have hx : (⟨S.ψ k b q.1.1.1.1, S.sd.toCapDodge.maps_closedD2 k b q.1.1.1⟩ : ClosedD2) = q.1.1.1 :=
              Subtype.ext (by
                have hfx : (S.ψ k b).symm (S.ψ k b q.1.1.1.1) = S.ψ k b q.1.1.1.1 :=
                  (S.ψ_fix_USeg_ev k b _ hx_s).2.2
                rw [(S.ψ k b).symm_apply_apply] at hfx; exact hfx.symm)
            have hy : (⟨S.ψ k b q.1.1.2.1, S.sd.toCapDodge.maps_closedD2 k b q.1.1.2⟩ : ClosedD2) = q.1.1.2 :=
              Subtype.ext (by
                have hfy : (S.ψ k b).symm (S.ψ k b q.1.1.2.1) = S.ψ k b q.1.1.2.1 :=
                  (S.ψ_fix_USeg_ev k b _ hy_s).2.2
                rw [(S.ψ k b).symm_apply_apply] at hfy; exact hfy.symm)
            change swarmV5FinalUCore fb k b ⟨S.ψ k b q.1.1.1.1, _⟩ =
              swarmV5FinalUCore fb k b ⟨S.ψ k b q.1.1.2.1, _⟩ at hEq
            rwa [hx, hy] at hEq⟩
          invFun := fun p =>
            let hne3 := (hne_iff _ _).mpr p.2.1
            let hxs := swarmV5FinalM3_cap_eq_U_on_segSet S k b p.1.1 (swarmV5FinalM3_U_dp_mem_segSet fb hne3 p.2.2)
            let hys := swarmV5FinalM3_cap_eq_U_on_segSet S k b p.1.2 (swarmV5FinalM3_U_dp_mem_segSet fb hne3.symm p.2.2.symm)
            ⟨⟨p.1, hne3, by rw [hxs.2, hys.2]; exact p.2.2⟩,
             (swarmV5FinalM3_pairTagOf_eq_uu S _).mpr ⟨fun h => (hxs.1 h).le, fun h => (hys.1 h).le⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine swarmV5FinalM3_equiv_involution eUU invU hUI hUF (fun q => swarmV5FinalM3PairSgn S k k b b q.1)
        (fun q₁ q₂ => SwarmV5FinalM3PairFillProp S k k b b q₁.1 q₂.1)
        (fun p => by
          change decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps k b).D_cap)
              (invU p).1.1.1 (invU p).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps k b).D_cap)
              p.1.1.1 p.1.2.1))
          rw [uu_sign_eq S ((hne_iff _ _).mpr (invU p).2.1) (invU p).2.2,
              uu_sign_eq S ((hne_iff _ _).mpr p.2.1) p.2.2]
          exact hUS p)
        fun p => ?_
      obtain ⟨D, hDb, hDav, hDsm⟩ := hUP p
      refine ⟨D, fun z => ?_, hDav, hDsm⟩
      rw [hDb z]; unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      by_cases hz : (0 : ℝ) ≤ z.1 1
      · simp only [hz, ↓reduceIte]
        refine (swarmV5FinalM3_cap_eq_U_on_segSet S k b (closedD2SegPath p.1.1 (invU p).1.1 (swarmV5FinalBdyParam z)) ?_).2.symm
        right; exact mem_iUnion.mpr ⟨p, Or.inl ⟨swarmV5FinalBdyParam z, rfl⟩⟩
      · simp only [hz, ↓reduceIte]
        refine (swarmV5FinalM3_cap_eq_U_on_segSet S k b (closedD2SegPath p.1.2 (invU p).1.2 (swarmV5FinalBdyParam z)) ?_).2.symm
        right; exact mem_iUnion.mpr ⟨p, Or.inr ⟨swarmV5FinalBdyParam z, rfl⟩⟩
    | su h => exact swarmV5FinalM3_fiber_su S k k b b h
    | us h' => exact swarmV5FinalM3_fiber_us S k k b b h'
    | ss h₁ h₂ => exact swarmV5FinalM3_fiber_ss S k k b b h₁ h₂
  let eAll : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.caps k b).D_cap.core p.1 = (S.caps k b).D_cap.core p.2} ≃
      SwarmV5FinalM3PairSet S k k b b :=
    { toFun := fun p => ⟨p.1, (hne_iff _ _).mpr p.2.1, p.2.2⟩
      invFun := fun p => ⟨p.1, (hne_iff _ _).mp p.2.1, p.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact swarmV5FinalM3_equiv_involution eAll invP hI hF
    (fun p => swarmV5FinalM3PairSgn S k k b b (eAll p))
    (fun p q => ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (S.caps k b).D_cap.core (S.caps k b).D_cap.core
          p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
      Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    hS hP

/-- **FLAGSHIP 30/30 THEOREM (`swarmV5FinalM3_exists_of_repairedFill`)**:
Constructs literal `SwarmV5TubedCapsPackage m2.S3'` (discharging ALL 30/30 fields!) from
`#66`'s frozen `(fb, pre, m2)` plus the exact minimal 2-line repaired Clause-6 fill witness
`rep : SwarmV5FinalM2SymFillRepaired fb pre m2` (fixing the `northPoleS2` orientation jump
and `η_fill` chaining-headroom bugs witnessed in `02_SeamGapWitness4D.lean`). -/
theorem swarmV5FinalM3_exists_of_repairedFill
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (rep : SwarmV5FinalM2SymFillRepaired fb pre m2) :
    Nonempty (SwarmV5TubedCapsPackage m2.S3') := by
  obtain ⟨S⟩ := swarmV5FinalM3_exists_clause6Setup fb pre m2 rep
  refine ⟨swarmV5FinalM3_build_tubedCapsPackage_thinned (swarmV5FinalM3_toThinned28 S.sd S.caps)
    (fun k l b b' hne => ?_) (fun k b => ?_)⟩
  · cases b <;> cases b' <;> exact swarmV5FinalM3_distinct_pair_fill S k l _ _ hne
  · cases b <;> exact swarmV5FinalM3_self_pair_fill S k _

end Clause6Closer

/-- Exact repaired M2 hypothesis (`SwarmV5FinalM2` plus the 2-line repaired Clause-6 fill predicate
`SwarmV5FinalM2SymFillRepaired`). -/
abbrev SwarmV5FinalM2RepairedHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
    ∃ m2 : SwarmV5FinalM2 fb pre, Nonempty (SwarmV5FinalM2SymFillRepaired fb pre m2)

/-- **FLAGSHIP END-TO-END M4 BRIDGE (`swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired`)**:
Discharges literal `P1AWhitneyCompletionHyp_v5_canon` using `#66`'s unconditional
`swarmV5Final_exists_base_and_m1` (`visited=59,704`) and our full 30-field M3 closer
`swarmV5FinalM3_exists_of_repairedFill`, modulo ONLY `SwarmV5FinalM2RepairedHyp`! -/
theorem swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired
    (hM2 : SwarmV5FinalM2RepairedHyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, ⟨pre⟩⟩ := swarmV5Final_exists_base_and_m1 η_fill P A
  obtain ⟨m2, ⟨rep⟩⟩ := hM2 η_fill P A fb pre
  obtain ⟨caps⟩ := swarmV5FinalM3_exists_of_repairedFill fb pre m2 rep
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end Poincare4DModern.Core
