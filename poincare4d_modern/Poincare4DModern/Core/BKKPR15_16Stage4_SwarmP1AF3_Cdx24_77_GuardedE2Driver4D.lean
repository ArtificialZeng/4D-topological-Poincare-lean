import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_76_ArcMarginObstruction4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical
open private sub24_e2p_countable_of_locallyFinite_nonempty sub24_e2p_stab_anchor_jump_lt_3RW
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D1B_StepE2ParamStab4D
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Local guarded transition for actual B hits. The A-hit transition is unchanged. -/
def Cdx24GuardedBhitStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) : Prop :=
    ∀ (δ_s : B.Idx → ℝ)
      (hδs_pos : ∀ j, 0 < δ_s j) (hδs_str : ∀ j, δ_s j ≤ B.δ_strip j)
      (hδs_rtop : ∀ j, δ_s j ≤ (D.W j).r_top / 8),
      (∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
        (D.W i).wCore p ≠ D.Φ' j (parabSheetF (WithLp.toLp 2 ![s, t]))) →
      ∀ (e : Sub24E2PHitIdx D ↪ ℕ) (n : ℕ)
        (St : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e n)
        (h₀ : Sub24E2PHitIdx D) (he₀ : e h₀ = n),
        ∃ St' : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e (n + 1),
          (∀ α, α ≠ h₀.1.2.1 → St'.M_cap α = St.M_cap α) ∧
          (∀ h (hlt : e h < n),
            St'.K_push h (Nat.lt_succ_of_lt hlt) = St.K_push h hlt ∧
            St'.F_push h (Nat.lt_succ_of_lt hlt) = St.F_push h hlt) ∧
          (h₀.1.2.1.2 = true →
            Disjoint (St'.K_push h₀ (by omega)) (cdx24FullParUnion Qv))

set_option maxHeartbeats 1600000 in
theorem cdx24_stepE2_of_guardedBhitStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (hZslab_cl : IsClosed Z_slab)
    (hZslab_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) 
    (hStep : Cdx24GuardedBhitStep Qv hLift outCaps S1 Z_slab C0 B D) :
    ∃ E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D,
      ∀ k (u : ClosedD2),
        (E2.M_1 (k,true)).disc.core u = (outCaps.toF3S2.clean.capB k).disc.core u ∨
        (E2.M_1 (k,true)).disc.core u ∉ cdx24FullParUnion Qv := by
  classical
  -- Step 1: Shrink strips `δ_s` below all non-arc hits of `D.W` with `M_0` and `C0.C_par`.
  obtain ⟨δ_s, hδs_b, hF_clr, hG_clr_ne, hG_clr_self⟩ := s24c_strip_shrink_all D
  have hδs_pos : ∀ j, 0 < δ_s j := fun j => (hδs_b j).1
  have hδs_str : ∀ j, δ_s j ≤ B.δ_strip j := fun j => (hδs_b j).2.1
  have hδs_rtop : ∀ j, δ_s j ≤ (D.W j).r_top / 8 := fun j => (hδs_b j).2.2.1
  have hδs_rho : ∀ j, δ_s j ≤ D.ρ' j / 8 := fun j => (hδs_b j).2.2.2
  -- Step 2: Countability of `Sub24E2PHitIdx D` and injection `e : Sub24E2PHitIdx D ↪ ℕ`.
  have hκ_cnt : Countable Qv.Q.S.κ :=
    sub24_e2p_countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf fun k =>
      ⟨(Qv.Q.S.whitney k).core ⟨0, mem_closedBall_self zero_le_one⟩,
        (Qv.Q.S.whitney k).range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩⟩
  have hBase_cnt : Countable (Sub24BaseCapIdx Qv) := inferInstance
  have hBIdx_cnt : Countable B.Idx :=
    sub24_e2p_countable_of_locallyFinite_nonempty B.hShell920_lf fun i =>
      ⟨(sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i), by
        change dist _ _ < _; rw [dist_self]
        linarith [(extra05_r1SlabClearRadius η_fill).pos
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))]⟩
  have hHit_cnt : Countable (Sub24E2PHitIdx D) := by
    have : ∀ p : B.Idx × Sub24BaseCapIdx Qv,
        Countable {pv : Euc 2 × ClosedD2 // pv.1 ∈ parabLensInt2D ∧
          (D.W p.1).wCore pv.1 = (sub24_baseCap0 outCaps p.2).disc.core pv.2} :=
      fun p => (D.hFin_M0 p.1 p.2).countable.to_subtype
    let toSig : Sub24E2PHitIdx D → Σ p : B.Idx × Sub24BaseCapIdx Qv,
        {pv : Euc 2 × ClosedD2 // pv.1 ∈ parabLensInt2D ∧
          (D.W p.1).wCore pv.1 = (sub24_baseCap0 outCaps p.2).disc.core pv.2} :=
      fun h => ⟨(h.1.1, h.1.2.1), ⟨(h.1.2.2.1, h.1.2.2.2), h.2.1, h.2.2⟩⟩
    have hInj : Function.Injective toSig := fun h₁ h₂ hEq => by
      rcases h₁ with ⟨⟨i₁, α₁, p₁, v₁⟩, hp₁⟩
      rcases h₂ with ⟨⟨i₂, α₂, p₂, v₂⟩, hp₂⟩
      dsimp only [toSig] at hEq
      have h12 : (i₁, α₁) = (i₂, α₂) := congrArg Sigma.fst hEq
      have hi : i₁ = i₂ := congrArg Prod.fst h12
      have hα : α₁ = α₂ := congrArg Prod.snd h12
      subst hi; subst hα
      have hsnd := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have h34 : (p₁, v₁) = (p₂, v₂) := congrArg Subtype.val hsnd
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Prod.fst h34) (congrArg Prod.snd h34))))
    exact hInj.countable
  obtain ⟨eFun, heInj⟩ := Countable.exists_injective_nat (Sub24E2PHitIdx D)
  let e : Sub24E2PHitIdx D ↪ ℕ := ⟨eFun, heInj⟩
  -- Step 3: Base state `St₀` at `n = 0`.
  have hPair0_ex := fun α β => C0.hM0_pair_slab α β
  choose pair0 hpair0_fill using hPair0_ex
  let St₀ : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e 0 :=
    { M_cap := sub24_baseCap0 outCaps
      K_push := fun _ hh => absurd hh (Nat.not_lt_zero _)
      F_push := fun _ hh => absurd hh (Nat.not_lt_zero _)
      hKF_cpt := fun _ hh => absurd hh (Nat.not_lt_zero _)
      hKF_sub_W := fun _ hh => absurd hh (Nat.not_lt_zero _)
      hKF_disj := fun _ hh => absurd hh (Nat.not_lt_zero _)
      hUnchanged := fun _ _ => rfl
      hCollar := fun _ _ _ => rfl
      hKeep := fun _ _ _ => rfl
      hFram_sub := fun _ => Set.subset_union_left
      hMov := fun _ _ => Or.inl rfl
      hCleared := fun i α p v hp hEq => ⟨⟨(i, α, p, v), hp, hEq.symm⟩, rfl, Nat.zero_le _⟩
      hRem_same := fun _ _ => ⟨1, zero_lt_one, fun _ _ => rfl⟩
      hHit_inner := C0.hM0_hit_inner
      hHit_transv := C0.hM0_hit_transv
      pair := fun α β => (pair0 α β).toSwarmFiniteOppositePairing
      hFill := fun α β p => by
        obtain ⟨D_f, hDf_bdry, hDf_Z, hDf_small⟩ := hpair0_fill α β p
        let x₀ : M := (sub24_baseCap0 outCaps α).disc.core p.1.1
        have hx₀_mem : x₀ ∈ Set.range D_f := by
          let z₀ : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
            rw [mem_sphere_zero_iff_norm]
            have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
            nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩
          refine ⟨boundaryS1ToD2 z₀, ?_⟩
          rw [hDf_bdry z₀]
          simp only [whitneySegLoop, ContinuousMap.coe_mk]
          have h0 : (0 : ℝ) ≤ (z₀ : Euc 2) 1 := by simp [z₀]
          rw [ite_eq_left h0]
          exact congrArg (sub24_baseCap0 outCaps α).disc.core (Subtype.ext (by simp [closedD2Seg, z₀]))
        refine ⟨D_f, x₀, fun z => hDf_bdry z, hDf_Z.trans Set.subset_union_left, ?_, ?_, ?_⟩
        · intro y hy
          have h := hDf_small x₀ hx₀_mem y hy
          rw [s24c_r1SlabQuarter_eq_div] at h
          linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]
        · exact ⟨x₀, ⟨p.1.1, rfl⟩, by rw [dist_self]; linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]⟩
        · exact ⟨x₀, ⟨p.1.2, p.2.2.symm⟩, by rw [dist_self]; linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]⟩ }
  -- Step 4: Inductive step `step n St` (push at `h₀` if `e h₀ = n`, else pass through unchanged!).
  have hStep_ex : ∀ (n : ℕ) (St : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e n),
      ∃ St' : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e (n + 1),
        (∀ α, (∀ h₀ : Sub24E2PHitIdx D, e h₀ = n → h₀.1.2.1 ≠ α) → St'.M_cap α = St.M_cap α) ∧
        (∀ h (hlt : e h < n),
          St'.K_push h (Nat.lt_succ_of_lt hlt) = St.K_push h hlt ∧
          St'.F_push h (Nat.lt_succ_of_lt hlt) = St.F_push h hlt) ∧
        (∀ h (he : e h = n), h.1.2.1.2 = true →
          Disjoint (St'.K_push h (by omega)) (cdx24FullParUnion Qv)) := by
    intro n St
    by_cases hex : ∃ h₀ : Sub24E2PHitIdx D, e h₀ = n
    · obtain ⟨h₀, he₀⟩ := hex
      obtain ⟨St', hM_pres, hKF_pres,hGuard⟩ :=
        hStep δ_s
          hδs_pos hδs_str hδs_rtop hF_clr e n St h₀ he₀
      refine ⟨St', fun α hall => hM_pres α (hall h₀ he₀).symm, hKF_pres,?_⟩
      intro h he hb
      have heq : h = h₀ := e.injective (he.trans he₀.symm)
      subst h
      exact hGuard hb
    · push Not at hex
      have hlt_iff : ∀ h : Sub24E2PHitIdx D, e h < n + 1 → e h < n := fun h hh => by
        have hne := hex h; omega
      refine ⟨{
        M_cap := St.M_cap
        K_push := fun h hh => St.K_push h (hlt_iff h hh)
        F_push := fun h hh => St.F_push h (hlt_iff h hh)
        hKF_cpt := fun h hh => St.hKF_cpt h (hlt_iff h hh)
        hKF_sub_W := fun h hh => St.hKF_sub_W h (hlt_iff h hh)
        hKF_disj := fun h hh => St.hKF_disj h (hlt_iff h hh)
        hUnchanged := fun α hall => St.hUnchanged α fun h hlt => hall h (Nat.lt_succ_of_lt hlt)
        hCollar := St.hCollar
        hKeep := St.hKeep
        hFram_sub := fun α => (St.hFram_sub α).trans (Set.union_subset_union_right _ (by
          rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
          rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; rcases Set.mem_iUnion.mp hy with ⟨hα, hy⟩
          exact Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, Set.mem_iUnion.mpr ⟨hα, hy⟩⟩⟩))
        hMov := St.hMov
        hCleared := fun i α p v hp hEq => by
          obtain ⟨h, hh1, hge⟩ := St.hCleared i α p v hp hEq
          have hne := hex h; exact ⟨h, hh1, by omega⟩
        hRem_same := fun h hh => St.hRem_same h (Nat.le_of_succ_le hh)
        hHit_inner := St.hHit_inner
        hHit_transv := St.hHit_transv
        pair := St.pair
        hFill := fun α β p => by
          obtain ⟨D_f, x₀, hbd, hsub, hrad, ha, hb⟩ := St.hFill α β p
          refine ⟨D_f, x₀, hbd, hsub.trans (Set.union_subset_union_right _ ?_), hrad, ha, hb⟩
          rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
          rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩
          exact Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, hy⟩⟩
      }, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,fun h he _ => (hex h he).elim⟩
  let St : ∀ n : ℕ, Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e n :=
    Nat.rec St₀ fun n prev => Classical.choose (hStep_ex n prev)
  have hSt_M_pres : ∀ (n : ℕ) (α : Sub24BaseCapIdx Qv),
      (∀ h₀ : Sub24E2PHitIdx D, e h₀ = n → h₀.1.2.1 ≠ α) → (St (n + 1)).M_cap α = (St n).M_cap α :=
    fun n α hall => (Classical.choose_spec (hStep_ex n (St n))).1 α hall
  have hSt_KF_pres : ∀ (n : ℕ) (h : Sub24E2PHitIdx D) (hlt : e h < n),
      (St (n + 1)).K_push h (Nat.lt_succ_of_lt hlt) = (St n).K_push h hlt ∧
      (St (n + 1)).F_push h (Nat.lt_succ_of_lt hlt) = (St n).F_push h hlt :=
    fun n h hlt => (Classical.choose_spec (hStep_ex n (St n))).2.1 h hlt
  -- Step 5: Stabilization of `M_cap n α` and `K_push` / `F_push`!
  have hW_lf : LocallyFinite fun i : B.Idx => (D.W i).wCore '' parabLens2D :=
    B.hShell920_lf.subset fun i _ ⟨p, hp, hEq⟩ =>
      hEq ▸ D.hW_shell i _ (v6attack_wCore_mem_thickening (D.W i) hp)
  have hHit_fin_α : ∀ α : Sub24BaseCapIdx Qv, {h : Sub24E2PHitIdx D | h.1.2.1 = α}.Finite := by
    intro α
    have hI_fin : {i : B.Idx | ((D.W i).wCore '' parabLens2D ∩
        Set.range (sub24_baseCap0 outCaps α).disc.core).Nonempty}.Finite :=
      hW_lf.finite_nonempty_inter_compact (isCompact_range (sub24_baseCap0 outCaps α).disc.core.continuous)
    have hImg_fin := hI_fin.biUnion fun i _ => (D.hFin_M0 i α).image (fun pv => (i, α, pv.1, pv.2))
    refine (hImg_fin.preimage Subtype.val_injective.injOn).subset ?_
    intro h hα
    refine Set.mem_biUnion (show h.1.1 ∈ {i : B.Idx | ((D.W i).wCore '' parabLens2D ∩
        Set.range (sub24_baseCap0 outCaps α).disc.core).Nonempty} from
      ⟨(D.W h.1.1).wCore h.1.2.2.1,
        ⟨h.1.2.2.1, ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩, rfl⟩,
        ⟨h.1.2.2.2, by rw [← hα]; exact h.2.2.symm⟩⟩) ?_
    refine ⟨(h.1.2.2.1, h.1.2.2.2), ⟨h.2.1, by rw [← hα]; exact h.2.2⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext hα.symm rfl)
  have hHit_fin_i : ∀ i : B.Idx, {h : Sub24E2PHitIdx D | h.1.1 = i}.Finite := by
    intro i
    have hA_fin : {α : Sub24BaseCapIdx Qv | (Set.range (sub24_baseCap0 outCaps α).disc.core ∩
        (D.W i).wCore '' parabLens2D).Nonempty}.Finite :=
      (C0.hM0_lf.subset fun α => (sub24_baseCap0 outCaps α).disc.range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (D.W i))
    have hImg_fin := hA_fin.biUnion fun α _ => (D.hFin_M0 i α).image (fun pv => (i, α, pv.1, pv.2))
    refine (hImg_fin.preimage Subtype.val_injective.injOn).subset ?_
    intro h hi
    refine Set.mem_biUnion (show h.1.2.1 ∈ {α : Sub24BaseCapIdx Qv | (Set.range (sub24_baseCap0 outCaps α).disc.core ∩
        (D.W i).wCore '' parabLens2D).Nonempty} from
      ⟨(D.W h.1.1).wCore h.1.2.2.1,
        ⟨h.1.2.2.2, h.2.2.symm⟩,
        ⟨h.1.2.2.1, ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩, by rw [← hi]⟩⟩) ?_
    refine ⟨(h.1.2.2.1, h.1.2.2.2), ⟨h.2.1, by rw [← hi]; exact h.2.2⟩, ?_⟩
    exact Prod.ext hi.symm rfl
  let N : Sub24BaseCapIdx Qv → ℕ := fun α => (hHit_fin_α α).toFinset.sup fun h => e h + 1
  have hN_gt : ∀ (h : Sub24E2PHitIdx D), e h < N h.1.2.1 := fun h => by
    have hmem : h ∈ (hHit_fin_α h.1.2.1).toFinset := (hHit_fin_α h.1.2.1).mem_toFinset.mpr rfl
    have hle : e h + 1 ≤ N h.1.2.1 := Finset.le_sup (f := fun x : Sub24E2PHitIdx D => e x + 1) hmem
    omega
  have hM_stab : ∀ (α : Sub24BaseCapIdx Qv) (n : ℕ), N α ≤ n → (St n).M_cap α = (St (N α)).M_cap α := by
    intro α n hn
    induction n with
    | zero => have h0 : N α = 0 := Nat.eq_zero_of_le_zero hn; rw [h0]
    | succ k ih =>
      by_cases hk : N α ≤ k
      · refine (hSt_M_pres k α fun h₀ he₀ hα => ?_).trans (ih hk)
        have hlt := hN_gt h₀; rw [hα] at hlt; omega
      · have heq : N α = k + 1 := by omega
        rw [heq]
  let M_1 : ∀ α : Sub24BaseCapIdx Qv, SmoothCap4D (sub24_baseCapBdry Qv α) := fun α => (St (N α)).M_cap α
  let K_push_final : Sub24E2PHitIdx D → Set M := fun h => (St (e h + 1)).K_push h (Nat.lt_succ_self _)
  let F_push_final : Sub24E2PHitIdx D → Set M := fun h => (St (e h + 1)).F_push h (Nat.lt_succ_self _)
  have hGuardFinal : ∀ h : Sub24E2PHitIdx D, h.1.2.1.2 = true →
      Disjoint (K_push_final h) (cdx24FullParUnion Qv) :=
    fun h hb => (Classical.choose_spec (hStep_ex (e h) (St (e h)))).2.2 h rfl hb
  have hKF_stab : ∀ (n : ℕ) (h : Sub24E2PHitIdx D) (hh : e h < n),
      (St n).K_push h hh = K_push_final h ∧ (St n).F_push h hh = F_push_final h := by
    intro n
    induction n with
    | zero => intro h hh; exact absurd hh (Nat.not_lt_zero _)
    | succ k ih =>
      intro h hh
      by_cases hlt : e h < k
      · exact ⟨(hSt_KF_pres k h hlt).1.trans (ih h hlt).1, (hSt_KF_pres k h hlt).2.trans (ih h hlt).2⟩
      · have heq : e h + 1 = k + 1 := by omega
        have hk : k = e h := by omega
        subst hk; exact ⟨rfl, rfl⟩
  have hKF_lf : LocallyFinite fun h : Sub24E2PHitIdx D => K_push_final h ∪ F_push_final h := by
    intro x
    obtain ⟨U, hUx, hU_fin⟩ := B.hShell920_lf x
    refine ⟨U, hUx, (hU_fin.biUnion fun i _ => hHit_fin_i i).subset ?_⟩
    rintro h ⟨y, hyKF, hyU⟩
    have hyW := (St (e h + 1)).hKF_sub_W h (Nat.lt_succ_self _) hyKF
    exact Set.mem_biUnion ⟨y, D.hW_shell h.1.1 y hyW, hyU⟩ rfl
  let Z_fill_sep : Set M := Z_slab ∪ ⋃ h : Sub24E2PHitIdx D, (K_push_final h ∪ F_push_final h)
  have hZfill_closed : IsClosed Z_fill_sep :=
    hZslab_cl.union (hKF_lf.isClosed_iUnion fun h =>
      ((St (e h + 1)).hKF_cpt h (Nat.lt_succ_self _)).1.isClosed.union
      ((St (e h + 1)).hKF_cpt h (Nat.lt_succ_self _)).2.isClosed)
  have hZfill_disj : Disjoint Z_fill_sep (v0Stage4Obs Qv) := by
    refine (hZslab_disj.mono_right (v0Stage4Obs_subset_extra05 Qv)).union_left ?_
    rw [Set.disjoint_iUnion_left]; intro h
    refine ((St (e h + 1)).hKF_disj h (Nat.lt_succ_self _)).mono_right ?_
    intro y hy
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy)))))
  -- Step 6: Package `Sub24StepE2Param`!
  refine ⟨{
    δ_s := δ_s
    hδs_pos := hδs_pos
    hδs_str := hδs_str
    hδs_rtop := hδs_rtop
    hδs_rho := hδs_rho
    hF_clr := hF_clr
    hG_clr_ne := hG_clr_ne
    hG_clr_self := hG_clr_self
    M_1 := M_1
    hM1_collar := fun α p hp => (St (N α)).hCollar α p hp
    hM1_small := fun α => by
      let x₀ : M := (sub24_baseCap0 outCaps α).disc.core ⟨0, mem_closedBall_self zero_le_one⟩
      have hx₀_fr : x₀ ∈ Set.range (sub24_baseCap0 outCaps α).disc.framing :=
        (sub24_baseCap0 outCaps α).disc.range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩
      refine s24c_pushOff_star_diameter_r1Whit (x₀ := x₀) fun y hy => ?_
      rcases (St (N α)).hFram_sub α hy with hy0 | hyK
      · have h := s24c_baseCap0_small outCaps α x₀ hx₀_fr y hy0
        rw [s24c_r1PreSlab2_eq_div] at h
        linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]
      · rcases Set.mem_iUnion.mp hyK with ⟨h, hyK⟩
        rcases Set.mem_iUnion.mp hyK with ⟨hh, hyK⟩
        rcases Set.mem_iUnion.mp hyK with ⟨hαh, hyK⟩
        have hyW : y ∈ (D.W h.1.1).Ψ_W '' Metric.thickening (D.W h.1.1).r_W parabLens4D :=
          (St (N α)).hKF_sub_W h hh (Or.inl hyK)
        exact sub24_e2p_stab_anchor_jump_lt_3RW hx₀_fr h.2.1 (by rw [← hαh]; exact h.2.2) hyW
    hM1_lf := by
      intro x
      obtain ⟨U₁, hU₁x, hU₁_fin⟩ := C0.hM0_lf x
      obtain ⟨U₂, hU₂x, hU₂_fin⟩ := hKF_lf x
      refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁x hU₂x,
        (hU₁_fin.union (hU₂_fin.image fun h => h.1.2.1)).subset ?_⟩
      rintro α ⟨y, hyM, hyU₁, hyU₂⟩
      rcases (St (N α)).hFram_sub α hyM with hy0 | hyK
      · exact Or.inl ⟨y, hy0, hyU₁⟩
      · rcases Set.mem_iUnion.mp hyK with ⟨h, hyK⟩
        rcases Set.mem_iUnion.mp hyK with ⟨hh, hyK⟩
        rcases Set.mem_iUnion.mp hyK with ⟨hαh, hyK⟩
        rw [(hKF_stab (N α) h hh).1] at hyK
        exact Or.inr ⟨h, ⟨y, Or.inl hyK, hyU₂⟩, hαh⟩
    hM1_keep := fun i v hv => (St (N (B.baseIdx i))).hKeep i v hv
    hM1_mov := fun α v => by
      rcases (St (N α)).hMov α v with h | ⟨hnoSt, hnoW⟩
      · exact Or.inl h
      · exact Or.inr ⟨fun h1 => hnoSt (Or.inl (Or.inl h1)),
          fun h2 => hnoSt (Or.inl (Or.inr h2)),
          fun h3 => hnoSt (Or.inr h3), hnoW⟩
    hM1_clr := fun α i p hp v hEq => by
      obtain ⟨h, hh1, hge⟩ := (St (N α)).hCleared i α p v hp hEq
      have hαh : h.1.2.1 = α := congrArg (fun x => x.2.1) hh1
      have hlt := hN_gt h; rw [hαh] at hlt; omega
    hM1_hit_inner := fun α β u v hne hEq => by
      let n := max (N α) (N β)
      have hα : (St n).M_cap α = M_1 α := hM_stab α n (le_max_left _ _)
      have hβ : (St n).M_cap β = M_1 β := hM_stab β n (le_max_right _ _)
      exact (St n).hHit_inner α β u v hne (by rw [hα, hβ]; exact hEq)
    hM1_hit_transv := fun α β u v hne hEq => by
      let n := max (N α) (N β)
      have hα : (St n).M_cap α = M_1 α := hM_stab α n (le_max_left _ _)
      have hβ : (St n).M_cap β = M_1 β := hM_stab β n (le_max_right _ _)
      have htr := (St n).hHit_transv α β u v hne (by rw [hα, hβ]; exact hEq)
      rwa [hα, hβ] at htr
    Z_fill_sep := Z_fill_sep
    hZfill_closed := hZfill_closed
    hZfill_disj := hZfill_disj
    hM1_pair := fun α β => by
      let n := max (N α) (N β)
      have hα : (St n).M_cap α = M_1 α := hM_stab α n (le_max_left _ _)
      have hβ : (St n).M_cap β = M_1 β := hM_stab β n (le_max_right _ _)
      let S_ab : Set (ClosedD2 × ClosedD2) :=
        {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (M_1 α).disc.core p.1 = (M_1 β).disc.core p.2}
      let S_n : Set (ClosedD2 × ClosedD2) :=
        {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧
          ((St n).M_cap α).disc.core p.1 = ((St n).M_cap β).disc.core p.2}
      have hS_eq : S_n = S_ab := by dsimp only [S_n, S_ab]; rw [hα, hβ]
      have hmem_iff : ∀ x, x ∈ S_n ↔ x ∈ S_ab := fun x => by rw [hS_eq]
      let P0 := (St n).pair α β
      let P_fin : SwarmV5.SwarmFiniteOppositePairing S_ab
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (M_1 α).disc) (discCoreMap4D (M_1 β).disc) p.1.1 p.2.1) :=
        { finite := hS_eq ▸ P0.finite
          inv := fun p => ⟨(P0.inv ⟨p.1, (hmem_iff p.1).mpr p.2⟩).1, (hmem_iff _).mp (P0.inv ⟨p.1, (hmem_iff p.1).mpr p.2⟩).2⟩
          involutive := fun p => Subtype.ext (congrArg (Subtype.val : ↑S_n → _) (P0.involutive ⟨p.1, (hmem_iff p.1).mpr p.2⟩))
          no_fixed := fun p h => P0.no_fixed ⟨p.1, (hmem_iff p.1).mpr p.2⟩ (Subtype.ext (congrArg (Subtype.val : ↑S_ab → _) h))
          opposite := fun p => by
            have h := P0.opposite ⟨p.1, (hmem_iff p.1).mpr p.2⟩
            simpa only [hα, hβ] using h
          sign_abs := fun p => by
            have h := P0.sign_abs ⟨p.1, (hmem_iff p.1).mpr p.2⟩
            simpa only [hα, hβ] using h }
      have hFill_ab : ∀ p : S_ab, ∃ D_f : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_f (boundaryS1ToD2 z) =
            whitneySegLoop (M_1 α).disc.core (M_1 β).disc.core p.1.1 (P_fin.inv p).1.1
              p.1.2 (P_fin.inv p).1.2 p.2.2 (P_fin.inv p).2.2 z) ∧
          Set.range D_f ⊆ Z_fill_sep ∧
          HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range D_f) := by
        intro p
        obtain ⟨D_f, x₀, hbd, hsub, hrad, -, -⟩ := (St n).hFill α β ⟨p.1, (hmem_iff p.1).mpr p.2⟩
        refine ⟨D_f, fun z => ?_, ?_, s24c_pushOff_star_diameter_r1Whit hrad⟩
        · have hz := hbd z
          simpa only [hα, hβ] using hz
        · refine hsub.trans (Set.union_subset_union_right _ ?_)
          rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
          rcases Set.mem_iUnion.mp hy with ⟨hh, hy⟩
          refine Set.mem_iUnion.mpr ⟨h, ?_⟩
          rw [(hKF_stab n h hh).1, (hKF_stab n h hh).2] at hy; exact hy
      refine ⟨{
        toSwarmFiniteOppositePairing := P_fin
        hit := fun p => p.2.2
        fill := fun p => by
          obtain ⟨D_f, hbd, hsub, hsm⟩ := hFill_ab p
          exact ⟨D_f, hbd, hZfill_disj.mono_left hsub, hsm⟩
      }, hFill_ab⟩
  }, ?_⟩
  intro k u
  change (M_1 (k,true)).disc.core u = _ ∨ _
  rcases (St (N (k,true))).hMov (k,true) u with he | hMoved
  · exact Or.inl he
  · right
    intro hy
    have hFr := (M_1 (k,true)).disc.range_core_subset ⟨u,rfl⟩
    rcases (St (N (k,true))).hFram_sub (k,true) hFr with hOld | hK
    · obtain ⟨l,z,⟨sgn,a,ρ,ha0,ha,hρ0,hρ,w,hw,rfl⟩,heq⟩ := Set.mem_iUnion.mp hy
      have hTor : (M_1 (k,true)).disc.core u ∈
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn
            (extra05_abs_le_16_of_le ha0 ha) hρ0 (extra05_rho_le_32_of_le ha hρ)).torusMap ''
            swarmFullThickTorus4D := by
        refine ⟨w,hw,?_⟩
        rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
            (extra05_abs_le_16_of_le ha0 ha) hρ0 (extra05_rho_le_32_of_le ha hρ)).torusMap_eq]
        exact heq
      have hObs := cdx24_oldB_framing_parContact_wall k l sgn ha0 ha hρ0 hρ hOld hTor
      exact hMoved.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hObs))))))
    · obtain ⟨h,hhK⟩ := Set.mem_iUnion.mp hK
      obtain ⟨hh,hhK⟩ := Set.mem_iUnion.mp hhK
      obtain ⟨heq,hK⟩ := Set.mem_iUnion.mp hhK
      rw [(hKF_stab (N (k,true)) h hh).1] at hK
      exact Set.disjoint_left.mp (hGuardFinal h (congrArg Prod.snd heq)) hK hy

end
#print axioms cdx24_stepE2_of_guardedBhitStep
end Poincare4DModern.Core
