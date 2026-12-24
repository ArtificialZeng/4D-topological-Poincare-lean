import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_04A_Stage2Setup

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 4): Final M2 Closure (`SwarmW13M2PushedWhitney`)

Combines:
- Module 1 (`SwarmV5M2Push_01_ObstructionAndHelpers`): formal obstruction
  `swarmV5M2_own_body_transversality_obstruction` and exact 1-line diagonal seam
  `SwarmV5M2OwnBodyClear base`,
- Module 2 (`SwarmV5M2Push_02_Stage1RibbonPush`): unconditional Stage 1 multi-sphere ribbon
  push-off `swarmV5M2_exists_stage1Push`,
- Module 3A–3B (`SwarmV5M2Push_03A`/`03B`): fixed-compact collar-shear `CrossGeneric_v4` engines,
- Module 4A (`SwarmV5M2Push_04A_Stage2Setup`): Stage 2 induction state & setup,
- `Part2A`: `swarmW13_thin_symContractionSphere_avoid_closed` + `swarmW13_sphereCoreAt_eq_of_core_eq`,

to prove the complete M2 closure theorem:
```lean
theorem swarmV5M2_exists_pushedWhitney_of_ownBodyClear
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (hOwn : SwarmV5M2OwnBodyClear base) :
    Nonempty (SwarmW13M2PushedWhitney base pre)
```
with **0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 warnings**, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalM2Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 3200000 in
/-- **Complete M2 Closure Theorem (`swarmV5M2_exists_pushedWhitney_of_ownBodyClear`)**:
Given ANY `base : SwarmV5PreparedBase_R2 η_fill P A`, ANY `pre : SwarmW13M1PreSymFamily base`,
and the exact 1-line diagonal seam `hOwn : SwarmV5M2OwnBodyClear base` (whose necessity is proved
formally in `swarmV5M2_own_body_transversality_obstruction`), constructs a complete
`SwarmW13M2PushedWhitney base pre` with 0 `sorry` and strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem swarmV5M2_exists_pushedWhitney_of_ownBodyClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (hOwn : SwarmV5M2OwnBodyClear base) :
    Nonempty (SwarmW13M2PushedWhitney base pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  obtain ⟨st⟩ := swarmV5M2_exists_stage1Push base pre
  let κ := base.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := base.B.S3.S.whitney
  let bS : κ → ℝ := base.B.S3.bandStart
  have hbS_pos : ∀ l : κ, 0 < bS l := base.B.S3.bandStart_pos
  have hbS_le1 : ∀ l : κ, bS l ≤ 1 := fun l => (base.B.S3.bandStart_lt_half l).le.trans (by norm_num)
  -- 1. Countable injective enumeration `enum : κ → ℕ`
  have hCnt : Countable κ := swarmW09B_countable_of_locallyFinite_nonempty st.hW₁_lf fun l =>
    ⟨(st.W₁ l).core ⟨0, mem_closedBall_self zero_le_one⟩,
      (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  let hEnc : Encodable κ := @Encodable.ofCountable κ hCnt
  let enum : κ → ℕ := @Encodable.encode κ hEnc
  have henum_inj : Function.Injective enum := @Encodable.encode_injective κ hEnc
  -- 2. Inductive step `n → n + 1`
  have hStep : ∀ (n : ℕ) (S : SwarmV5M2Stage2State base pre st enum n),
      ∃ S' : SwarmV5M2Stage2State base pre st enum (n + 1),
        ∀ l, enum l < n → S'.D l = S.D l ∧ S'.V_fix l = S.V_fix l := by
    intro n S
    by_cases hex : ∃ l₀ : κ, enum l₀ = n
    swap
    · refine ⟨{
        D := S.D, V_fix := S.V_fix, hVf_open := S.hVf_open, hKf_sub := S.hKf_sub,
        hVf_map := S.hVf_map, hVf_core := S.hVf_core, sub := S.sub, band_eq := S.band_eq,
        bij := S.bij, self_central := S.self_central, cl_avoid := S.cl_avoid,
        self_tr := fun l hl => S.self_tr l (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun h => hex ⟨l, h⟩),
        pair_tr := fun k l hk hl => S.pair_tr k l
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun h => hex ⟨k, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun h => hex ⟨l, h⟩),
        no_triple := fun k l m x y z hk hl hm => S.no_triple k l m x y z
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun h => hex ⟨k, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun h => hex ⟨l, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) fun h => hex ⟨m, h⟩),
        cap_tr := fun l hl => S.cap_tr l (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun h => hex ⟨l, h⟩),
        init_ge := fun l hl => S.init_ge l (Nat.le_of_succ_le hl) }, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨l₀, hl₀_eq⟩ := hex
    let NearPrev : Set κ :=
      {m : κ | enum m < n ∧ (Set.range (st.W₁ l₀).framing ∩ Set.range (st.W₁ m).framing).Nonempty}
    have hNearPrev_fin : NearPrev.Finite :=
      (swarmV5M2_locallyFinite_finite_inter_compact st.hW₁_lf
        (isCompact_range (st.W₁ l₀).framing.continuous)).subset fun _ h => h.2
    let NearU : Set κ := {k : κ | (Set.range (st.W₁ l₀).framing ∩
      ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (base.U.meridianA_tubed k).framing ∪ Set.range (base.U.meridianB_tubed k).framing)).Nonempty}
    have hNearU_fin : NearU.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact base.U.transverse_lf
        (isCompact_range (st.W₁ l₀).framing.continuous)
    let _ : Fintype NearPrev := hNearPrev_fin.fintype
    let _ : Fintype NearU := hNearU_fin.fintype
    let Np : ℕ := Fintype.card NearPrev
    let Nu : ℕ := Fintype.card NearU
    let ePrev : Fin Np ≃ NearPrev := (Fintype.equivFin NearPrev).symm
    let eU : Fin Nu ≃ NearU := (Fintype.equivFin NearU).symm
    let bPrev : Fin Np → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (S.D (ePrev i).1)
    let EPrev : ∀ i : Fin Np, CInfFramedDisc (bPrev i) := fun i => swarmV5M2EraseDisc (S.D (ePrev i).1)
    let bUA : Fin Nu → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (base.U.meridianA_tubed (eU i).1)
    let EUA : ∀ i : Fin Nu, CInfFramedDisc (bUA i) := fun i => swarmV5M2EraseDisc (base.U.meridianA_tubed (eU i).1)
    let bUB : Fin Nu → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (base.U.meridianB_tubed (eU i).1)
    let EUB : ∀ i : Fin Nu, CInfFramedDisc (bUB i) := fun i => swarmV5M2EraseDisc (base.U.meridianB_tubed (eU i).1)
    let bUAll : Fin (Nu + Nu) → FramedDiskBoundary M (∅ : Set M) := swarmV5M2AppendBdy bUA bUB
    let EUAll : ∀ i : Fin (Nu + Nu), CInfFramedDisc (bUAll i) := swarmV5M2AppendDisc EUA EUB
    let bAll : Fin (Np + (Nu + Nu)) → FramedDiskBoundary M (∅ : Set M) := swarmV5M2AppendBdy bPrev bUAll
    let EAll : ∀ j : Fin (Np + (Nu + Nu)), CInfFramedDisc (bAll j) := swarmV5M2AppendDisc EPrev EUAll
    have hePrev_val : ∀ m (hm : m ∈ NearPrev), (ePrev (ePrev.symm ⟨m, hm⟩)).1 = m := fun m hm =>
      congrArg Subtype.val (ePrev.apply_symm_apply ⟨m, hm⟩)
    have heU_val : ∀ k (hk : k ∈ NearU), (eU (eU.symm ⟨k, hk⟩)).1 = k := fun k hk =>
      congrArg Subtype.val (eU.apply_symm_apply ⟨k, hk⟩)
    have hSD_core_eq : ∀ {m₁ m₂ : κ}, m₁ = m₂ → (S.D m₁).core = (S.D m₂).core := fun h => by subst h; rfl
    have hSD_map_eq : ∀ {m₁ m₂ : κ}, m₁ = m₂ → discCoreMap4D (S.D m₁) = discCoreMap4D (S.D m₂) := fun h => by subst h; rfl
    have hUA_core_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → (base.U.meridianA_tubed k₁).core = (base.U.meridianA_tubed k₂).core :=
      fun h => by subst h; rfl
    have hUA_map_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → discCoreMap4D (base.U.meridianA_tubed k₁) =
        discCoreMap4D (base.U.meridianA_tubed k₂) := fun h => by subst h; rfl
    have hUB_core_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → (base.U.meridianB_tubed k₁).core = (base.U.meridianB_tubed k₂).core :=
      fun h => by subst h; rfl
    have hUB_map_eq : ∀ {k₁ k₂ : κ}, k₁ = k₂ → discCoreMap4D (base.U.meridianB_tubed k₁) =
        discCoreMap4D (base.U.meridianB_tubed k₂) := fun h => by subst h; rfl
    have hPrev_self_fin : ∀ m ∈ NearPrev, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.D m).core p.1 = (S.D m).core p.2}.Finite :=
      fun m hm => (swarmV5M2_collar_stability_self P.orient (S.D m) (S.bij m)
        (fun x y hne hEq => let h := S.self_central m x y hne hEq; ⟨h.1.trans_le (hbS_le1 m), h.2.1.trans_le (hbS_le1 m)⟩)
        (S.self_tr m hm.1)).1
    have hPrev_pair_fin : ∀ m₁ ∈ NearPrev, ∀ m₂ ∈ NearPrev, m₁ ≠ m₂ →
        {p : ClosedD2 × ClosedD2 | (S.D m₁).core p.1 = (S.D m₂).core p.2}.Finite := by
      intro m₁ hm₁ m₂ hm₂ hne
      refine (swarmV5M2_collar_stability_disc P.orient (S.D m₁) (S.bij m₁) (S.D m₂) ?_
        (S.pair_tr m₁ m₂ hm₁.1 hm₂.1 hne)).1
      intro x y hEq
      have hx : ‖x.1‖ < bS m₁ := by
        by_contra hge; push Not at hge
        have h1 : (S.D m₁).core x = (st.W₁ m₁).core x := S.band_eq m₁ (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        exact Set.disjoint_left.mp (st.hW₁_outer_clear m₁ m₂ hne) ⟨x, hge, h1.symm.trans hEq⟩
          (S.sub m₂ ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      have hy : ‖y.1‖ < bS m₂ := by
        by_contra hge; push Not at hge
        have h1 : (S.D m₂).core y = (st.W₁ m₂).core y := S.band_eq m₂ (y, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        exact Set.disjoint_left.mp (st.hW₁_outer_clear m₂ m₁ (Ne.symm hne)) ⟨y, hge, h1.symm.trans hEq.symm⟩
          (S.sub m₁ ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      exact ⟨hx.trans_le (hbS_le1 m₁), hy.trans_le (hbS_le1 m₂)⟩
    let Z_self_prev : Set M := ⋃ m ∈ NearPrev,
      (fun p : ClosedD2 × ClosedD2 => (S.D m).core p.1) '' {p | p.1 ≠ p.2 ∧ (S.D m).core p.1 = (S.D m).core p.2}
    let Z_pair_prev : Set M := ⋃ m₁ ∈ NearPrev, ⋃ m₂ ∈ NearPrev,
      if m₁ = m₂ then (∅ : Set M) else
        (fun p : ClosedD2 × ClosedD2 => (S.D m₁).core p.1) '' {p | (S.D m₁).core p.1 = (S.D m₂).core p.2}
    let Z_avoid : Set M := Z_self_prev ∪ Z_pair_prev
    have hZ_fin : Z_avoid.Finite :=
      (hNearPrev_fin.biUnion fun m hm => (hPrev_self_fin m hm).image _).union
        (hNearPrev_fin.biUnion fun m₁ hm₁ => hNearPrev_fin.biUnion fun m₂ hm₂ => by
          split_ifs with hEq
          · exact Set.finite_empty
          · exact (hPrev_pair_fin m₁ hm₁ m₂ hm₂ hEq).image _)
    have hE_bdy_in_Cl : ∀ (j : Fin (Np + (Nu + Nu))) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 →
        (EAll j).core y ∈ swarmV5M2Stage2ClosedAvoid st l₀ := by
      intro j y hy1
      rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [swarmV5M2AppendDisc_core_left]
        have hml : (ePrev i).1 ≠ l₀ := fun h => by
          have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
        have hyb : bS (ePrev i).1 ≤ ‖y.1‖ := (hbS_le1 (ePrev i).1).trans hy1.ge
        have h1 : (EPrev i).core y = (W₀ (ePrev i).1).core y :=
          (S.band_eq (ePrev i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb).trans
            (st.hW₁_band_eq (ePrev i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb)
        rw [h1]
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨(ePrev i).1, hml, y, hyb, rfl⟩))
      · rw [swarmV5M2AppendDisc_core_right]
        have hyh : (1 / 2 : ℝ) ≤ ‖y.1‖ := by linarith
        rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [swarmV5M2AppendDisc_core_left]
          have h1 : (EUA i).core y = base.B.S3.pkg.rawMeridianFraming (eU i).1 false (y, ⟨0, mem_closedBall_self zero_le_one⟩) :=
            base.U.meridianA_tubed_outer_eq (eU i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyh
          rw [h1]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(eU i).1, Set.mem_iUnion.mpr
            ⟨false, (y, ⟨0, mem_closedBall_self zero_le_one⟩), hyh, rfl⟩⟩))))
        · rw [swarmV5M2AppendDisc_core_right]
          have h1 : (EUB i).core y = base.B.S3.pkg.rawMeridianFraming (eU i).1 true (y, ⟨0, mem_closedBall_self zero_le_one⟩) :=
            base.U.meridianB_tubed_outer_eq (eU i).1 (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyh
          rw [h1]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(eU i).1, Set.mem_iUnion.mpr
            ⟨true, (y, ⟨0, mem_closedBall_self zero_le_one⟩), hyh, rfl⟩⟩))))
    have hW₁_E_central_of_props : ∀ (Dc : CInfFramedDisc (base.B.S3.S.b_W l₀)),
        (∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (st.W₁ l₀).framing p) →
        (∀ x : ClosedD2, x.1 ∈ swarmV5M2Stage2KFix st l₀ → Dc.core x = (st.W₁ l₀).core x) →
        (∀ x : ClosedD2, ‖x.1‖ < bS l₀ → x.1 ∉ swarmV5M2Stage2KFix st l₀ →
          Dc.core x ∉ swarmV5M2Stage2ClosedAvoid st l₀) →
        ∀ (j : Fin (Np + (Nu + Nu))) (x y : ClosedD2), Dc.core x = (EAll j).core y →
          ‖x.1‖ < bS l₀ ∧ ‖y.1‖ < 1 ∧ x.1 ∉ swarmV5M2Stage2KFix st l₀ := by
      intro Dc hDc_band hDc_Kf hDc_cl j x y hEq
      have hx_lt : ‖x.1‖ < bS l₀ := by
        by_contra hge; push Not at hge
        have h1 : Dc.core x = (st.W₁ l₀).core x := hDc_band (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        have h0 : (st.W₁ l₀).core x = (W₀ l₀).core x := st.hW₁_band_eq l₀ (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
        · rw [swarmV5M2AppendDisc_core_left] at hEq
          have hml : (ePrev i).1 ≠ l₀ := fun h => by have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
          exact Set.disjoint_left.mp (st.hW₁_outer_clear l₀ (ePrev i).1 (Ne.symm hml))
            ⟨x, hge, h1.symm.trans hEq⟩ (S.sub (ePrev i).1 ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
        · rw [swarmV5M2AppendDisc_core_right] at hEq
          rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [swarmV5M2AppendDisc_core_left] at hEq
            exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band (eU i).1 l₀ false) ⟨y, hEq.symm.trans (h1.trans h0)⟩
              ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
          · rw [swarmV5M2AppendDisc_core_right] at hEq
            exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band (eU i).1 l₀ true) ⟨y, hEq.symm.trans (h1.trans h0)⟩
              ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
      have hx_notKf : x.1 ∉ swarmV5M2Stage2KFix st l₀ := fun hxK => by
        rw [hDc_Kf x hxK] at hEq
        rcases hxK with ⟨x', hx'B, hx'Eq⟩ | hxSym
        · have hxB : (st.W₁ l₀).core x ∈ swarmV5M2Stage2BodySet base l₀ := by
            rwa [← (Subtype.ext hx'Eq : x' = x)]
          rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
          · rw [swarmV5M2AppendDisc_core_left] at hEq
            have hml : (ePrev i).1 ≠ l₀ := fun h => by have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
            exact Set.disjoint_left.mp (swarmV5M2_stage2_state_foreign_B S (ePrev i).1 l₀ hml) ⟨y, hEq.symm⟩ hxB
          · rw [swarmV5M2AppendDisc_core_right] at hEq
            have hW0 : (st.W₁ l₀).core x = (W₀ l₀).core x := st.hW₁_own_bodyPunc l₀ x hxB
            have hTh : (W₀ l₀).core x ∈ (base.B.S3.pkg.lift l₀).model.toThickened.thickening := by
              rcases hW0 ▸ hxB with hT | hP
              · exact hT
              · exact False.elim (Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney l₀) hP
                  (Set.mem_iUnion.mpr ⟨l₀, x, rfl⟩))
            rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · rw [swarmV5M2AppendDisc_core_left] at hEq
              by_cases hik : (eU i).1 = l₀
              · exact Set.disjoint_left.mp (hOwn l₀ false)
                  ⟨y, by rw [← hUA_core_eq hik]; exact hEq.symm.trans hW0⟩ ⟨⟨x, rfl⟩, hTh⟩
              · exact Set.disjoint_left.mp (swarmV5M2_U_cap_foreign_avoid_body base (eU i).1 l₀ hik false)
                  ⟨y, hEq.symm.trans hW0⟩ ⟨⟨x, rfl⟩, hTh⟩
            · rw [swarmV5M2AppendDisc_core_right] at hEq
              by_cases hik : (eU i).1 = l₀
              · exact Set.disjoint_left.mp (hOwn l₀ true)
                  ⟨y, by rw [← hUB_core_eq hik]; exact hEq.symm.trans hW0⟩ ⟨⟨x, rfl⟩, hTh⟩
              · exact Set.disjoint_left.mp (swarmV5M2_U_cap_foreign_avoid_body base (eU i).1 l₀ hik true)
                  ⟨y, hEq.symm.trans hW0⟩ ⟨⟨x, rfl⟩, hTh⟩
        · have hxs : x = pre.x_sym l₀ := Subtype.ext hxSym
          have hEqSym : pre.sym_q l₀ = (EAll j).core y := (st.hW₁_sym_hit l₀).symm.trans (hxs ▸ hEq)
          rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨j', rfl⟩
          · rw [swarmV5M2AppendDisc_core_left] at hEqSym
            have hml : (ePrev i).1 ≠ l₀ := fun h => by have := (ePrev i).2.1; rw [h, hl₀_eq] at this; exact lt_irrefl _ this
            have h1 := swarmV5M2_stage2_state_sym_clear S (ePrev i).1 l₀ y symHitPole ((st.sym₀ l₀).hit_eq.trans hEqSym)
            exact hml h1.1
          · rw [swarmV5M2AppendDisc_core_right] at hEqSym
            have hcp_b2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
              rw [mem_ball_zero_iff]
              have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
                simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
              nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
            rcases swarmV5M2_fin_add_cases j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · rw [swarmV5M2AppendDisc_core_left] at hEqSym
              exact Set.disjoint_left.mp (pre.U_cap_avoid_chart (eU i).1 l₀ false)
                ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEqSym.symm⟩ ⟨DiffTop.cliffordParam 1 (0, 0), hcp_b2, rfl⟩
            · rw [swarmV5M2AppendDisc_core_right] at hEqSym
              exact Set.disjoint_left.mp (pre.U_cap_avoid_chart (eU i).1 l₀ true)
                ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEqSym.symm⟩ ⟨DiffTop.cliffordParam 1 (0, 0), hcp_b2, rfl⟩
      have hy_lt : ‖y.1‖ < 1 := by
        by_contra hge
        have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
        exact hDc_cl x hx_lt hx_notKf (hEq ▸ hE_bdy_in_Cl j y hy1)
      exact ⟨hx_lt, hy_lt, hx_notKf⟩
    -- Step 2a: self-transversality fixing `Vfa ⊇ K_fix l₀` and `{bS l₀ ≤ ‖p.1‖}`!
    obtain ⟨ra, hra0, hralt, Vfa, hVfa_open, hKf_Vfa, φa, hφa_cd, hφa_supp, hφa_bd, hφa_Vf, _,
        hDa_selfC, hDa_selfTr, hDa_cl, _⟩ :=
      swarmV5M2_disc_make_self_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        (st.W₁ l₀) (hbS_pos l₀) (hbS_le1 l₀) (swarmV5M2_stage2_KFix_closed st l₀) (fun j => j.elim0)
        (st.hW₁_bij l₀) (swarmV5M2_stage2_W1_self_central st l₀)
        (swarmV5M2_stage2_ClosedAvoid_closed st l₀) (swarmV5M2_stage2_W1_clAv st l₀) (fun j => j.elim0) zero_lt_one
    let Da := collarShearDisc (st.W₁ l₀) hra0 hralt (hbS_le1 l₀) φa hφa_cd hφa_supp hφa_bd (st.hW₁_bij l₀)
    have hDa_sub : Set.range Da.framing ⊆ Set.range (st.W₁ l₀).framing := collarShearDisc_range_subset _ _ _ _ _ _ _ _ _
    have hDa_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Da.framing p = (st.W₁ l₀).framing p :=
      fun p hp => collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp
    have hDa_bij := collarShearDisc_bijective_fderiv (st.W₁ l₀) hra0 hralt (hbS_le1 l₀) φa hφa_cd hφa_supp hφa_bd (st.hW₁_bij l₀)
    have hDa_Vfa_map : ∀ u ∈ Vfa, discCoreMap4D Da u = discCoreMap4D (st.W₁ l₀) u := fun u hu => by
      rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hφa_Vf u hu]; rfl
    have hDa_Vfa_core : ∀ x : ClosedD2, x.1 ∈ Vfa → Da.core x = (st.W₁ l₀).core x := fun x hx => by
      rw [collarShearDisc_core_eq, hφa_Vf x.1 hx, swarmV5M2_disc_extMap_core_eq]
    have hDa_EC := hW₁_E_central_of_props Da hDa_band (fun x hx => hDa_Vfa_core x (hKf_Vfa hx)) hDa_cl
    have hDa_Z_central : ∀ x : ClosedD2, Da.core x ∈ Z_avoid → ‖x.1‖ < bS l₀ ∧ x.1 ∉ swarmV5M2Stage2KFix st l₀ := by
      intro x hxZ
      have hex_prev : ∃ i : Fin Np, ∃ y : ClosedD2, Da.core x = (EAll (Fin.castAdd (Nu + Nu) i)).core y := by
        rcases hxZ with hZs | hZp
        · obtain ⟨m, hm, p, _, hpEq⟩ := Set.mem_iUnion₂.mp hZs
          refine ⟨ePrev.symm ⟨m, hm⟩, p.1, ?_⟩
          rw [swarmV5M2AppendDisc_core_left]
          change Da.core x = (S.D (ePrev (ePrev.symm ⟨m, hm⟩)).1).core p.1
          rw [hSD_core_eq (hePrev_val m hm)]; exact hpEq.symm
        · obtain ⟨m₁, hm₁, hm₂⟩ := Set.mem_iUnion₂.mp hZp
          obtain ⟨m₂, _, hm₃⟩ := Set.mem_iUnion₂.mp hm₂
          split_ifs at hm₃ with hEqm
          · exact hm₃.elim
          · obtain ⟨p, _, hpEq⟩ := hm₃
            refine ⟨ePrev.symm ⟨m₁, hm₁⟩, p.1, ?_⟩
            rw [swarmV5M2AppendDisc_core_left]
            change Da.core x = (S.D (ePrev (ePrev.symm ⟨m₁, hm₁⟩)).1).core p.1
            rw [hSD_core_eq (hePrev_val m₁ hm₁)]; exact hpEq.symm
      obtain ⟨i, y, hEq⟩ := hex_prev
      have h := hDa_EC (Fin.castAdd (Nu + Nu) i) x y hEq
      exact ⟨h.1, h.2.2⟩
    -- Step 2b: mutual transversality & finite avoidance fixing `Vfb ⊇ K_fix l₀`!
    obtain ⟨rb, hrb0, hrblt, Vfb, hVfb_open, hKf_Vfb, φb, hφb_cd, hφb_supp, hφb_bd, hφb_Vf, _,
        hDb_selfC, hDb_EC, hDb_cl, hDb_Z, ⟨eb_self, heb_self⟩, _, hDb_Etr⟩ :=
      swarmV5M2_disc_make_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EAll hZ_fin Da (hbS_pos l₀) (hbS_le1 l₀) (swarmV5M2_stage2_KFix_closed st l₀) (fun j => j.elim0)
        hDa_bij hDa_selfC hDa_EC hDa_Z_central (swarmV5M2_stage2_ClosedAvoid_closed st l₀) hDa_cl hE_bdy_in_Cl
        hDa_selfTr (fun j => j.elim0) zero_lt_one
    let Db := collarShearDisc Da hrb0 hrblt (hbS_le1 l₀) φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_sub : Set.range Db.framing ⊆ Set.range (st.W₁ l₀).framing :=
      (collarShearDisc_range_subset _ _ _ _ _ _ _ _ _).trans hDa_sub
    have hDb_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Db.framing p = (st.W₁ l₀).framing p :=
      fun p hp => (collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp).trans (hDa_band p hp)
    have hDb_bij := collarShearDisc_bijective_fderiv Da hrb0 hrblt (hbS_le1 l₀) φb hφb_cd hφb_supp hφb_bd hDa_bij
    have hDb_Vfb_map : ∀ u ∈ Vfb, discCoreMap4D Db u = discCoreMap4D Da u := fun u hu => by
      rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hφb_Vf u hu]; rfl
    have hDb_Vfb_core : ∀ x : ClosedD2, x.1 ∈ Vfb → Db.core x = Da.core x := fun x hx => by
      rw [collarShearDisc_core_eq, hφb_Vf x.1 hx, swarmV5M2_disc_extMap_core_eq]
    have hDb_selfTr : ∀ x y : ClosedD2, x ≠ y → Db.core x = Db.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Db) (discCoreMap4D Db) x.1 y.1 ≠ 0 := fun x y hne hEq => by
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Db.core p.1 = Db.core p.2} := ⟨(x, y), hne, hEq⟩
      have h := heb_self (eb_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDa_selfTr _ _ (eb_self.symm q).2.1 (eb_self.symm q).2.2
    -- Step 2c: eliminate all bad self-double points fixing `Vfc ⊇ K_fix l₀`!
    obtain ⟨Dc, Vfc, hVfc_open, hKf_Vfc, hDc_Vfc_map, hDc_Vfc_core, hDc_sub_b, hDc_band_b, hDc_bij,
        hDc_selfC, _, hDc_cl, hDc_Z, ⟨ec_self, hec_self⟩, _, hEc_stab, hDc_no3, _, hDc_noE⟩ :=
      swarmV5M2_disc_eliminate_bad_self_dp_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0
        EAll hZ_fin Db (hbS_pos l₀) (hbS_le1 l₀) (swarmV5M2_stage2_KFix_closed st l₀) (fun j => j.elim0)
        hDb_bij hDb_selfC hDb_EC (swarmV5M2_stage2_ClosedAvoid_closed st l₀) hDb_cl hE_bdy_in_Cl hDb_Z
        hDb_selfTr (fun j => j.elim0) hDb_Etr
    have hDc_sub : Set.range Dc.framing ⊆ Set.range (st.W₁ l₀).framing := hDc_sub_b.trans hDb_sub
    have hDc_band : ∀ p : StandardHandle, bS l₀ ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = (st.W₁ l₀).framing p :=
      fun p hp => (hDc_band_b p hp).trans (hDb_band p hp)
    let V_new : Set (Euc 2) := Vfa ∩ (Vfb ∩ Vfc)
    have hVn_open : IsOpen V_new := hVfa_open.inter (hVfb_open.inter hVfc_open)
    have hKf_Vn : swarmV5M2Stage2KFix st l₀ ⊆ V_new := Set.subset_inter hKf_Vfa (Set.subset_inter hKf_Vfb hKf_Vfc)
    have hDc_Vn_map : ∀ u ∈ V_new, discCoreMap4D Dc u = discCoreMap4D (st.W₁ l₀) u := fun u ⟨ha, hb, hc⟩ =>
      (hDc_Vfc_map u hc).trans ((hDb_Vfb_map u hb).trans (hDa_Vfa_map u ha))
    have hDc_Vn_core : ∀ x : ClosedD2, x.1 ∈ V_new → Dc.core x = (st.W₁ l₀).core x := fun x ⟨ha, hb, hc⟩ =>
      (hDc_Vfc_core x hc).trans ((hDb_Vfb_core x hb).trans (hDa_Vfa_core x ha))
    have hDc_selfTr : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0 := fun x y hne hEq => by
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} := ⟨(x, y), hne, hEq⟩
      have h := hec_self (ec_self.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_selfTr _ _ (ec_self.symm q).2.1 (ec_self.symm q).2.2
    have hDc_Etr : ∀ (j : Fin (Np + (Nu + Nu))) (x y : ClosedD2), Dc.core x = (EAll j).core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (EAll j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
      obtain ⟨ec_E, hec_E⟩ := hEc_stab j
      let q : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (EAll j).core p.2} := ⟨(x, y), hEq⟩
      have h := hec_E (ec_E.symm q); rw [Equiv.apply_symm_apply] at h
      rw [h]; exact hDb_Etr j _ _ (ec_E.symm q).2
    -- Update ONLY index `l₀`:
    let D' : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := fun l => if h : l = l₀ then h ▸ Dc else S.D l
    let Vf' : κ → Set (Euc 2) := fun l => if l = l₀ then V_new else S.V_fix l
    have hD'_eq : D' l₀ = Dc := by simp [D']
    have hD'_ne : ∀ {l}, l ≠ l₀ → D' l = S.D l := fun {l} hne => by simp [D', hne]
    have hNearPrev_of_hit : ∀ {m : κ} {x y : ClosedD2}, enum m < n → Dc.core x = (S.D m).core y → m ∈ NearPrev := by
      intro m x y hm hEq
      exact ⟨hm, Dc.core x, hDc_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        S.sub m ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩⟩
    refine ⟨{
      D := D'
      V_fix := Vf'
      hVf_open := fun l => by by_cases h : l = l₀ <;> simp [Vf', h, hVn_open, S.hVf_open]
      hKf_sub := fun l => by
        by_cases h : l = l₀
        · subst h; simp only [Vf', ↓reduceIte]; exact hKf_Vn
        · simp only [Vf', h, ↓reduceIte]; exact S.hKf_sub l
      hVf_map := fun l u hu => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_Vn_map u (by simpa [Vf'] using hu)
        · rw [hD'_ne h]; exact S.hVf_map l u (by simpa [Vf', h] using hu)
      hVf_core := fun l x hx => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_Vn_core x (by simpa [Vf'] using hx)
        · rw [hD'_ne h]; exact S.hVf_core l x (by simpa [Vf', h] using hx)
      sub := fun l => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_sub
        · rw [hD'_ne h]; exact S.sub l
      band_eq := fun l p hp => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_band p hp
        · rw [hD'_ne h]; exact S.band_eq l p hp
      bij := fun l => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_bij
        · rw [hD'_ne h]; exact S.bij l
      self_central := fun l => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_selfC
        · rw [hD'_ne h]; exact S.self_central l
      cl_avoid := fun l => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_cl
        · rw [hD'_ne h]; exact S.cl_avoid l
      self_tr := fun l hl => by
        by_cases h : l = l₀
        · subst h; rw [hD'_eq]; exact hDc_selfTr
        · rw [hD'_ne h]; exact S.self_tr l (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => h (henum_inj (he.trans hl₀_eq.symm)))
      pair_tr := fun k l hk hl hkl x y hEq => by
        by_cases hk0 : k = l₀
        · subst hk0
          have hl_lt : enum l < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hkl (henum_inj (hl₀_eq.trans he.symm))
          rw [hD'_eq, hD'_ne (Ne.symm hkl)] at hEq ⊢
          have hm : l ∈ NearPrev := hNearPrev_of_hit hl_lt hEq
          let i : Fin Np := ePrev.symm ⟨l, hm⟩
          have hEq' : Dc.core x = (EAll (Fin.castAdd (Nu + Nu) i)).core y := by
            rw [swarmV5M2AppendDisc_core_left]
            change Dc.core x = (S.D (ePrev i).1).core y
            rw [hSD_core_eq (hePrev_val l hm)]; exact hEq
          have htr := hDc_Etr (Fin.castAdd (Nu + Nu) i) x y hEq'
          rw [swarmV5M2AppendDisc_map_left] at htr
          change manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (S.D (ePrev i).1)) x.1 y.1 ≠ 0 at htr
          rwa [hSD_map_eq (hePrev_val l hm)] at htr
        · by_cases hl0 : l = l₀
          · subst hl0
            have hk_lt : enum k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun he => hk0 (henum_inj (he.trans hl₀_eq.symm))
            rw [hD'_ne hk0, hD'_eq] at hEq ⊢
            have hm : k ∈ NearPrev := hNearPrev_of_hit hk_lt hEq.symm
            let i : Fin Np := ePrev.symm ⟨k, hm⟩
            have hEq' : Dc.core y = (EAll (Fin.castAdd (Nu + Nu) i)).core x := by
              rw [swarmV5M2AppendDisc_core_left]
              change Dc.core y = (S.D (ePrev i).1).core x
              rw [hSD_core_eq (hePrev_val k hm)]; exact hEq.symm
            have htr := hDc_Etr (Fin.castAdd (Nu + Nu) i) y x hEq'
            rw [swarmV5M2AppendDisc_map_left] at htr
            change manifoldTransverseSign4D P.orient (discCoreMap4D Dc) (discCoreMap4D (S.D (ePrev i).1)) y.1 x.1 ≠ 0 at htr
            rw [hSD_map_eq (hePrev_val k hm)] at htr
            have hEqM : discCoreMap4D Dc y.1 = discCoreMap4D (S.D k) x.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm
            exact swarmV5M2_transverseSign_ne_zero_symm P.orient hEqM htr
          · rw [hD'_ne hk0, hD'_ne hl0] at hEq ⊢
            exact S.pair_tr k l
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun he => hk0 (henum_inj (he.trans hl₀_eq.symm)))
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hl0 (henum_inj (he.trans hl₀_eq.symm)))
              hkl x y hEq
      no_triple := fun k l m x y z hk hl hm h12 h13 h23 hEq12 hEq13 => by
        have hlt_of_ne : ∀ {a : κ}, enum a < n + 1 → a ≠ l₀ → enum a < n := fun {a} ha hne =>
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun he => hne (henum_inj (he.trans hl₀_eq.symm))
        have h1_prev2 : ∀ (x₀ : ClosedD2) {a b : κ} (ya yb : ClosedD2),
            enum a < n → enum b < n → (a, ya) ≠ (b, yb) →
            Dc.core x₀ = (S.D a).core ya → Dc.core x₀ = (S.D b).core yb → False := by
          intro x₀ a b ya yb ha hb hab hEa hEb
          have haN : a ∈ NearPrev := hNearPrev_of_hit ha hEa
          have hbN : b ∈ NearPrev := hNearPrev_of_hit hb hEb
          refine Set.disjoint_left.mp hDc_Z ⟨x₀, rfl⟩ ?_
          by_cases hab' : a = b
          · subst hab'
            have hyne : ya ≠ yb := fun hy => hab (by rw [hy])
            exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, haN, (ya, yb), ⟨hyne, hEa.symm.trans hEb⟩, hEa.symm⟩)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, haN, Set.mem_iUnion₂.mpr ⟨b, hbN, by
              simp only [hab', ↓reduceIte]; exact ⟨(ya, yb), hEa.symm.trans hEb, hEa.symm⟩⟩⟩)
        have h2_prev1 : ∀ (x₁ x₂ : ClosedD2) {a : κ} (ya : ClosedD2),
            x₁ ≠ x₂ → enum a < n → Dc.core x₁ = Dc.core x₂ → Dc.core x₁ = (S.D a).core ya → False := by
          intro x₁ x₂ a ya hxne ha hE12 hEa
          have haN : a ∈ NearPrev := hNearPrev_of_hit ha hEa
          let i : Fin Np := ePrev.symm ⟨a, haN⟩
          have hEa' : Dc.core x₁ = (EAll (Fin.castAdd (Nu + Nu) i)).core ya := by
            rw [swarmV5M2AppendDisc_core_left]
            change Dc.core x₁ = (S.D (ePrev i).1).core ya
            rw [hSD_core_eq (hePrev_val a haN)]; exact hEa
          exact hDc_noE (Fin.castAdd (Nu + Nu) i) x₁ x₂ ya hxne hE12 hEa'
        by_cases hk0 : k = l₀ <;> by_cases hl0 : l = l₀ <;> by_cases hm0 : m = l₀
        · subst hk0 hl0 hm0; simp only [hD'_eq] at hEq12 hEq13
          exact hDc_no3 x y z (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) hEq12 hEq13
        · subst hk0 hl0; simp only [hD'_eq, hD'_ne hm0] at hEq12 hEq13
          exact h2_prev1 x y z (fun h => h12 (by rw [h])) (hlt_of_ne hm hm0) hEq12 hEq13
        · subst hk0 hm0; simp only [hD'_eq, hD'_ne hl0] at hEq12 hEq13
          exact h2_prev1 x z y (fun h => h13 (by rw [h])) (hlt_of_ne hl hl0) hEq13 hEq12
        · subst hk0; simp only [hD'_eq, hD'_ne hl0, hD'_ne hm0] at hEq12 hEq13
          exact h1_prev2 x y z (hlt_of_ne hl hl0) (hlt_of_ne hm hm0) h23 hEq12 hEq13
        · subst hl0 hm0; simp only [hD'_eq, hD'_ne hk0] at hEq12 hEq13
          exact h2_prev1 y z x (fun h => h23 (by rw [h])) (hlt_of_ne hk hk0) (hEq12.symm.trans hEq13) hEq12.symm
        · subst hl0; simp only [hD'_eq, hD'_ne hk0, hD'_ne hm0] at hEq12 hEq13
          exact h1_prev2 y x z (hlt_of_ne hk hk0) (hlt_of_ne hm hm0) h13 hEq12.symm (hEq12.symm.trans hEq13)
        · subst hm0; simp only [hD'_eq, hD'_ne hk0, hD'_ne hl0] at hEq12 hEq13
          exact h1_prev2 z x y (hlt_of_ne hk hk0) (hlt_of_ne hl hl0) h12 hEq13.symm (hEq13.symm.trans hEq12)
        · simp only [hD'_ne hk0, hD'_ne hl0, hD'_ne hm0] at hEq12 hEq13
          exact S.no_triple k l m x y z (hlt_of_ne hk hk0) (hlt_of_ne hl hl0) (hlt_of_ne hm hm0) h12 h13 h23 hEq12 hEq13
      cap_tr := fun l hl k b x y => by
        by_cases hl0 : l = l₀
        · subst hl0; rw [hD'_eq]
          intro hEq
          have hEqC : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x = Dc.core y := by
            cases b <;> simpa [discCoreMap4D_eq_core] using hEq
          have hkU : k ∈ NearU := by
            refine ⟨Dc.core y, hDc_sub ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
            cases b
            · left; right; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEqC⟩
            · right; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEqC⟩
          let i : Fin Nu := eU.symm ⟨k, hkU⟩
          cases b
          · have hEq' : Dc.core y = (EAll (Fin.natAdd Np (Fin.castAdd Nu i))).core x := by
              rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_left]
              change Dc.core y = (base.U.meridianA_tubed (eU i).1).core x
              rw [hUA_core_eq (heU_val k hkU)]; exact hEqC.symm
            have htr := hDc_Etr (Fin.natAdd Np (Fin.castAdd Nu i)) y x hEq'
            rw [swarmV5M2AppendDisc_map_right, swarmV5M2AppendDisc_map_left] at htr
            change manifoldTransverseSign4D P.orient (discCoreMap4D Dc)
              (discCoreMap4D (base.U.meridianA_tubed (eU i).1)) y.1 x.1 ≠ 0 at htr
            rw [hUA_map_eq (heU_val k hkU)] at htr
            exact swarmV5M2_isManifoldTransverseAt_symm
              ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq.symm).mp htr) hEq
          · have hEq' : Dc.core y = (EAll (Fin.natAdd Np (Fin.natAdd Nu i))).core x := by
              rw [swarmV5M2AppendDisc_core_right, swarmV5M2AppendDisc_core_right]
              change Dc.core y = (base.U.meridianB_tubed (eU i).1).core x
              rw [hUB_core_eq (heU_val k hkU)]; exact hEqC.symm
            have htr := hDc_Etr (Fin.natAdd Np (Fin.natAdd Nu i)) y x hEq'
            rw [swarmV5M2AppendDisc_map_right, swarmV5M2AppendDisc_map_right] at htr
            change manifoldTransverseSign4D P.orient (discCoreMap4D Dc)
              (discCoreMap4D (base.U.meridianB_tubed (eU i).1)) y.1 x.1 ≠ 0 at htr
            rw [hUB_map_eq (heU_val k hkU)] at htr
            exact swarmV5M2_isManifoldTransverseAt_symm
              ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq.symm).mp htr) hEq
        · rw [hD'_ne hl0]
          exact S.cap_tr l (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hl0 (henum_inj (he.trans hl₀_eq.symm))) k b x y
      init_ge := fun l hl => by
        have hne : l ≠ l₀ := fun h => by rw [h, hl₀_eq] at hl; omega
        rw [hD'_ne hne]; simp only [Vf', hne, ↓reduceIte]; exact S.init_ge l (Nat.le_of_succ_le hl) },
      fun l hl => by
        have hne : l ≠ l₀ := fun h => by rw [h, hl₀_eq] at hl; exact lt_irrefl _ hl
        exact ⟨hD'_ne hne, by simp [Vf', hne]⟩⟩
  -- 3. Build sequence `seq` and extract stabilized limit `W'`
  let nextFn (n : ℕ) (S : SwarmV5M2Stage2State base pre st enum n) :
      SwarmV5M2Stage2State base pre st enum (n + 1) :=
    Classical.choose (hStep n S)
  have hnext_stab : ∀ n S l, enum l < n → (nextFn n S).D l = S.D l ∧ (nextFn n S).V_fix l = S.V_fix l :=
    fun n S => Classical.choose_spec (hStep n S)
  let seq : ∀ n : ℕ, SwarmV5M2Stage2State base pre st enum n :=
    fun n => Nat.rec (swarmV5M2_stage2_initState base pre st enum) (fun k S => nextFn k S) n
  have hseq_stab : ∀ (n m : ℕ) (l : κ), enum l < n → n ≤ m →
      (seq m).D l = (seq n).D l ∧ (seq m).V_fix l = (seq n).V_fix l := by
    intro n m l hlt hle
    induction hle with
    | refl => exact ⟨rfl, rfl⟩
    | @step k hnk ih =>
      have h1 := hnext_stab k (seq k) l (lt_of_lt_of_le hlt hnk)
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
  let W' : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := fun l => (seq (enum l + 1)).D l
  have hW'_at : ∀ (n : ℕ) (l : κ), enum l < n → (seq n).D l = W' l := fun n l hlt =>
    (hseq_stab (enum l + 1) n l (Nat.lt_succ_self _) hlt).1
  -- 4. Thin each `st.sym₀ k` against closed `Z_k := ⋃ l ≠ k, Set.range (W' l).core` via `Part2A`!
  have hW'_sub : ∀ l, Set.range (W' l).framing ⊆ Set.range (st.W₁ l).framing := fun l => (seq (enum l + 1)).sub l
  have hW'_lf : LocallyFinite fun l => Set.range (W' l).framing := st.hW₁_lf.subset hW'_sub
  have hW'_core_lf : LocallyFinite fun l => Set.range (W' l).core :=
    hW'_lf.subset fun l => by rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hW'_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
      (st.sym₀ k).sphere.core u = (W' l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole :=
    fun l k x u hEq => swarmV5M2_stage2_state_sym_clear (seq (enum l + 1)) l k x u hEq
  have hSym_thin_ex : ∀ k : κ, ∃ S' : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (st.ε_sym k) (pre.ηM_sym k),
      S'.sphere.core = (st.sym₀ k).sphere.core ∧
      ∀ l, k ≠ l → Disjoint (Set.range S'.sphere.framing) (Set.range (W' l).core) := by
    intro k
    let Z_k : Set M := ⋃ l : {l : κ // l ≠ k}, Set.range (W' l.1).core
    have hZk_cl : IsClosed Z_k :=
      (hW'_core_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (W' l.1).core.continuous).isClosed
    have hZk_disj : Disjoint (Set.range (st.sym₀ k).sphere.core) Z_k := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hMem
      obtain ⟨l, x, hxEq⟩ := Set.mem_iUnion.mp hMem
      exact l.2 (hW'_sym_clear l.1 k x u hxEq.symm).1
    obtain ⟨S', hcore_eq, _, hdisj⟩ := swarmW13_thin_symContractionSphere_avoid_closed
      (pre.hR_par k) (st.hε_pos k) (st.hε_le k) (pre.hηM_pos k) (pre.hMA_col k) (pre.hMB_col k)
      (st.sym₀ k) hZk_cl hZk_disj
    exact ⟨S', hcore_eq, fun l hkl => hdisj.mono_right (Set.subset_iUnion_of_subset ⟨l, Ne.symm hkl⟩ Set.Subset.rfl)⟩
  choose sym hsym_core hsym_off using hSym_thin_ex
  -- 5. Assemble literal `SwarmW13M2PushedWhitney base pre`!
  have hW'_band_eq : ∀ k (p : StandardHandle), bS k ≤ ‖(p.1 : Euc 2)‖ → (W' k).framing p = (W₀ k).framing p :=
    fun k p hp => ((seq (enum k + 1)).band_eq k p hp).trans (st.hW₁_band_eq k p hp)
  have hW'_band_core : ∀ k (x : ClosedD2), bS k ≤ ‖x.1‖ → (W' k).core x = (W₀ k).core x :=
    fun k x hx => hW'_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
  have hW'_own_bodyPunc : ∀ k (x : ClosedD2),
      (W' k).core x ∈ swarmV5M2Stage2BodySet base k → (W' k).core x = (W₀ k).core x := by
    intro k x hxB
    by_cases hxb : bS k ≤ ‖x.1‖
    · exact hW'_band_core k x hxb
    · push Not at hxb
      by_cases hxK : x.1 ∈ swarmV5M2Stage2KFix st k
      · have h1 := (seq (enum k + 1)).hVf_core k x ((seq (enum k + 1)).hKf_sub k hxK)
        exact h1.trans (st.hW₁_own_bodyPunc k x (h1 ▸ hxB))
      · exact False.elim ((seq (enum k + 1)).cl_avoid k x hxb hxK
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hxB⟩)))))))
  refine ⟨{
    ε_sym := st.ε_sym
    hε_pos := st.hε_pos
    hε_le := st.hε_le
    hε_le_ηM := st.hε_le_ηM
    sym := sym
    W' := W'
    hW'_bij := fun k => (seq (enum k + 1)).bij k
    hW'_band_eq := hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq => by
      by_cases hxK : x.1 ∈ swarmV5M2Stage2KFix st k
      · have h1 := (seq (enum k + 1)).hVf_core k x ((seq (enum k + 1)).hKf_sub k hxK)
        exact st.hW₁_band_self_avoid k x hx ⟨q, hq, (h1.symm.trans hEq).symm⟩
      · exact (seq (enum k + 1)).cl_avoid k x hx hxK (Or.inl (Or.inl (Or.inr ⟨q, hq, hEq.symm⟩)))
    hW'_dp_open := fun k x y hne hEq => by
      have h := (seq (enum k + 1)).self_central k x y hne hEq
      exact ⟨mem_ball_zero_iff.mpr (h.1.trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num))),
        mem_ball_zero_iff.mpr (h.2.1.trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (W' k) ((seq (enum k + 1)).bij k)
        (fun x y hne hEq => let h := (seq (enum k + 1)).self_central k x y hne hEq
          ⟨h.1.trans_le (hbS_le1 k), h.2.1.trans_le (hbS_le1 k)⟩)
        ((seq (enum k + 1)).self_tr k (Nat.lt_succ_self _))).1
    hW'_small := fun k => (st.hW₁_small k).mono (hW'_sub k)
    hW'_lf := hW'_lf
    hW'_central_collar := fun k x hx hCol => by
      by_cases hxb : bS k ≤ ‖x.1‖
      · rw [hW'_band_core k x hxb] at hCol; exact base.B.S3.central_core_clear k x hx hCol
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5M2Stage2KFix st k
        · rw [(seq (enum k + 1)).hVf_core k x ((seq (enum k + 1)).hKf_sub k hxK)] at hCol
          exact st.hW₁_central_collar k x hx hCol
        · exact (seq (enum k + 1)).cl_avoid k x hxb hxK (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hCol))))))
    hW'_foreign_collar := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hCol
      by_cases hxb : bS k ≤ ‖x.1‖
      · rw [hW'_band_core k x hxb] at hCol
        exact Set.disjoint_left.mp (base.B.S3.foreign_core_clear k l hkl) ⟨x, rfl⟩ hCol
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5M2Stage2KFix st k
        · rw [(seq (enum k + 1)).hVf_core k x ((seq (enum k + 1)).hKf_sub k hxK)] at hCol
          exact Set.disjoint_left.mp (st.hW₁_foreign_collar k l hkl) ⟨x, rfl⟩ hCol
        · exact (seq (enum k + 1)).cl_avoid k x hxb hxK
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, Ne.symm hkl, hCol⟩)))))))
    hW'_q_ev := fun k x hx => by
      have hxe : x = st.x_q k := congrArg Prod.snd (st.hx_q_uniq k k x hx)
      subst hxe
      have hqB : base.B.S3.pkg.q k ∈ swarmV5M2Stage2BodySet base k := by
        left; have h1 : base.B.S3.pkg.q k ∈ ({base.B.S3.pkg.q k} : Set M) := Set.mem_singleton _
        rw [← base.B.S3.pkg.body_hit k] at h1
        exact (base.B.S3.pkg.lift k).model.toThickened.coreSurface_subset h1.1
      have hW₁_q : (st.W₁ k).core (st.x_q k) = base.B.S3.pkg.q k :=
        (st.hW₁_q_ball k (st.x_q k, ⟨0, mem_closedBall_self zero_le_one⟩) (by simp [st.hr_q_pos k])).trans (st.hx_q_hit k)
      have hxK : (st.x_q k).1 ∈ swarmV5M2Stage2KFix st k :=
        Or.inl ⟨st.x_q k, by change (st.W₁ k).core (st.x_q k) ∈ swarmV5M2Stage2BodySet base k; rwa [hW₁_q], rfl⟩
      have hopen : IsOpen ((seq (enum k + 1)).V_fix k ∩ Metric.ball (st.x_q k).1 (st.r_q k) ∩ OpenD2) :=
        (((seq (enum k + 1)).hVf_open k).inter Metric.isOpen_ball).inter Metric.isOpen_ball
      have hmem : (st.x_q k).1 ∈ (seq (enum k + 1)).V_fix k ∩ Metric.ball (st.x_q k).1 (st.r_q k) ∩ OpenD2 :=
        ⟨⟨(seq (enum k + 1)).hKf_sub k hxK, Metric.mem_ball_self (st.hr_q_pos k)⟩,
          mem_ball_zero_iff.mpr ((st.hx_q_lt_band k).trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
      filter_upwards [hopen.mem_nhds hmem] with u ⟨⟨huV, huB⟩, huO⟩
      rw [(seq (enum k + 1)).hVf_map k u huV]
      let uc : ClosedD2 := ⟨u, ball_subset_closedBall huO⟩
      rw [discCoreMap4D_eq_core (st.W₁ k) uc, discCoreMap4D_eq_core (W₀ k) uc]
      exact st.hW₁_q_ball k (uc, ⟨0, mem_closedBall_self zero_le_one⟩) (by simpa [Metric.mem_ball, dist_eq_norm] using huB)
    hW'_own_bodyPunc := hW'_own_bodyPunc
    hW'_foreign_bodyPunc := fun k l hkl => swarmV5M2_stage2_state_foreign_B (seq (enum l + 1)) l k (Ne.symm hkl)
    hW'_transverse := fun k l x y hne => by
      let N := max (enum k) (enum l) + 1
      have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hlN : enum l < N := Nat.lt_succ_of_le (le_max_right _ _)
      rw [← hW'_at N k hkN, ← hW'_at N l hlN]
      intro hEq
      have hEqC : ((seq N).D k).core x = ((seq N).D l).core y := by simpa [discCoreMap4D_eq_core] using hEq
      by_cases hkl : k = l
      · subst hkl
        have hxy : x ≠ y := fun h => hne (by rw [h])
        exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          ((seq N).self_tr k hkN x y hxy hEqC)) hEq
      · exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          ((seq N).pair_tr k l hkN hlN hkl x y hEqC)) hEq
    hW'_no_triple := fun k l m x y z h12 h13 h23 hEq12 hEq13 => by
      let N := max (enum k) (max (enum l) (enum m)) + 1
      have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hlN : enum l < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
      have hmN : enum m < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
      simp only [← hW'_at N k hkN, ← hW'_at N l hlN, ← hW'_at N m hmN] at hEq12 hEq13
      exact (seq N).no_triple k l m x y z hkN hlN hmN h12 h13 h23 hEq12 hEq13
    hW'_outer_meridian_disj := fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hMer
      by_cases hxb : bS l ≤ ‖x.1‖
      · rw [hW'_band_core l x hxb] at hMer
        exact Set.disjoint_left.mp (st.hW₁_outer_meridian_disj k l b)
          ⟨x, st.hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb⟩ hMer
      · push Not at hxb
        by_cases hxK : x.1 ∈ swarmV5M2Stage2KFix st l
        · rw [(seq (enum l + 1)).hVf_core l x ((seq (enum l + 1)).hKf_sub l hxK)] at hMer
          exact Set.disjoint_left.mp (st.hW₁_outer_meridian_disj k l b) ⟨x, rfl⟩ hMer
        · exact (seq (enum l + 1)).cl_avoid l x hxb hxK
            (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hMer⟩⟩)))))
    sym_hit_unique := fun k => by
      refine ⟨pre.x_sym k, ?_, ?_, ?_⟩
      · exact ((seq (enum k + 1)).hVf_core k (pre.x_sym k)
          ((seq (enum k + 1)).hKf_sub k (Or.inr rfl))).trans (st.hW₁_sym_hit k)
      · rw [swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k)]
        have hev : discCoreMap4D (W' k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (st.W₁ k) := by
          filter_upwards [((seq (enum k + 1)).hVf_open k).mem_nhds
            ((seq (enum k + 1)).hKf_sub k (Or.inr rfl))] with u hu
          exact (seq (enum k + 1)).hVf_map k u hu
        intro hEq
        have hEq1 : discCoreMap4D (st.W₁ k) (pre.x_sym k).1 = swarmV5SphereCoreAt (st.sym₀ k).sphere symHitPole 0 :=
          hev.self_of_nhds.symm.trans hEq
        have htr := st.hW₁_sym_tr k hEq1
        dsimp only [IsManifoldTransverseAt] at htr ⊢
        rw [congrArg (chartAt Euc4) hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]; exact htr
      · intro u y hEq
        have hEq0 : (st.sym₀ k).sphere.core u = (W' k).core y := by rw [← hsym_core k]; exact hEq
        have h := hW'_sym_clear k k y u hEq0
        exact ⟨h.2.2, h.2.1⟩
    sym_off_diag := hsym_off
    cap_whitney_transverse := fun k l b x y =>
      (seq (enum l + 1)).cap_tr l (Nat.lt_succ_self _) k b x y }⟩

end FinalM2Closure

end Poincare4DModern.Core
