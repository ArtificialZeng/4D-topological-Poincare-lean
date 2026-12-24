import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67D_ActualPositivePuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreferredSelection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70C_NativeCapKink4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SupportedSignedEdits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A localized positive-puncture creation operation on a selected legal
Round-1 separator and its actual generic family. Edit only an A-side
cap, preserving all foreign core hits and their germs, all prescribed
obstacles and all B-side caps. This is for constructing a nonvacuous
test instance, not for eliminating B--B intersections. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Gen" => Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)

/-- The actual A-side generic cap can be given a self-hit, even
if every original core was embedded. No foreign hit is introduced or
deleted, and the unchanged B-side caps remain literally the same. -/
theorem cdxUltra25_insert_actual_A_self_hit
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Gen) (k : I) :
    ∃ H : Gen,
      (∀ x, x ≠ k → H.C x = G.C x) ∧
      (∀ x y, x ≠ y → ∀ u v : ClosedD2,
        (H.C x).disc.core u = (H.C y).disc.core v ↔
          (G.C x).disc.core u = (G.C y).disc.core v) ∧
      ∃ u v : ClosedD2, u ≠ v ∧ (H.C k).disc.core u = (H.C k).disc.core v := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let D := G.C k
  let SelfBad : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
    {p | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  let CrossBad : Set Euc2 := Subtype.val ''
    {u : ClosedD2 | ∃ y : I, y ≠ k ∧ D.disc.core u ∈ Set.range (G.C y).disc.core}
  have hSelfFin : SelfBad.Finite := (G.self_fin k).image _
  have hCrossFin : CrossBad.Finite := (cdxUltra25B_otherCoreParameters_finite (G := G) k).image _
  have hInf : (ball (0 : Euc2) (1/2)).Infinite := by
    apply ((Set.Ioo_infinite (show (0 : ℝ) < 1/2 by norm_num)).image
      (f := fun t : ℝ => WithLp.toLp 2 ![t,0])
      (fun a _ b _ h => by simpa using congrArg (fun z : Euc2 => z 0) h)).mono
    rintro _ ⟨t,ht,rfl⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖WithLp.toLp 2 ![t,(0:ℝ)]‖ ^ 2 = t ^ 2 := by rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![t,(0:ℝ)]),ht.1,ht.2]
  obtain ⟨u₀,huHalf,huBad⟩ := (hInf.sdiff (hSelfFin.union hCrossFin)).nonempty
  have huNorm : ‖u₀‖ < 1/2 := mem_ball_zero_iff.mp huHalf
  have huOpen : u₀ ∈ OpenD2 := mem_ball_zero_iff.mpr (huNorm.trans (by norm_num))
  let u : ClosedD2 := ⟨u₀, ball_subset_closedBall huOpen⟩
  have hNoSelf (v : ClosedD2) (hv : v.1 ≠ u₀) : D.disc.core v ≠ D.disc.core u := by
    intro h
    exact huBad (Or.inl ⟨(u,v),⟨fun hm => hv (congrArg Subtype.val hm.symm),h.symm⟩,rfl⟩)
  let Other := ⋃ y : {y : I // y ≠ k}, Set.range (G.C y.1).disc.core
  let Outer := D.disc.core '' {v : ClosedD2 | G.r_col k ≤ ‖(v : Euc2)‖}
  let Z := ((s2bZopen Qv S1 ∪ s2bZcore sep k) ∪ Other) ∪ Outer
  have hOpenCl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hCoreCl : IsClosed (s2bZcore sep k) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 k.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hOtherCl : IsClosed Other :=
    ((G.lf.subset fun i => (G.C i).disc.range_core_subset).comp_injective Subtype.val_injective).isClosed_iUnion
      fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  have hOuterCl : IsClosed Outer :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image D.disc.core.continuous).isClosed
  have hZCl : IsClosed Z := ((hOpenCl.union hCoreCl).union hOtherCl).union hOuterCl
  have huAvoid : D.disc.core u ∉ Z := by
    rintro (((ho | hc) | ht) | hb)
    · exact G.open_disj k u huOpen ho
    · exact disjoint_left.mp (G.core_disj k) ⟨u,rfl⟩ hc
    · obtain ⟨y,hy⟩ := mem_iUnion.mp ht
      exact huBad (Or.inr ⟨u,⟨y.1,y.2,hy⟩,rfl⟩)
    · obtain ⟨v,hv,heq⟩ := hb
      by_cases hvu : v.1 = u₀
      · change G.r_col k ≤ ‖v.1‖ at hv
        rw [hvu] at hv
        linarith [(G.hr_col k).1]
      · exact hNoSelf v hvu heq
  obtain ⟨ρ,C,hρ,hρ1,hFrame,hCore,hOldAvoid,hNewAvoid,hSub,_,hSelf,hFin,hNT,_,hHit⟩ :=
    cdxUltra25_exists_cap_insert_balanced_2kink_4d P.orient D (G.self_tr k) (G.self_fin k)
      (fun a b c hab hac hbc => G.no_triple k k k a b c
        (fun h => hab (congrArg Prod.snd h)) (fun h => hac (congrArg Prod.snd h))
        (fun h => hbc (congrArg Prod.snd h)))
      huOpen hNoSelf hZCl huAvoid
  let F := Function.update G.C k C
  have hFk : F k = C := by simp [F]
  have hFne (x : I) (hx : x ≠ k) : F x = G.C x := by simp [F,hx]
  let t : ℝ := max (G.r_col k) (‖u₀‖ + 2 * ρ)
  let R (x : I) : ℝ := if x = k then t else G.r_col x
  have hRk : R k = t := by simp [R]
  have hRne (x : I) (hx : x ≠ k) : R x = G.r_col x := ite_eq_right hx
  have hRold (x : I) : G.r_col x ≤ R x := by
    by_cases hx : x = k
    · subst x; rw [hRk]; exact le_max_left _ _
    · rw [hRne x hx]
  have hTooFar (v : Euc2) (hv : t ≤ ‖v‖) : 2 * ρ ≤ ‖v-u₀‖ := by
    have ht := le_max_right (G.r_col k) (‖u₀‖ + 2 * ρ)
    have htri : ‖v‖ ≤ ‖v-u₀‖ + ‖u₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v-u₀) u₀
    linarith
  have hCrossK (x : I) (hx : x ≠ k) (a b : ClosedD2) :
      C.disc.core a = (G.C x).disc.core b ↔ D.disc.core a = (G.C x).disc.core b := by
    have hm : (G.C x).disc.core b ∈ Z :=
      Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,b,rfl⟩))
    constructor
    · intro heq
      have ha : ρ ≤ ‖a.1-u₀‖ := le_of_not_gt (fun h => hNewAvoid a h (by rw [heq]; exact hm))
      rwa [hCore a ha] at heq
    · intro heq
      have ha : ρ < ‖a.1-u₀‖ := lt_of_not_ge (fun h => hOldAvoid a h (by rw [heq]; exact hm))
      rwa [hCore a ha.le]
  have hCross (x y : I) (hxy : x ≠ y) (a b : ClosedD2) :
      (F x).disc.core a = (F y).disc.core b ↔
        (G.C x).disc.core a = (G.C y).disc.core b := by
    by_cases hx : x = k
    · subst x
      rw [hFk,hFne y (Ne.symm hxy)]
      exact hCrossK y (Ne.symm hxy) a b
    · by_cases hy : y = k
      · subst y
        rw [hFk,hFne x hx]
        constructor
        · intro h
          exact ((hCrossK x hx b a).mp h.symm).symm
        · intro h
          exact ((hCrossK x hx b a).mpr h.symm).symm
      · rw [hFne x hx,hFne y hy]
  have hGerm (x : I) (a : ClosedD2) (ha : ‖a.1‖ < 1)
      (hFar : x = k → ρ < ‖a.1-u₀‖) :
      discCoreMap4D (F x).disc =ᶠ[𝓝 a.1] discCoreMap4D (G.C x).disc := by
    by_cases hx : x = k
    · subst x
      rw [hFk]
      have hOpen : IsOpen {z : Euc2 | ‖z‖ < 1 ∧ ρ < ‖z-u₀‖} :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      filter_upwards [hOpen.mem_nhds ⟨ha,hFar rfl⟩] with z hz
      let b : ClosedD2 := ⟨z,mem_closedBall_zero_iff.mpr hz.1.le⟩
      rw [discCoreMap4D_eq_core C.disc b,discCoreMap4D_eq_core D.disc b]
      exact hCore b hz.2.le
    · rw [hFne x hx]
  have hPairTr (x y : I) (hxy : x ≠ y) (a b : ClosedD2)
      (heq : (F x).disc.core a = (F y).disc.core b) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (F x).disc)
        (discCoreMap4D (F y).disc) a.1 b.1 ≠ 0 := by
    have he := (hCross x y hxy a b).mp heq
    have hnorm := G.hit_lt_rcol_pair x y hxy a b he
    have h1 : x = k → ρ < ‖a.1-u₀‖ := by
      intro hx; subst x
      exact lt_of_not_ge fun h => hOldAvoid a h
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y,Ne.symm hxy⟩,b,he.symm⟩)))
    have h2 : y = k → ρ < ‖b.1-u₀‖ := by
      intro hy; subst y
      exact lt_of_not_ge fun h => hOldAvoid b h
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨x,hxy⟩,a,he⟩)))
    rw [p1a_transverseSign_congr_nhds P.orient
      (hGerm x a (hnorm.1.trans (G.hr_col x).2) h1)
      (hGerm y b (hnorm.2.trans (G.hr_col y).2) h2)]
    exact G.pair_tr x y hxy a b he
  have hSelfBound (a b : ClosedD2) (hne : a ≠ b)
      (he : C.disc.core a = C.disc.core b) : ‖a.1‖ < t := by
    by_contra ha
    have ha' : ρ ≤ ‖a.1-u₀‖ := by have := hTooFar a.1 (le_of_not_gt ha); linarith
    have hOpenA : D.disc.core a ∈ Z :=
      Or.inr ⟨a,(le_max_left (G.r_col k) _).trans (le_of_not_gt ha),rfl⟩
    have hb : ρ ≤ ‖b.1-u₀‖ := le_of_not_gt fun hb =>
      hNewAvoid b hb (by rw [← he,hCore a ha']; exact hOpenA)
    rw [hCore a ha',hCore b hb] at he
    exact ha ((G.hit_lt_rcol_self k a b hne he).1.trans_le (le_max_left _ _))
  let H : Gen := {
    C := F
    r_col := R
    hr_col := fun x => by
      refine ⟨(G.hr_col x).1.trans (hRold x),?_⟩
      by_cases hx : x = k
      · subst x; rw [hRk]; exact max_lt (G.hr_col k).2 hρ1
      · rw [hRne x hx]; exact (G.hr_col x).2
    sub := fun x => by
      by_cases hx : x = k
      · subst x; rw [hFk]; exact hSub.trans (G.sub k)
      · rw [hFne x hx]; exact G.sub x
    collar := fun x p hp => by
      by_cases hx : x = k
      · subst x; rw [hFk,hFrame p (hTooFar p.1.1 (hRk ▸ hp))]
        exact G.collar k p ((hRold k).trans hp)
      · rw [hFne x hx]; exact G.collar x p ((hRold x).trans hp)
    open_disj := fun x v hv => by
      by_cases hx : x = k
      · subst x; rw [hFk]
        by_cases h : ρ ≤ ‖v.1-u₀‖
        · rw [hCore v h]; exact G.open_disj k v hv
        · intro hz; exact hNewAvoid v (lt_of_not_ge h) (Or.inl (Or.inl (Or.inl hz)))
      · rw [hFne x hx]; exact G.open_disj x v hv
    core_disj := fun x => by
      by_cases hx : x = k
      · subst x; rw [hFk,disjoint_left]
        rintro _ ⟨v,rfl⟩ hz
        by_cases h : ρ ≤ ‖v.1-u₀‖
        · exact disjoint_left.mp (G.core_disj k) ⟨v,(hCore v h).symm⟩ hz
        · exact hNewAvoid v (lt_of_not_ge h) (Or.inl (Or.inl (Or.inr hz)))
      · rw [hFne x hx]; exact G.core_disj x
    self_tr := fun x a b hn he => by
      by_cases hx : x = k
      · subst x; rw [hFk] at he ⊢; exact hSelf a b hn he
      · rw [hFne x hx] at he ⊢; exact G.self_tr x a b hn he
    pair_tr := hPairTr
    no_triple := fun x y z a b c hab hac hbc he1 he2 => by
      by_cases hxy : x = y
      · subst y
        by_cases hxz : x = z
        · subst z
          have ha : a ≠ b := fun h => hab (Prod.ext rfl h)
          have hb : a ≠ c := fun h => hac (Prod.ext rfl h)
          have hc : b ≠ c := fun h => hbc (Prod.ext rfl h)
          by_cases hx : x = k
          · subst x; rw [hFk] at he1 he2; exact hNT a b c ha hb hc he1 he2
          · rw [hFne x hx] at he1 he2; exact G.no_triple x x x a b c hab hac hbc he1 he2
        · have e1 := (hCross x z hxz a c).mp he2
          have e2 := (hCross x z hxz b c).mp (he1.symm.trans he2)
          exact G.no_triple x x z a b c hab hac hbc (e1.trans e2.symm) e1
      · have e1 := (hCross x y hxy a b).mp he1
        by_cases hxz : x = z
        · subst z
          have e2 := (hCross y x (Ne.symm hxy) b c).mp (he1.symm.trans he2)
          exact G.no_triple x y x a b c hab hac hbc e1 (e1.trans e2)
        · exact G.no_triple x y z a b c hab hac hbc e1 ((hCross x z hxz a c).mp he2)
    self_fin := fun x => by
      by_cases hx : x = k
      · subst x; rw [hFk]; exact hFin
      · rw [hFne x hx]; exact G.self_fin x
    pair_fin := fun x y hxy => (G.pair_fin x y hxy).subset
      (fun p hp => (hCross x y hxy p.1 p.2).mp hp)
    hit_lt_rcol_self := fun x a b hn he => by
      by_cases hx : x = k
      · subst x; rw [hFk] at he; rw [hRk]
        exact ⟨hSelfBound a b hn he,hSelfBound b a hn.symm he.symm⟩
      · rw [hFne x hx] at he; rw [hRne x hx]
        exact G.hit_lt_rcol_self x a b hn he
    hit_lt_rcol_pair := fun x y hxy a b he => by
      have h := G.hit_lt_rcol_pair x y hxy a b ((hCross x y hxy a b).mp he)
      exact ⟨h.1.trans_le (hRold x),h.2.trans_le (hRold y)⟩
    lf := G.lf.subset fun x => by
      by_cases hx : x = k
      · subst x; rw [hFk]; exact hSub
      · rw [hFne x hx]
    enum := G.enum
    enum_inj := G.enum_inj
  }
  exact ⟨H,hFne,hCross,by change ∃ a b : ClosedD2, a ≠ b ∧ (F k).disc.core a = (F k).disc.core b; rw [hFk]; exact hHit⟩

#print axioms cdxUltra25_insert_actual_A_self_hit

/-- On an existing B-embedded legal generic family, an actual A
branch now supplies a nonempty puncture selection with every retained
partner on A; the puncture is derived, not postulated. -/
theorem cdxUltra25_insert_select_actual_caseA_puncture
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Gen) (k : I) (hk : k.2.1.isRight = false)
    (hB : ∀ x y : I, ∀ a b : ClosedD2,
      x.2.1.isRight = true → y.2.1.isRight = true →
      (G.C x).disc.core a = (G.C y).disc.core b → (x,a) = (y,b)) :
    ∃ (H : Gen) (Sel : Extra05EPunctureSelection H),
      (∀ x, x ≠ k → H.C x = G.C x) ∧
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
      ∃ p : S2BPuncIdx Sel, p.1 = k := by
  obtain ⟨H,hNe,_,a,b,hab,he⟩ := cdxUltra25_insert_actual_A_self_hit hFull G k
  obtain ⟨Sel,hSel⟩ := (cdxUltra25_preferred_puncture_selection_iff H
    (fun x => x.2.1.isRight)).2 (by
      intro x y u v hx hy h
      have hx' : x ≠ k := by intro h; subst x; rw [hk] at hx; contradiction
      have hy' : y ≠ k := by intro h; subst y; rw [hk] at hy; contradiction
      rw [hNe x hx',hNe y hy'] at h
      exact hB x y u v hx hy h)
  refine ⟨H,Sel,hNe,fun p => hSel p.1 p.2,?_⟩
  by_cases ha : a ∈ Sel.P k
  · exact ⟨⟨k,⟨a,ha⟩⟩,rfl⟩
  · have hb : b ∈ Sel.P k := by
      by_contra hn
      exact Sel.self_inj_off_P k a b ha hn hab he
    exact ⟨⟨k,⟨b,hb⟩⟩,rfl⟩

#print axioms cdxUltra25_insert_select_actual_caseA_puncture

/-- A real Stage-2 parallel index and a literal separator suffice to
construct an actual selected puncture on that very index. This theorem
does not infer all-Case-A if B--B hits remain. -/
theorem cdxUltra25_actual_parallel_nonempty_selected_puncture
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (k : I) :
    ∃ (H : Gen) (Sel : Extra05EPunctureSelection H) (p : S2BPuncIdx Sel), p.1 = k := by
  obtain ⟨G, _⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  obtain ⟨H,_,_,a,b,hab,he⟩ := cdxUltra25_insert_actual_A_self_hit hFull G k
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic H
  by_cases ha : a ∈ Sel.P k
  · exact ⟨H,Sel,⟨k,⟨a,ha⟩⟩,rfl⟩
  · have hb : b ∈ Sel.P k := by
      by_contra hn
      exact Sel.self_inj_off_P k a b ha hn hab he
    exact ⟨H,Sel,⟨k,⟨b,hb⟩⟩,rfl⟩

#print axioms cdxUltra25_actual_parallel_nonempty_selected_puncture
end Poincare4DModern.Core
