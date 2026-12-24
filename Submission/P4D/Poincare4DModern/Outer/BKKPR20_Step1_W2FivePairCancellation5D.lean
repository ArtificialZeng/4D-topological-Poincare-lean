import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2FivePairPreparation5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalDirectedConnector5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalRotatedSphereTransits5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2PrimarySlabConnector5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ReverseWallSafeCancelAssembly5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Cancel the actual prepared original maximum and index-four saddle in
reflected height. The actual connector reverses to the original positive
field, so its entire length stays away from the thick walls. Reflect the
raw cancellation back into the original height orientation. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

set_option maxHeartbeats 1800000 in
/-- Realize compact Milnor cancellation of the genuinely prepared 0/1 pair,
without altering walls or other critical data. The support obeys the fixed
radius bound needed for the locally finite enumeration of critical points. -/
theorem w2_cancel_prepared_five_pair
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (B : W2PreparedFivePair5D S p) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p := by
  classical
  let M := CappedInterior U
  let Dg := W2DirectedMorseData5D.reverse S
  let F : M → ℝ := Dg.F_self ∘ Subtype.val
  have hFsm : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F := Dg.F_self_smooth_int
  have hXnn (z : M) : 0 ≤ S.X_self.neg.lieDeriv F z := by
    by_cases hc : IsCriticalPt 5 F z
    · have hz : mfderivReal 5 F z = 0 := (mfderivReal_eq_zero_iff 5 F z).mpr hc
      change 0 ≤ mfderivReal 5 F z (S.X_self.neg.toFun z)
      simp [hz]
    · exact ((Dg.X_self_pos z).mpr hc).le
  let sp : ℝ := B.rp/8
  have hspp : 0 < sp := by dsimp [sp]; linarith [B.rp_pos]
  have hsp4 : sp < B.rp/4 := by dsimp [sp]; linarith [B.rp_pos]
  let Dom := {x : M | x.1 ∈ slabWindow S B.n B.R ∧ 5-S.F_self x.1 < 5-S.F_self B.q.1}
  obtain ⟨σ,hσ,hxDom,hyDom,hxColor,hyColor⟩ :
      ∃ (σ : ℝ) (_ : σ=1 ∨ σ= -1)
        (hx : B.φq.symm (insertCoord (0 : Fin 5) (0,σ*B.sq)) ∈ Dom)
        (hy : B.φq.symm (insertCoord (0 : Fin 5) (0,-(σ*B.sq))) ∈ Dom),
        (⟨B.φq.symm (insertCoord (0 : Fin 5) (0,σ*B.sq)),hx⟩ : Dom) ∈ B.C ∧
        (⟨B.φq.symm (insertCoord (0 : Fin 5) (0,-(σ*B.sq))),hy⟩ : Dom) ∉ B.C := by
    rcases B.opposite with h | h
    · refine ⟨1,Or.inl rfl,?_,?_,?_,?_⟩
      · simpa only [one_mul,←w2_single_eq_insertCoord_5d] using B.plus_dom
      · simpa only [one_mul,←w2_single_eq_insertCoord_5d] using B.minus_dom
      · simpa only [one_mul,←w2_single_eq_insertCoord_5d] using h.1
      · simpa only [one_mul,←w2_single_eq_insertCoord_5d] using h.2
    · refine ⟨-1,Or.inr rfl,?_,?_,?_,?_⟩
      · simpa only [neg_mul,one_mul,←w2_single_eq_insertCoord_5d] using B.minus_dom
      · simpa only [neg_mul,one_mul,neg_neg,←w2_single_eq_insertCoord_5d] using B.plus_dom
      · simpa only [neg_mul,one_mul,←w2_single_eq_insertCoord_5d] using h.1
      · simpa only [neg_mul,one_mul,neg_neg,←w2_single_eq_insertCoord_5d] using h.2
  obtain ⟨Y,W,Kcut,Φ,u,Tc,hK,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,
    hΦ0,hΦadd,hΦsm,hΦcurve,hYnn,hXpos,hBallsW,htrap,hu,hTc,hconn,hconnW,hconnPos,hother⟩ :=
      exists_w2_directed_annular_colored_connector_5d S Dg
        (w2_directed_reverse_spread S) (w2_directed_reverse_wall_signs S B.odd) p B.q
        (d := 5) (ε := 1) (by norm_num)
        B.A_bound B.B_bound B.A₀_lt B.B₀_gt B.rp_pos B.rq_pos hspp
        (by linarith [hsp4,B.rp_pos]) B.sq_pos (by linarith [B.sq_small,B.rq_pos])
        σ hσ (B.A_lt.trans B.a_gap) B.pq_gap (B.b_gap.trans B.B_lt)
        (fun z hz hlo hhi hc => B.only z (hz.trans (by norm_num)) hlo hhi ((w2_reverse_crit_iff S z).mp hc))
        B.φp_ma B.φq_ma B.φp_ball B.φq_ball B.φp_zero B.φq_zero
        B.quad_p B.quad_q B.model_p B.model_q B.balls_radius
        (fun y hy => B.balls_ch (Or.inr ⟨y,hy,rfl⟩))
        B.C B.C_clopen B.p_dom hxDom hyDom B.p_color hxColor hyColor B.C_lower
  let K : Set M := {z | |S.r_sm z.1-S.r_sm p.1| ≤ (5:ℝ)+4 ∧ B.A ≤ F z ∧ F z ≤ B.B}
  let V : Set M := {z | |S.r_sm z.1-S.r_sm p.1| < (5:ℝ)+4+1 ∧ B.A₀ < F z ∧ F z < B.B₀}
  change IsCompact K at hK
  change K ⊆ W at hKW
  change Kcut ⊆ V at hKcutV
  have hOnlyW (z : M) (hz : z ∈ W) (hc : IsCriticalPt 5 F z) : z=p ∨ z=B.q := by
    have hv := hKcutV (hWKcut hz)
    exact B.only z (hv.1.trans (by norm_num)) hv.2.1 hv.2.2 ((w2_reverse_crit_iff S z).mp hc)
  have hposY (z : M) (hz : z ∈ K) (hc : ¬ IsCriticalPt 5 F z) : 0 < Y.lieDeriv F z := by
    unfold SmoothVectorField.lieDeriv
    rw [hYX z (hKW hz)]
    exact (Dg.X_self_pos z).mpr hc
  have hφpW : B.φp.symm '' Metric.closedBall (0:Euc5) B.rp ⊆ W :=
    fun _ h => hBallsW (Or.inl h)
  have hφqW : B.φq.symm '' Metric.closedBall (0:Euc5) B.rq ⊆ W :=
    fun _ h => hBallsW (Or.inr h)
  have hmodelpY (y : Euc5) (hy : y ∈ Metric.closedBall (0:Euc5) B.rp) :
      chartVec B.φp Y.toFun y = morseGrad2 0 y := by
    unfold chartVec
    rw [hYX _ (hφpW ⟨y,hy,rfl⟩)]
    exact B.model_p y hy
  have hmodelqY (y : Euc5) (hy : y ∈ Metric.closedBall (0:Euc5) B.rq) :
      chartVec B.φq Y.toFun y = morseGrad2 1 y := by
    unfold chartVec
    rw [hYX _ (hφqW ⟨y,hy,rfl⟩)]
    exact B.model_q y hy
  let vp : Euc5 := sp⁻¹ • u
  let vq : Euc5 := EuclideanSpace.single (0 : Fin 5) σ
  have hvp : ‖vp‖ = 1 := by
    rw [show vp = sp⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hspp),hu]
    exact inv_mul_cancel₀ hspp.ne'
  have hσabs : |σ| = 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hvq : ‖vq‖ = 1 := by
    rw [show vq = EuclideanSpace.single (0:Fin 5) σ from rfl,PiLp.norm_single,Real.norm_eq_abs]
    exact hσabs
  have hspu : sp • vp = u := by
    rw [show vp = sp⁻¹ • u from rfl,smul_smul,mul_inv_cancel₀ hspp.ne',one_smul]
  have hsqv : B.sq • vq = insertCoord (0 : Fin 5) (0,σ*B.sq) := by
    rw [←w2_single_eq_insertCoord_5d]
    ext i
    by_cases hi : i = 0
    · subst i
      simp [vq,PiLp.single_apply,mul_comm]
    · simp [vq,PiLp.single_apply,hi]
  have hvq_block (i : Fin 5) (hi : 0 < i.1) : vq i = 0 := by
    have hne : i ≠ (0:Fin 5) := by intro h; subst i; omega
    simp [vq,PiLp.single_apply,hne]
  have hconnvp : Φ Tc (B.φp.symm (sp • vp)) =
      B.φq.symm (insertCoord (0 : Fin 5) (0,σ*B.sq)) := by rwa [hspu]
  obtain ⟨hTo,hTopp,hToq,hotherA⟩ := hother
  obtain ⟨hSu_p,hSu_q,hSs_q,hSs_p⟩ := w2_01_rotated_pair_sphere_transits_5d
    Y F hFsm hYnn Φ hΦ0 hΦadd
    (fun t => hΦsm.continuous.comp (continuous_const.prodMk continuous_id)) hΦcurve
    hK hKW hposY p B.q (fun z hz hc => hOnlyW z (hKW hz) hc)
    B.φp_ma B.φq_ma B.rp_pos B.rq_pos hspp hsp4 B.sq_pos B.sq_small
    B.A_lt B.B_lt B.a_gap B.pq_gap B.b_gap
    B.φp_ball B.φq_ball B.φp_zero B.φq_zero B.quad_p B.quad_q
    hmodelpY hmodelqY vp hvp σ hσ hconnvp ⟨hTo,hTopp,hotherA⟩ htrap
  -- The actual connecting trajectory is positive-collinear for the original
  -- field on the entire compact segment, not merely for its cutoff.
  let γ : ℝ → M := fun t => Φ t (B.φp.symm u)
  have hγcol : IsPosCollinearCurve S.X_self.neg γ 0 Tc := by
    refine ⟨(hΦcurve _).1.mono (Set.subset_univ _),fun t ht => ⟨1,zero_lt_one,?_⟩⟩
    intro e he hte
    have hh := (hΦcurve (B.φp.symm u)).2 t (Set.mem_univ _) e he hte
    have hcv : chartVec e Y.toFun (e (γ t)) = chartVec e S.X_self.neg.toFun (e (γ t)) := by
      change mfderiv (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) e (e.symm (e (γ t))) (Y.toFun (e.symm (e (γ t)))) =
        mfderiv (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) e (e.symm (e (γ t))) (S.X_self.neg.toFun (e.symm (e (γ t))))
      rw [e.left_inv hte,hYX _ (hconnW t ⟨ht.1.le,ht.2.le⟩)]
      rfl
    change HasDerivAt (fun τ => e (γ τ)) (chartVec e Y.toFun (e (γ t))) t at hh
    rw [hcv] at hh
    simpa only [one_smul] using hh
  have huB : u ∈ Metric.closedBall (0:Euc5) B.rp :=
    Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (by rw [hu]; linarith [hsp4,B.rp_pos]))
  have hqB : insertCoord (0 : Fin 5) (0,σ*B.sq) ∈ Metric.closedBall (0:Euc5) B.rq := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hh := norm_insertCoord_le (0:Fin 5) (0:Euc4) (σ*B.sq)
    rw [norm_zero,zero_add,abs_mul,hσabs,one_mul,abs_of_pos B.sq_pos] at hh
    exact hh.trans (by linarith [B.sq_small,B.rq_pos])
  have hγ0 : γ 0 = B.φp.symm u := hΦ0 _
  have hγT : γ Tc = B.φq.symm (insertCoord (0 : Fin 5) (0,σ*B.sq)) := hconn
  have h0slab : γ 0 ∈ slabO1 S.r_sm S.slabCut B.n := by
    rw [hγ0]
    exact B.p_ball_primary ⟨u,huB,rfl⟩
  have hTslab : γ Tc ∈ slabO1 S.r_sm S.slabCut B.mq := by
    rw [hγT]
    exact B.q_ball_primary ⟨_,hqB,rfl⟩
  -- Reverse the connector time to the original positive field. On an odd
  -- primary slab the reflected chamber is already one slab. On an even
  -- slab the original positive curve traps backward from its marked max.
  let γr : ℝ → M := fun t => γ (0+Tc-t)
  have hγr : IsPosCollinearCurve S.X_self γr 0 Tc := isPosCollinearCurve_neg_reverse hγcol
  have hγr0 : γr 0 = γ Tc := by simp [γr]
  have hγrT : γr Tc = γ 0 := by simp [γr]
  have hm : B.mq = B.n := by
    rcases Nat.even_or_odd B.n with hn | hn
    · have hback := w2_even_primary_backward_trap S S.X_self S.X_self_walls hn hTc.le hγr
        (by rw [hγrT];exact h0slab) 0 ⟨le_rfl,hTc.le⟩
      rw [hγr0] at hback
      by_contra hne
      exact Set.disjoint_left.mp (slabO1_pairwise_disjoint S.slabCut_strictMono hne) hTslab hback
    · have hR : B.R = 0 := by
        obtain ⟨k,hk⟩ := hn
        obtain ⟨l,hl⟩ := B.odd
        have hle := B.R_le
        omega
      have hq_n := w2_critical_in_open_slabWindow S B.q_crit B.q_ch
      have hlo : slabWindowLo B.n 0 = slabLo1 B.n := by
        cases h : B.n <;> simp [slabWindowLo,slabLo1,h]
      rw [hR,Nat.add_zero,hlo] at hq_n
      by_contra hne
      exact Set.disjoint_left.mp (slabO1_pairwise_disjoint S.slabCut_strictMono hne) B.q_primary hq_n
  have h0W : γ 0 ∈ w2WallFree S := by rw [hγ0]; exact B.balls_wallFree (Or.inl ⟨u,huB,rfl⟩)
  have hTW : γ Tc ∈ w2WallFree S := by rw [hγT]; exact B.balls_wallFree (Or.inr ⟨_,hqB,rfl⟩)
  have hTn : γ Tc ∈ slabO1 S.r_sm S.slabCut B.n := by rwa [hm] at hTslab
  have hγrWall : ∀ t ∈ Set.Icc 0 Tc, γr t ∈ w2WallFree S :=
    w2_same_primary_segment_avoids_walls S S.X_self S.X_self_walls hTc.le hγr
      (by rw [hγr0]; exact hTn) (by rw [hγrT]; exact h0slab)
      (by rw [hγr0]; exact hTW) (by rw [hγrT]; exact h0W)
  have hγWall : ∀ t ∈ Set.Icc 0 Tc, γ t ∈ w2WallFree S := by
    intro t ht
    have hh := hγrWall (Tc-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have he : γr (Tc-t) = γ t := by dsimp [γr]; congr 1 <;> ring
    rwa [he] at hh
  obtain ⟨g,Ynew,Ksupp,hg,hKsupp,hKsuppW,hKheight,hgout,hYnewout,hYposW,hnoCrit,
    hLieout,hNN,hPos,hMorse,Kfield,hKfield,hKfieldV,hKfieldK,hYfield⟩ :=
      w2_exists_local_milnor_cancellation_rotated_preserving_field_5d hFsm hW hKcut hYX hYzero
        hΦ0 hΦadd hΦsm hΦcurve (k := (0 : Fin 5))
        B.rp_pos B.rq_pos hspp hsp4 B.sq_pos B.sq_small hTc
        B.a_gap B.pq_gap B.b_gap (fun x _ => hXnn x) hXpos
        B.φp_ma B.φq_ma B.φp_ball B.φq_ball B.φp_zero B.φq_zero hφpW hφqW
        B.balls_disjoint B.quad_p B.quad_q B.model_p B.model_q
        (v_p := vp) (v_q := vq) hvp hvq (fun i hi => by omega) hvq_block
        (by rw [hspu]; exact hconnW) (by rw [hspu,hsqv]; exact hconn)
        (by rw [hspu]; exact hconnPos)
        (fun _ _ L _ _ _ _ _ _ w _ h => w2_indexZero_poincare_transverse L w h)
        hSu_p hSu_q hSs_q hSs_p
        (w2WallFree S) (isOpen_w2WallFree S)
        (fun _ h => B.balls_wallFree (Or.inl h)) (fun _ h => B.balls_wallFree (Or.inr h))
        (by rw [hspu]; exact hγWall)
  obtain ⟨T,C',hw,hr,hcuts,hδ,hi,hDistinct,hFeq,hXeq,hOut,hFieldOut,hcrit,_⟩ :=
    w2_wallTrapped_of_reverse_wallSafe_cancellation_5d S C hd W Ksupp Kfield hW hKsupp hKsuppW
      hKfield hKfieldK (fun x hx => hKfieldV hx) g Ynew hg hgout hYfield hnoCrit (hMorse Dg.F_self_isMorse)
      (fun x => hNN x (hXnn x)) (fun x => hPos x Dg.X_self_pos)
  have hpW : p ∈ W := by
    rw [←B.φp_zero]
    exact hφpW ⟨0,Metric.mem_closedBall_self B.rp_pos.le,rfl⟩
  refine ⟨T,C',Ksupp,hKsupp,?_,hw,hr,hcuts,hδ,hi,hDistinct,hOut,
    fun x hx => ((hcrit x).mp hx).1,fun hx => ((hcrit p).mp hx).2 hpW⟩
  intro x hx
  have hh := (hKcutV (hWKcut (hKsuppW hx))).1
  change |S.r_sm x.1-S.r_sm p.1| < (5:ℝ)+4+1 at hh
  linarith

/-- A single marked original maximum can be eliminated by a compact
radius-twelve wall-safe edit. This is the actual upper local move used
in the locally finite decreasing-critical-set iteration. -/
theorem w2_eliminate_one_five_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hground : W2AscendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hi : (S.critIdx p).1 = 5) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p := by
  obtain ⟨S₁,C₁,K₁,hK₁,hK₁r,hW₁,hr₁,hcut₁,hwall₁,hi₁,hd₁,hcrit₁,hout₁,⟨B⟩⟩ :=
    w2_exists_prepared_five_pair S C hd hground hδ p hp hi
  obtain ⟨T,C',K₂,hK₂,hK₂r,hW₂,hr₂,hcut₂,hwall₂,hi₂,hd₂,hout₂,hcrit₂,hgone⟩ :=
    w2_cancel_prepared_five_pair S₁ C₁ hd₁ p B
  refine ⟨T,C',K₁ ∪ K₂,hK₁.union hK₂,?_,hW₂.trans hW₁,hr₂.trans hr₁,hcut₂.trans hcut₁,
    hwall₂.trans hwall₁,hi₂.trans hi₁,hd₂,?_,fun x hx => (hcrit₁ x).mp (hcrit₂ x hx),hgone⟩
  · intro x hx
    rcases hx with hx|hx
    · exact hK₁r x hx
    · have h := hK₂r x hx
      rwa [hr₁] at h
  · intro x hx
    have h₁ := hout₁ x (fun h => hx (Or.inl h))
    have h₂ := hout₂ x (fun h => hx (Or.inr h))
    exact ⟨h₂.1.trans h₁.1,h₂.2.trans h₁.2⟩

#print axioms w2_cancel_prepared_five_pair
#print axioms w2_eliminate_one_five_wallTrapped
end Poincare4DModern.Outer
