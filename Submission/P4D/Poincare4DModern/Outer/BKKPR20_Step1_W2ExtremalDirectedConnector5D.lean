import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalDirectedAnnularFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An actual local directed 0/1 connecting orbit and its other incoming branch in the
shifted wall-trapped structure. The compact cutoff is produced in a uniformly
bounded annular height strip, not stipulated as geometric input. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- Turn opposite strict lower-sublevel colors in either directed descending
chamber into an actual finite isolated connector. The cut-off flow is
complete, has the original exact Morse charts, and supplies the compact
annular trap required for all forward/backward sphere transit proofs. -/
theorem exists_w2_directed_annular_colored_connector_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (Dg : W2DirectedMorseData5D S)
    (hspreadX : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve Dg.X_self γ a b → |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4)
    {n N : ℕ} (hWall : W2DirectedSlabWallSigns S n N Dg.X_self)
    (p q : CappedInterior U)
    {d A B A₀ B₀ ε Rp Rq sp sq : ℝ} (hε : 0 < ε)
    (hA : -(1/2:ℝ) < A) (hB : B < 11/2) (hA₀ : A₀ < A) (hB₀ : B < B₀)
    (hRp : 0 < Rp) (hRq : 0 < Rq) (hsp : 0 < sp) (hspRp : sp < Rp)
    (hsq : 0 < sq) (hsqRq : sq < Rq) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hpa : A < Dg.F_self p.1 - Rp^2) (hpq : Dg.F_self p.1 + Rp^2 < Dg.F_self q.1 - Rq^2)
    (hqb : Dg.F_self q.1 + Rq^2 < B)
    (hNocrit : ∀ z : CappedInterior U,
      |S.r_sm z.1 - S.r_sm p.1| < d+4+ε → A₀ < Dg.F_self z.1 → Dg.F_self z.1 < B₀ →
      IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z → z=p ∨ z=q)
    {φp φq : OpenPartialHomeomorph (CappedInterior U) Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp,
      Dg.F_self (φp.symm y).1 = Dg.F_self p.1 + morseQuad 0 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq,
      Dg.F_self (φq.symm y).1 = Dg.F_self q.1 + morseQuad 1 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp Dg.X_self.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq Dg.X_self.toFun y = morseGrad2 1 y)
    (hrball : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      |S.r_sm z.1 - S.r_sm p.1| ≤ d)
    (hchq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq,
      φq.symm y ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n N) (n+N))
    (C : Set {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hC : IsClopen C)
    (hpCdom : p ∈ {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hxCdom : φq.symm (insertCoord (0 : Fin 5) (0,σ*sq)) ∈
      {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hyCdom : φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq))) ∈
      {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hpC : ⟨p,hpCdom⟩ ∈ C)
    (hxC : ⟨φq.symm (insertCoord (0 : Fin 5) (0,σ*sq)),hxCdom⟩ ∈ C)
    (hyC : ⟨φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq))),hyCdom⟩ ∉ C)
    (hCb : ∀ z ∈ C, A < Dg.F_self z.1.1) :
    let M := CappedInterior U
    let F : M → ℝ := Dg.F_self ∘ Subtype.val
    let r : M → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r p| ≤ d+4 ∧ A ≤ F z ∧ F z ≤ B}
    let V := {z | |r z-r p| < d+4+ε ∧ A₀ < F z ∧ F z < B₀}
    let xp := φq.symm (insertCoord (0 : Fin 5) (0,σ*sq))
    let xn := φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq)))
    ∃ (Y : SmoothVectorField 5 M) (W K_cut : Set M) (Φ : ℝ → M → M) (u : Euc5) (T : ℝ),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = Dg.X_self.toFun z) ∧ (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, z ≠ p → z ≠ q → 0 < Dg.X_self.lieDeriv F z) ∧
      ((φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq) ⊆ W) ∧
      (∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
        ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) ∧
      ‖u‖=sp ∧ 0<T ∧ Φ T (φp.symm u)=xp ∧
      (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm u) ∈ W) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < Dg.X_self.lieDeriv F (Φ t (φp.symm u))) ∧
      (∃ T' > 0, (∀ t ∈ Set.Icc (-T') 0, Φ t xn ∈ W) ∧ F (Φ (-T') xn)=A) := by
  intro M F r K V xp xn
  obtain ⟨Y,W,K_cut,Φ,hK,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,⟨η,hη,hηrng,hYη⟩,
    hΦ0,hΦadd,hΦsm,hΦcurve,hnn,hpos,hspread,htrap⟩ :=
      exists_w2_directed_annular_band_cutoff_flow_5d S Dg hspreadX (r p) d A B A₀ B₀ ε hε hA hB hA₀ hB₀
  -- The bounded-spread adapter has exactly the same height, radius and field.
  change IsCompact K at hK
  change K ⊆ W at hKW
  change K_cut ⊆ V at hKcutV
  have hΦcont (t : ℝ) : Continuous (Φ t) := hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have hmono (z : M) : Monotone (fun t => F (Φ t z)) := by
    have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u z)) (Y.lieDeriv F (Φ t z)) t :=
      (hΦcurve z).hasDerivAt_comp isOpen_univ Dg.F_self_smooth_int (Set.mem_univ t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hnn _)
  have hOnly (z : M) (hz : z ∈ W) (hc : IsCriticalPt 5 F z) : z=p ∨ z=q :=
    hNocrit z (hKcutV (hWKcut hz)).1 (hKcutV (hWKcut hz)).2.1 (hKcutV (hWKcut hz)).2.2 hc
  have hXpos (z : M) (hz : z ∈ W) (hzp : z≠p) (hzq : z≠q) : 0 < Dg.X_self.lieDeriv F z :=
    (Dg.X_self_pos z).mpr (fun hc => (hOnly z hz hc).elim hzp hzq)
  let Balls := (φp.symm '' Metric.closedBall (0:Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0:Euc5) Rq)
  have hball (z : M) (hz : z ∈ Balls) : A < F z ∧ F z < B := by
    rcases hz with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · have hn : ‖y‖ ≤ Rp := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
      have hh := abs_le.mp (w2_abs_morseQuad_le_norm_sq 0 y)
      have hsq : ‖y‖^2 ≤ Rp^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0≤Rp+‖y‖)]
      change A < Dg.F_self (φp.symm y).1 ∧ Dg.F_self (φp.symm y).1 < B
      rw [hquadp y hy]
      constructor <;> linarith [hh.1,hh.2,sq_nonneg Rq]
    · have hn : ‖y‖ ≤ Rq := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
      have hh := abs_le.mp (w2_abs_morseQuad_le_norm_sq 1 y)
      have hsq : ‖y‖^2 ≤ Rq^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0≤Rq+‖y‖)]
      change A < Dg.F_self (φq.symm y).1 ∧ Dg.F_self (φq.symm y).1 < B
      rw [hquadq y hy]
      constructor <;> linarith [hh.1,hh.2,sq_nonneg Rp]
  have htrapBall (z : M) (hz : z ∈ Balls) (t : ℝ) (hlo : A ≤ F (Φ t z)) (hhi : F (Φ t z) ≤ B) : Φ t z ∈ K :=
    htrap z (hrball z hz) t hlo hhi
  have hBallW : Balls ⊆ W := by
    intro z hz
    have hh := htrapBall z hz 0 (by rw [hΦ0]; exact (hball z hz).1.le) (by rw [hΦ0]; exact (hball z hz).2.le)
    rw [hΦ0] at hh
    exact hKW hh
  have hmodelpY (y : Euc5) (hy : y ∈ Metric.closedBall (0:Euc5) Rp) : chartVec φp Y.toFun y = morseGrad2 0 y := by
    unfold chartVec
    rw [hYX _ (hBallW (Or.inl ⟨y,hy,rfl⟩))]
    exact hmodelp y hy
  have habs : |σ*sq| = sq := by rcases hσ with h|h <;> rw [h] <;> simp [abs_of_pos hsq]
  have hqpball : insertCoord (0 : Fin 5) (0,σ*sq) ∈ Metric.closedBall (0:Euc5) Rq := by
    apply Metric.ball_subset_closedBall
    apply mem_ball_zero_iff.mpr
    have hh := norm_insertCoord_le (0:Fin 5) (0:Euc4) (σ*sq)
    simp [habs] at hh
    exact hh.trans_lt hsqRq
  have hqnball : insertCoord (0 : Fin 5) (0,-(σ*sq)) ∈ Metric.closedBall (0:Euc5) Rq := by
    apply Metric.ball_subset_closedBall
    apply mem_ball_zero_iff.mpr
    have hh := norm_insertCoord_le (0:Fin 5) (0:Euc4) (-(σ*sq))
    simp [habs] at hh
    exact hh.trans_lt hsqRq
  have hxpball : xp ∈ Balls := Or.inr ⟨_,hqpball,rfl⟩
  have hxnball : xn ∈ Balls := Or.inr ⟨_,hqnball,rfl⟩
  let Wc := {z : M | z.1 ∈ slabWindow S n N}
  let Kc := K ∩ Wc
  have hKc : IsCompact Kc := hK.inter_right ((isClosed_slabWindow S n N).preimage continuous_subtype_val)
  have hWc (z : M) (hz : z ∈ ({xp,xn} : Set M)) : z ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n N) (n+N) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hchq _ hqpball
    · exact hchq _ hqnball
  have htrapC (z : M) (hz : z ∈ ({xp,xn} : Set M)) (t : ℝ) (ht : 0≤t) (hlo : A≤F (Φ (-t) z)) : Φ (-t) z ∈ Kc := by
    have hzb : z ∈ Balls := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl <;> assumption
    have hhi := hmono z (neg_nonpos.mpr ht)
    change F (Φ (-t) z) ≤ F (Φ 0 z) at hhi
    rw [hΦ0] at hhi
    refine ⟨htrapBall z hzb (-t) hlo (hhi.trans (hball z hzb).2.le),?_⟩
    have hch := w2_scaled_directed_flow_descending_chamber_5d S Dg hWall Y η (fun z => (hηrng z).1) hYη Φ hΦ0 hΦcurve z (hWc z hz) t ht
    apply (mem_slabWindow_iff_mem_closedWallWindow S n N _).mpr
    cases hl : slabWindowLo n N <;> simp only [hl,openWallWindow,closedWallWindow] at hch ⊢
    · exact (show S.r_sm (Φ (-t) z).1 < S.slabCut (n+N) from hch).le
    · exact ⟨hch.1.le,hch.2.le⟩
  obtain ⟨hlim,T',hT',hT'Wc,hT'A⟩ := w2_backward_pair_of_opposite_colors_5d Y F Dg.F_self_smooth_int hnn
    Φ hΦ0 hΦadd hΦcont hΦcurve hKc (fun _ hz => hz.2)
    (fun z hz hc => hpos z (hKW hz.1) hc) p q xp xn rfl
    (fun z hz hc => hOnly z (hKW hz.1) hc) (hball xp hxpball).1 (hball xn hxnball).1
    htrapC hpCdom hxCdom hyCdom C hC hpC hxC hyC hCb
  have hxpheight : F xp = F q - sq^2 := by
    change Dg.F_self (φq.symm (insertCoord (0:Fin 5) (0,σ*sq))).1 = Dg.F_self q.1-sq^2
    rw [hquadq _ hqpball,w2_morseQuad_one_eq_drop,dropCoord_insertCoord,norm_zero,insertCoord_apply_same]
    rcases hσ with h|h <;> rw [h] <;> ring
  have hxf : F p+sp^2 < F xp := by
    rw [hxpheight]
    change Dg.F_self p.1+sp^2 < Dg.F_self q.1-sq^2
    nlinarith [mul_pos (sub_pos.mpr hspRp) (by positivity : 0<Rp+sp),
      mul_pos (sub_pos.mpr hsqRq) (by positivity : 0<Rq+sq)]
  obtain ⟨u,T,hu,hT,hconn,hconnW⟩ := w2_backward_min_limit_meets_outgoing_sphere_5d Y F Dg.F_self_smooth_int hnn
    Φ hΦ0 hΦadd hΦcurve hlim hφpma hsp hspRp hpcb hp hquadp hmodelpY hxf
    (a := A) (by change A ≤ Dg.F_self p.1 + sp^2; linarith [sq_nonneg Rp,sq_nonneg sp]) W (fun t ht hlo => hKW (htrapC xp (by simp) t ht hlo).1)
  have huB : u ∈ Metric.closedBall (0:Euc5) Rp := Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (by rw [hu]; exact hspRp))
  have hminquad : morseQuad 0 5 u = ‖u‖^2 := by unfold morseQuad; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs,sq_abs]
  have huheight : F (φp.symm u) = F p+sp^2 := by
    change Dg.F_self (φp.symm u).1 = Dg.F_self p.1+sp^2
    rw [hquadp _ huB,hminquad,hu]
  refine ⟨Y,W,K_cut,Φ,u,T,hK,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,hΦ0,hΦadd,hΦsm,hΦcurve,hnn,hXpos,
    hBallW,htrapBall,hu,hT,hconn,hconnW,?_,?_⟩
  · intro t ht
    apply hXpos _ (hconnW _ ht)
    · intro he
      have hh := hmono (φp.symm u) ht.1
      change F (Φ 0 (φp.symm u)) ≤ F (Φ t (φp.symm u)) at hh
      rw [hΦ0,huheight,he] at hh
      nlinarith [sq_pos_of_pos hsp]
    · intro he
      have hh := hmono (φp.symm u) ht.2
      change F (Φ t (φp.symm u)) ≤ F (Φ T (φp.symm u)) at hh
      rw [hconn,hxpheight,he] at hh
      nlinarith [sq_pos_of_pos hsq]
  · refine ⟨T',hT',?_,hT'A⟩
    intro t ht
    have hnT : 0 ≤ -t := neg_nonneg.mpr ht.2
    have hlo := hmono xn ht.1
    change F (Φ (-T') xn) ≤ F (Φ t xn) at hlo
    rw [hT'A] at hlo
    have hh := htrapC xn (by simp) (-t) hnT (by simpa only [neg_neg] using hlo)
    simpa only [neg_neg] using hKW hh.1

#print axioms exists_w2_directed_annular_colored_connector_5d

end Poincare4DModern.Outer
