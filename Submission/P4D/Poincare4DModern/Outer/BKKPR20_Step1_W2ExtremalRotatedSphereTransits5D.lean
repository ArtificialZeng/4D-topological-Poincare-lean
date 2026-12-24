import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalDirectedConnector5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The four Milnor sphere-transit requirements at an isolated 0/1 pair
follow from the one actual joining trajectory and the other incoming branch
reaching a lower level. No general-position assumptions remain for k=0. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators
private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- The exact cancelling-pair sphere transits in an isolated compact height
trap, using any chosen unit outgoing ray and either signed incoming ray. The buffer levels A<a and b<B ensure strict inequalities in
Milnor's hypotheses rather than merely hitting a regular endpoint level. -/
theorem w2_01_rotated_pair_sphere_transits_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (p q : M) (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z=p ∨ z=q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq sp sq A a b B Tc : ℝ}
    (hRp : 0 < Rp) (hRq : 0 < Rq) (hsp : 0 < sp) (hspRp : sp < Rp/4)
    (hsq : 0 < sq) (hsqRq : sq < Rq/5)
    (hA : A < a) (hB : b < B)
    (hpa : a < F p - Rp^2) (hpq : F p + Rp^2 < F q - Rq^2) (hqb : F q + Rq^2 < b)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, F (φq.symm y) = F q + morseQuad 1 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (vp : Euc5) (hvp : ‖vp‖=1) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hconn : Φ Tc (φp.symm (sp • vp)) = φq.symm (insertCoord (0 : Fin 5) (0,σ*sq)))
    (hother : ∃ T > 0, F (Φ (-T) (φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq))))) = A)
    (htrap : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) :
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      (∀ i : Fin 5, i.1 < 0 → y i = 0) → y ≠ (3*Rp/4) • vp →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm y) ∈ W) ∧ b < F (Φ T (φp.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      (∀ i : Fin 5, i.1 < 1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φq.symm y) ∈ W) ∧ b < F (Φ T (φq.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      (∀ i : Fin 5, 0 < i.1 → y i = 0) →
      y ≠ (3*Rq/4) • EuclideanSpace.single (0 : Fin 5) σ →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φq.symm y) ∈ W) ∧ F (Φ (-T) (φq.symm y)) < a) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      (∀ i : Fin 5, 0 ≤ i.1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φp.symm y) ∈ W) ∧ F (Φ (-T) (φp.symm y)) < a) := by
  have hmono (z : M) : Monotone (fun t => F (Φ t z)) := by
    have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u z)) (X.lieDeriv F (Φ t z)) t :=
      (hΦcurve z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hXnn _)
  have hv (z : Euc4) : projV4 (0 : Fin 5) z = z := by ext i; simp [projV4_apply]
  have hminquad (z : Euc5) : morseQuad 0 5 z = ‖z‖^2 := by
    unfold morseQuad; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs,sq_abs]
  have hsphere (R : ℝ) (hR : 0 < R) (y : Euc5) (hy : y ∈ Metric.sphere (0 : Euc5) (3*R/4)) :
      ‖y‖=3*R/4 ∧ y ∈ Metric.ball (0:Euc5) R ∧ y ≠ 0 := by
    have hn : ‖y‖ = 3*R/4 := by simpa [Metric.mem_sphere,dist_zero_right] using hy
    refine ⟨hn,mem_ball_zero_iff.mpr (by rw [hn]; linarith),?_⟩
    intro hz; rw [hz,norm_zero] at hn; linarith
  have hheight (j : ℕ) (u : Euc5) (R:ℝ) (hR : 0 < R) (h : ‖u‖ ≤ R) :
      -R^2 ≤ morseQuad j 5 u ∧ morseQuad j 5 u ≤ R^2 := by
    have hh := (abs_le.mp (w2_abs_morseQuad_le_norm_sq j u))
    have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ R+‖u‖)]
    constructor <;> linarith [hh.1,hh.2]
  have hpq' : F p + Rp^2 < F q := by linarith [sq_nonneg Rq]
  have hpa' : A < F p := by linarith [sq_nonneg Rp]
  have hqb' : F q < B := by linarith [sq_nonneg Rq]
  have hpB : F p < B := by linarith [sq_nonneg Rp,sq_nonneg Rq]
  have hballp (y : Euc5) (hy : y ∈ Metric.closedBall (0:Euc5) Rp) : A < F (φp.symm y) ∧ F (φp.symm y) < B := by
    rw [hquadp y hy]; have hh := hheight 0 y Rp hRp (by simpa [Metric.mem_closedBall,dist_zero_right] using hy)
    constructor <;> linarith [hh.1,hh.2,sq_nonneg Rp,sq_nonneg Rq]
  have hballq (y : Euc5) (hy : y ∈ Metric.closedBall (0:Euc5) Rq) : A < F (φq.symm y) ∧ F (φq.symm y) < B := by
    rw [hquadq y hy]; have hh := hheight 1 y Rq hRq (by simpa [Metric.mem_closedBall,dist_zero_right] using hy)
    constructor <;> linarith [hh.1,hh.2,sq_nonneg Rp,sq_nonneg Rq]
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy _ hnot
    obtain ⟨hyn,hY,hYne⟩ := hsphere Rp hRp y hy
    have hYc := Metric.ball_subset_closedBall hY
    have hYb := hballp y hYc
    let x := φp.symm y
    let u := sp • vp
    have hu : ‖u‖=sp := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hsp,hvp]
    have huBall : u ∈ Metric.ball (0:Euc5) Rp := mem_ball_zero_iff.mpr (by rw [hu]; linarith)
    have hxnp : x ≠ p := by
      intro he
      exact hYne (φp.symm.injOn (hpcb hYc) (hpcb (Metric.mem_closedBall_self hRp.le)) (he.trans hp.symm))
    have hxf : F x = F p+‖y‖^2 := by rw [show x=φp.symm y from rfl,hquadp y hYc,hminquad]
    have hxnq : x ≠ q := by
      intro he
      have hn := mem_ball_zero_iff.mp hY
      rw [he] at hxf
      nlinarith [mul_pos (sub_pos.mpr hn) (by positivity : 0<Rp+‖y‖)]
    have hheightAll (t : ℝ) : F p ≤ F (Φ t x) := by
      rcases le_total 0 t with ht|ht
      · have hh := hmono x ht
        change F (Φ 0 x) ≤ F (Φ t x) at hh
        rw [hΦ0,hxf] at hh
        linarith [sq_nonneg ‖y‖]
      · have hray := w2_exact_indexZero_backward_ray_5d X Φ hΦ0 hΦcurve hφpma hRp hpcb hmodelp y hY t ht
        have hnorm : Real.exp (2*t) • y ∈ Metric.closedBall (0:Euc5) Rp := by
          apply Metric.ball_subset_closedBall
          apply mem_ball_zero_iff.mpr
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans_lt (mem_ball_zero_iff.mp hY)
        change F p ≤ F (Φ t (φp.symm y))
        rw [hray,hquadp _ hnorm,hminquad]
        linarith [sq_nonneg ‖Real.exp (2*t) • y‖]
    have havoidJoin (t : ℝ) : Φ t x ≠ φq.symm (insertCoord (0:Fin 5) (0,σ*sq)) := by
      intro he
      have hh := congrArg (Φ (-Tc)) (he.trans hconn.symm)
      rw [hΦadd,hΦadd,neg_add_cancel,hΦ0] at hh
      obtain ⟨c,hc,heq⟩ := w2_indexZero_same_orbit_same_ray_5d X Φ hΦ0 hΦadd hΦcurve
        hφpma hRp hpcb hmodelp hY huBall (by simpa [x,u] using hh)
      have hN := congrArg norm heq
      rw [hyn,norm_smul,Real.norm_eq_abs,abs_of_pos hc,hu] at hN
      apply hnot
      rw [heq,show u=sp • vp from rfl,smul_smul,←hN]
    have havoidOther (t : ℝ) : Φ t x ≠ φq.symm (insertCoord (0:Fin 5) (0,-(σ*sq))) := by
      intro he
      obtain ⟨v,_,hv⟩ := hother
      rw [←he,hΦadd] at hv
      have hh := hheightAll (-v+t)
      linarith [hv]
    have havoid (t : ℝ) : Φ t x ≠ φq.symm (EuclideanSpace.single (0:Fin 5) sq) ∧
        Φ t x ≠ φq.symm (EuclideanSpace.single (0:Fin 5) (-sq)) := by
      rw [w2_single_eq_insertCoord_5d,w2_single_eq_insertCoord_5d]
      rcases hσ with h|h
      · exact ⟨by simpa [h] using havoidJoin t,by simpa [h] using havoidOther t⟩
      · exact ⟨by simpa [h] using havoidOther t,by simpa [h] using havoidJoin t⟩
    have hT (t:ℝ) (ht:0≤t) (hFb : F (Φ t x) ≤ B) :=
      htrap _ (Or.inl ⟨y,hYc,rfl⟩) t
        (hpa'.le.trans (hheightAll t)) hFb
    obtain ⟨T,hT0,hTW,hTB⟩ := w2_forward_transit_avoiding_01_branches_5d hF X hXnn Φ hΦ0 hΦadd hΦcont hΦcurve
      hK hKW hpos p q x hxnp hxnq honly hφpma hφqma hRp hRq hpcb hqcb hp hq hquadp hmodelp hmodelq
      sq hsq (by linarith) havoid hYb.2 hT
    exact ⟨T,hT0,hTW,by rw [hTB]; exact hB⟩
  · intro y hy hposCoord
    have hy0 : y (0:Fin 5)=0 := hposCoord 0 (by decide)
    obtain ⟨_,hY,hYne⟩ := hsphere Rq hRq y hy
    have hYc := Metric.ball_subset_closedBall hY
    have hYb := hballq y hYc
    have hdrop : dropCoord (0 : Fin 5) y ≠ 0 := by
      intro hh
      have he := insertCoord_dropCoord (0 : Fin 5) y
      rw [hh,hy0] at he
      exact hYne (by simpa [show insertCoord (0 : Fin 5) ((0:Euc4),(0:ℝ)) = (0:Euc5) from map_zero _] using he.symm)
    have hqY : F q < F (φq.symm y) := by
      rw [hquadq y hYc,w2_morseQuad_one_eq_drop,hy0]
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hdrop)]
    have hpY : F p < F (φq.symm y) := (by linarith [sq_nonneg Rp,sq_nonneg Rq] : F p < F q).trans hqY
    have hT (t:ℝ) (ht:0≤t) (hFb : F (Φ t (φq.symm y)) ≤ B) :=
      htrap _ (Or.inr ⟨y,hYc,rfl⟩) t
        (hYb.1.le.trans (by have hh := hmono (φq.symm y) ht; simpa [hΦ0] using hh)) hFb
    obtain ⟨T,hT0,hTW,hTB⟩ := w2_forward_transit_above_critical_trap_5d hF X hXnn Φ hΦ0 hΦadd
      hΦcont hΦcurve hK hKW hpos (φq.symm y) hYb.2 hT (by
        intro z hz hc
        rcases honly z hz hc with h|h
        · simpa [h] using hpY
        · simpa [h] using hqY)
    exact ⟨T,hT0,hTW,by rw [hTB]; exact hB⟩
  · intro y hy hstable' hnot
    obtain ⟨hYn,hY,hYne⟩ := hsphere Rq hRq y hy
    have hYc := Metric.ball_subset_closedBall hY
    have hYb := hballq y hYc
    have hvy : dropCoord (0:Fin 5) y=0 := by
      ext i
      change y ((0:Fin 5).succAbove i)=0
      apply hstable'
      have hi := Fin.succAbove_ne (0:Fin 5) i
      exact Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hyeq : y = insertCoord (0 : Fin 5) (0,y (0 : Fin 5)) := by
      have he := insertCoord_dropCoord (0 : Fin 5) y; rw [hvy] at he; exact he.symm
    have hN : (3*Rq/4)^2 = (y (0 : Fin 5))^2 := by
      calc
        (3*Rq/4)^2 = ‖y‖^2 := by rw [hYn]
        _ = ‖insertCoord (0 : Fin 5) (0,y (0 : Fin 5))‖^2 := congrArg (fun z : Euc5 => ‖z‖^2) hyeq
        _ = (y (0 : Fin 5))^2 := by rw [norm_sq_insertCoord]; simp
    have hyaxis (c : ℝ) (hc : y (0:Fin 5)=c) : y = EuclideanSpace.single (0:Fin 5) c := by
      rw [w2_single_eq_insertCoord_5d,←hc]; exact hyeq
    have hYa : y (0:Fin 5) = -(σ*(3*Rq/4)) := by
      have hAlt : y (0:Fin 5)=3*Rq/4 ∨ y (0:Fin 5)= -(3*Rq/4) := by
        have hm : (y (0:Fin 5)-3*Rq/4)*(y (0:Fin 5)+3*Rq/4)=0 := by nlinarith
        rcases mul_eq_zero.mp hm with h|h
        · left; linarith
        · right; linarith
      have hRay : (3*Rq/4) • EuclideanSpace.single (0:Fin 5) σ = EuclideanSpace.single (0:Fin 5) (σ*(3*Rq/4)) := by
        ext i
        by_cases hi : i=0 <;> simp [PiLp.smul_apply,smul_eq_mul,hi,mul_comm]
      have hn : y (0:Fin 5) ≠ σ*(3*Rq/4) := fun h => hnot ((hyaxis _ h).trans hRay.symm)
      rcases hσ with h|h <;> rcases hAlt with he | he
      · exact (hn (by simpa [h] using he)).elim
      · simpa [h] using he
      · simpa [h] using he
      · exact (hn (by simpa [h] using he)).elim
    let τ := -Real.log (sq/(3*Rq/4))/2
    have hdivp : 0 < sq/(3*Rq/4) := div_pos hsq (by linarith)
    have hdivlt : sq/(3*Rq/4) < 1 := (div_lt_iff₀ (by linarith [hRq])).mpr (by linarith)
    have hτ : 0 ≤ τ := by dsimp [τ]; linarith [Real.log_neg hdivp hdivlt]
    have hexp : Real.exp (-2*τ) = sq/(3*Rq/4) := by rw [show -2*τ=Real.log (sq/(3*Rq/4)) by dsimp [τ]; ring,Real.exp_log hdivp]
    have hstable : ∀ i : Fin 5, 1 ≤ i.1 → y i = 0 := fun i hi => hstable' i (by omega)
    have hscale : Real.exp (-2*τ) • y = insertCoord (0 : Fin 5) (0,-(σ*sq)) := by
      rw [hexp,←w2_single_eq_insertCoord_5d]
      ext i
      by_cases hi : i=0
      · subst i
        simp only [PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,if_pos rfl,hYa]
        field_simp <;> simp <;> ring
      · have hi' : 1 ≤ i.1 := by omega
        simp [PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,hi,hstable i hi']
    have hey := w2_exact_morse_stable_ray_flow_5d X Φ hΦ0 hΦcurve hφqma hRq hqcb 1 hmodelq y hY hstable τ hτ
    rw [hscale] at hey
    obtain ⟨T,hT,hother⟩ := hother
    rw [←hey,hΦadd] at hother
    have hT' : τ < T := by
      by_contra hn
      have hh := hmono (φq.symm y) (show 0 ≤ -T+τ by linarith)
      change F (Φ 0 (φq.symm y)) ≤ F (Φ (-T+τ) (φq.symm y)) at hh
      rw [hΦ0,hother] at hh
      exact hYb.1.not_ge hh
    refine ⟨T-τ,sub_pos.mpr hT',?_,?_⟩
    · intro t ht
      have htime : -T+τ ≤ t := by linarith [ht.1]
      have hlow := hmono (φq.symm y) htime
      change F (Φ (-T+τ) (φq.symm y)) ≤ F (Φ t (φq.symm y)) at hlow
      rw [hother] at hlow
      have hhi := hmono (φq.symm y) ht.2
      change F (Φ t (φq.symm y)) ≤ F (Φ 0 (φq.symm y)) at hhi
      rw [hΦ0] at hhi
      exact hKW (htrap _ (Or.inr ⟨y,hYc,rfl⟩) t hlow (hhi.trans hYb.2.le))
    · rw [show -(T-τ)=-T+τ by ring,hother]
      exact hA
  · intro y hy hzero
    obtain ⟨_,_,hne⟩ := hsphere Rp hRp y hy
    have he : y=0 := by ext i; exact hzero i (Nat.zero_le _)
    exact (hne he).elim

#print axioms w2_01_rotated_pair_sphere_transits_5d

end Poincare4DModern.Outer
