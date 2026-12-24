import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalAnnularFlow5D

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

/-- At the extreme index, the transverse Poincaré derivative condition is
automatic because the lower and upper four-coordinate projections are zero
and identity, respectively. -/
theorem w2_indexZero_poincare_transverse
    (L : Euc4 ≃L[ℝ] Euc4) (w : Euc4) (h : projV4 (0 : Fin 5) (L w) = 0) : w = 0 := by
  have hv (z : Euc4) : projV4 (0 : Fin 5) z = z := by ext i; simp [projV4_apply]
  rw [hv] at h
  exact L.injective (by simpa using h)

/-- The norm estimate for an exact Morse quadratic, including at either
extreme index. -/
theorem w2_abs_morseQuad_le_norm_sq (k : ℕ) (y : Euc5) : |morseQuad k 5 y| ≤ ‖y‖ ^ 2 := by
  rw [morseQuad_eq_sum_ite, EuclideanSpace.norm_sq_eq]
  calc
    |∑ i : Fin 5, if i.1 < k then -(y i)^2 else (y i)^2| ≤
        ∑ i : Fin 5, |if i.1 < k then -(y i)^2 else (y i)^2| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ i : Fin 5, ‖y i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp [Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (y i))]

/-- The exact cancelling-pair sphere transits in an isolated compact height
trap, after aligning the already constructed connector with the positive
first axes. The buffer levels A<a and b<B ensure strict inequalities in
Milnor's hypotheses rather than merely hitting a regular endpoint level. -/
theorem w2_01_pair_sphere_transits_5d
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
    (hconn : Φ Tc (φp.symm (insertCoord (0 : Fin 5) (0,sp))) = φq.symm (insertCoord (0 : Fin 5) (0,sq)))
    (hother : ∃ T > 0, F (Φ (-T) (φq.symm (insertCoord (0 : Fin 5) (0,-sq)))) = A)
    (htrap : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) :
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      projU4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 →
      ¬ (dropCoord (0 : Fin 5) y = 0 ∧ 0 < y (0 : Fin 5)) →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm y) ∈ W) ∧ b < F (Φ T (φp.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      projU4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 → y (0 : Fin 5) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φq.symm y) ∈ W) ∧ b < F (Φ T (φq.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      projV4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 →
      ¬ (dropCoord (0 : Fin 5) y = 0 ∧ 0 < y (0 : Fin 5)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φq.symm y) ∈ W) ∧ F (Φ (-T) (φq.symm y)) < a) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      projV4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 → y (0 : Fin 5) = 0 →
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
    obtain ⟨_,hY,hYne⟩ := hsphere Rp hRp y hy
    have hYc := Metric.ball_subset_closedBall hY
    have hYb := hballp y hYc
    have hT (t:ℝ) (ht:0≤t) (hFb : F (Φ t (φp.symm y)) ≤ B) :=
      htrap _ (Or.inl ⟨y,hYc,rfl⟩) t
        (hYb.1.le.trans (by have hh := hmono (φp.symm y) ht; simpa [hΦ0] using hh)) hFb
    obtain ⟨T,hT0,hTW,hTB⟩ := w2_forward_transit_nonconnecting_0_ray_5d hF X hXnn Φ hΦ0 hΦadd hΦcont hΦcurve
      hK hKW hpos p q honly hφpma hφqma hRp hRq hpcb hqcb hp hq hquadp hmodelp hmodelq
      sp sq hsp (by linarith) hsq (by linarith) Tc hconn
      (by obtain ⟨T,_,hT⟩ := hother; exact ⟨-T,by rw [hT]; exact hpa'⟩)
      hpq' y hY hYne hnot hYb.2 hT
    exact ⟨T,hT0,hTW,by rw [hTB]; exact hB⟩
  · intro y hy _ hy0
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
  · intro y hy hvy hnot
    obtain ⟨hYn,hY,hYne⟩ := hsphere Rq hRq y hy
    have hYc := Metric.ball_subset_closedBall hY
    have hYb := hballq y hYc
    rw [hv] at hvy
    have hnotp : ¬ 0 < y (0 : Fin 5) := fun h => hnot ⟨hvy,h⟩
    have hcoord : y (0 : Fin 5) < 0 := by
      refine lt_of_le_of_ne (le_of_not_gt hnotp) ?_
      intro h
      have he := insertCoord_dropCoord (0 : Fin 5) y
      rw [hvy,h] at he
      exact hYne (by simpa [show insertCoord (0 : Fin 5) ((0:Euc4),(0:ℝ)) = (0:Euc5) from map_zero _] using he.symm)
    have hyeq : y = insertCoord (0 : Fin 5) (0,y (0 : Fin 5)) := by
      have he := insertCoord_dropCoord (0 : Fin 5) y; rw [hvy] at he; exact he.symm
    have hYa : y (0 : Fin 5) = -(3*Rq/4) := by
      have hN : ‖y‖ ^ 2 = (y (0 : Fin 5))^2 := by
        calc
          ‖y‖ ^ 2 = ‖insertCoord (0 : Fin 5) (0,y (0 : Fin 5))‖^2 := congrArg (fun z : Euc5 => ‖z‖^2) hyeq
          _ = (y (0 : Fin 5))^2 := by rw [norm_sq_insertCoord]; simp
      rw [hYn] at hN
      nlinarith [mul_nonneg (by linarith : 0 ≤ -(y (0 : Fin 5))) (by linarith : 0 ≤ 3*Rq/4)]
    let τ := -Real.log (sq/(3*Rq/4))/2
    have hdivp : 0 < sq/(3*Rq/4) := div_pos hsq (by linarith)
    have hdivlt : sq/(3*Rq/4) < 1 := (div_lt_iff₀ (by linarith [hRq])).mpr (by linarith)
    have hτ : 0 ≤ τ := by dsimp [τ]; linarith [Real.log_neg hdivp hdivlt]
    have hexp : Real.exp (-2*τ) = sq/(3*Rq/4) := by rw [show -2*τ=Real.log (sq/(3*Rq/4)) by dsimp [τ]; ring,Real.exp_log hdivp]
    have hstable : ∀ i : Fin 5, 1 ≤ i.1 → y i = 0 := by
      intro i hi
      have hi0 : i ≠ 0 := by omega
      rw [hyeq,←w2_single_eq_insertCoord_5d]; simp [PiLp.single_apply,hi0]
    have hscale : Real.exp (-2*τ) • y = insertCoord (0 : Fin 5) (0,-sq) := by
      rw [hexp,←w2_single_eq_insertCoord_5d]
      ext i
      by_cases hi : i=0
      · subst i
        simp only [PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,if_pos rfl,hYa]
        field_simp
        simp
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
  · intro y hy hV hy0
    obtain ⟨_,_,hne⟩ := hsphere Rp hRp y hy
    rw [hv] at hV
    have he := insertCoord_dropCoord (0 : Fin 5) y
    rw [hV,hy0] at he
    exact (hne (by simpa [show insertCoord (0 : Fin 5) ((0:Euc4),(0:ℝ)) = (0:Euc5) from map_zero _] using he.symm)).elim

#print axioms w2_indexZero_poincare_transverse
#print axioms w2_abs_morseQuad_le_norm_sq
#print axioms w2_01_pair_sphere_transits_5d

end Poincare4DModern.Outer
