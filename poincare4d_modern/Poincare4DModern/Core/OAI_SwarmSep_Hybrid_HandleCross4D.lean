import Poincare4DModern.Core.OAI_SwarmSep_Hybrid_CrossOffset4D

/-!
# Cross-Balanced Single Punctured-Torus Handle Contraction (`OAI_SwarmSep_Hybrid_HandleCross4D`)

Upgrades `OAI_SwarmSep_HandleBalance4D.contractPuncturedTorusA_balanced` so that in addition
to exact self-transversality, finiteness, triple-freeness, and zero self-intersection sign sum
(`∑ self-DP signs = 0`), every intersection of the contracted handle cap `D` with an external
cap `D_self` (disjoint from the torus handle and jointly transverse / triple-free with `C_A`)
is transverse, finite, triple-free (avoiding all self-DPs of `D_self` and `D`), and comes in
exact opposite-sign pairs summing to `0` (`∑ cross signs = 0`)!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section HybridHandleCross

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma hyb_fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma hyb_conjEps2D_norm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖conjEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖conjEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp only [conjEps2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hε with rfl | rfl <;> ring
  nlinarith [norm_nonneg (conjEps2D ε u), norm_nonneg u]

private lemma hyb_conjEps2D_invol {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    conjEps2D ε (conjEps2D ε u) = u := by
  ext i; fin_cases i
  · simp [conjEps2D]
  · rcases hε with rfl | rfl <;> simp [conjEps2D]

private lemma hyb_contDiff_conjEps2D (ε : ℝ) : ContDiff ℝ ∞ (conjEps2D ε) := by
  unfold conjEps2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma hyb_det_fderiv_phiHole {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : Fin 2)
    (c : Euc2) {r : ℝ} (hr : 0 < r) {u : Euc2} (hu : ‖r⁻¹ • (u - c)‖ ≤ 1) :
    let Φ : Euc2 → Euc2 := fun x =>
      (3 / 2 : ℝ) • (-(if k = 0 then mobiusNeg2D (conjEps2D ε (radZoom2D 42 (r⁻¹ • (x - c))))
        else mobiusPos2D (conjEps2D ε (radZoom2D 42 (r⁻¹ • (x - c))))))
    DifferentiableAt ℝ Φ u ∧
    LinearMap.det (fderiv ℝ Φ u).toLinearMap ≠ 0 ∧
    (if 0 < LinearMap.det (fderiv ℝ Φ u).toLinearMap then (1 : ℤ) else -1) =
      (if k = 0 then (1 : ℤ) else -1) * (if 0 < ε then (1 : ℤ) else -1) := by
  intro Φ
  let f1 : Euc2 → Euc2 := fun x => r⁻¹ • (x - c)
  let f2 : Euc2 → Euc2 := radZoom2D 42
  let f3 : Euc2 → Euc2 := conjEps2D ε
  let f4 : Euc2 → Euc2 := if k = 0 then mobiusNeg2D else mobiusPos2D
  let f5 : Euc2 → Euc2 := fun x => -x
  let f6 : Euc2 → Euc2 := fun x => (3 / 2 : ℝ) • x
  have hΦ_eq : Φ = f6 ∘ (f5 ∘ (f4 ∘ (f3 ∘ (f2 ∘ f1)))) := by
    funext x; dsimp only [Φ, f1, f2, f3, f4, f5, f6, Function.comp_apply]; split_ifs <;> rfl
  have ha42 : (1 : ℝ) ≤ 42 := by norm_num
  have hd1 : DifferentiableAt ℝ f1 u := ((differentiableAt_id).sub_const c).const_smul r⁻¹
  have hd2 : DifferentiableAt ℝ f2 (f1 u) := (contDiff_radZoom2D ha42).differentiable (by simp) _
  have hd3 : DifferentiableAt ℝ f3 (f2 (f1 u)) := (hyb_contDiff_conjEps2D ε).differentiable (by simp) _
  have hnorm_f3 : ‖f3 (f2 (f1 u))‖ ≤ 1 := by
    dsimp only [f3, f2, f1]
    rw [hyb_conjEps2D_norm hε]
    exact (radZoom2D_norm_le_one_iff ha42 _).mpr hu
  have hd4 : DifferentiableAt ℝ f4 (f3 (f2 (f1 u))) := by
    dsimp only [f4]; split_ifs
    · exact (DiscAuto2D.mobiusNeg.contDiffOn_toFun.contDiffAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖f3 (f2 (f1 u))‖ < 5 / 4))).differentiableAt (by simp)
    · exact (DiscAuto2D.mobiusPos.contDiffOn_toFun.contDiffAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖f3 (f2 (f1 u))‖ < 5 / 4))).differentiableAt (by simp)
  have hd5 : DifferentiableAt ℝ f5 (f4 (f3 (f2 (f1 u)))) := differentiableAt_id.neg
  have hd6 : DifferentiableAt ℝ f6 (f5 (f4 (f3 (f2 (f1 u))))) :=
    ((contDiff_const_smul (3 / 2 : ℝ) : ContDiff ℝ ∞ f6).differentiable (by simp) _)
  have hd_21 : DifferentiableAt ℝ (f2 ∘ f1) u := hd2.comp u hd1
  have hd_321 : DifferentiableAt ℝ (f3 ∘ (f2 ∘ f1)) u := hd3.comp u hd_21
  have hd_4321 : DifferentiableAt ℝ (f4 ∘ (f3 ∘ (f2 ∘ f1))) u := hd4.comp u hd_321
  have hd_54321 : DifferentiableAt ℝ (f5 ∘ (f4 ∘ (f3 ∘ (f2 ∘ f1)))) u := hd5.comp u hd_4321
  have hd_all : DifferentiableAt ℝ Φ u := hΦ_eq ▸ (hd6.comp u hd_54321)
  have hdet_eq : LinearMap.det (fderiv ℝ Φ u).toLinearMap =
      LinearMap.det (fderiv ℝ f6 (f5 (f4 (f3 (f2 (f1 u)))))).toLinearMap *
      LinearMap.det (fderiv ℝ f5 (f4 (f3 (f2 (f1 u))))).toLinearMap *
      LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 u)))).toLinearMap *
      LinearMap.det (fderiv ℝ f3 (f2 (f1 u))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 u)).toLinearMap *
      LinearMap.det (fderiv ℝ f1 u).toLinearMap := by
    rw [hΦ_eq, fderiv_comp u hd6 hd_54321, fderiv_comp u hd5 hd_4321, fderiv_comp u hd4 hd_321,
      fderiv_comp u hd3 hd_21, fderiv_comp u hd2 hd1]
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Function.comp_apply, mul_assoc]
  have hp6 : 0 < LinearMap.det (fderiv ℝ f6 (f5 (f4 (f3 (f2 (f1 u)))))).toLinearMap :=
    det_fderiv_smul_pos (by norm_num) _
  have hp5 : 0 < LinearMap.det (fderiv ℝ f5 (f4 (f3 (f2 (f1 u))))).toLinearMap := det_fderiv_neg2D_pos _
  have he3 : LinearMap.det (fderiv ℝ f3 (f2 (f1 u))).toLinearMap = ε := det_fderiv_conjEps2D_eq ε _
  have hp2 : 0 < LinearMap.det (fderiv ℝ f2 (f1 u)).toLinearMap := det_fderiv_radZoom2D_pos ha42 _
  have hp1 : 0 < LinearMap.det (fderiv ℝ f1 u).toLinearMap := det_fderiv_affInv2D_pos c hr u
  have hpos_prod : 0 < LinearMap.det (fderiv ℝ f6 (f5 (f4 (f3 (f2 (f1 u)))))).toLinearMap *
      LinearMap.det (fderiv ℝ f5 (f4 (f3 (f2 (f1 u))))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 u)).toLinearMap *
      LinearMap.det (fderiv ℝ f1 u).toLinearMap := by positivity
  refine ⟨hd_all, ?_, ?_⟩
  · rw [hdet_eq, he3]
    have hd4_ne : LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 u)))).toLinearMap ≠ 0 := by
      dsimp only [f4]; split_ifs
      · exact (det_fderiv_mobiusNeg2D_pos hnorm_f3).ne'
      · exact (det_fderiv_mobiusPos2D_neg hnorm_f3).ne
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp6.ne' hp5.ne') hd4_ne) hε_ne) hp2.ne') hp1.ne'
  · rw [hdet_eq, he3]
    have hrearr : LinearMap.det (fderiv ℝ f6 (f5 (f4 (f3 (f2 (f1 u)))))).toLinearMap *
        LinearMap.det (fderiv ℝ f5 (f4 (f3 (f2 (f1 u))))).toLinearMap *
        LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 u)))).toLinearMap * ε *
        LinearMap.det (fderiv ℝ f2 (f1 u)).toLinearMap *
        LinearMap.det (fderiv ℝ f1 u).toLinearMap =
      (LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 u)))).toLinearMap * ε) *
      (LinearMap.det (fderiv ℝ f6 (f5 (f4 (f3 (f2 (f1 u)))))).toLinearMap *
        LinearMap.det (fderiv ℝ f5 (f4 (f3 (f2 (f1 u))))).toLinearMap *
        LinearMap.det (fderiv ℝ f2 (f1 u)).toLinearMap *
        LinearMap.det (fderiv ℝ f1 u).toLinearMap) := by ring
    rw [hrearr]
    by_cases hk : k = 0
    · have hp4 : 0 < LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 u)))).toLinearMap := by
        dsimp only [f4]; rw [ite_eq_left hk]; exact det_fderiv_mobiusNeg2D_pos hnorm_f3
      rcases hε with rfl | rfl
      · rw [ite_eq_left hk, ite_eq_left (by norm_num : (0 : ℝ) < 1),
          ite_eq_left (mul_pos (mul_pos hp4 (by norm_num)) hpos_prod)]; ring
      · rw [ite_eq_left hk, ite_eq_right (by norm_num : ¬ ((0 : ℝ) < -1)),
          ite_eq_right (not_lt.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp4 (by norm_num)) hpos_prod).le)]; ring
    · have hn4 : LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 u)))).toLinearMap < 0 := by
        dsimp only [f4]; rw [ite_eq_right hk]; exact det_fderiv_mobiusPos2D_neg hnorm_f3
      rcases hε with rfl | rfl
      · rw [ite_eq_right hk, ite_eq_left (by norm_num : (0 : ℝ) < 1),
          ite_eq_right (not_lt.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn4 (by norm_num)) hpos_prod).le)]; ring
      · rw [ite_eq_right hk, ite_eq_right (by norm_num : ¬ ((0 : ℝ) < -1)),
          ite_eq_left (mul_pos (mul_pos_of_neg_of_neg hn4 (by norm_num)) hpos_prod)]; ring

private theorem hyb_fourBlock_bijective
    {S : Type} {Z : Set (Euc2 × Euc2)}
    (T : Fin 2 → Fin 2 → Set (ClosedD2 × ClosedD2))
    (e : ∀ k l, S ≃ T k l)
    (f g : Fin 2 → Euc2 → Euc2)
    (H : Fin 2 → Euc2 → Prop)
    (mapOut : (Fin 2 × Fin 2) × S → Z)
    (hval : ∀ k l p, (mapOut ((k, l), p)).1 = (g k (e k l p).1.1.1, g l (e k l p).1.2.1))
    (hH : ∀ k l p, H k (g k (e k l p).1.1.1) ∧ H l (g l (e k l p).1.2.1))
    (hfg : ∀ k l p, f k (g k (e k l p).1.1.1) = (e k l p).1.1.1 ∧
      f l (g l (e k l p).1.2.1) = (e k l p).1.2.1)
    (huniq : ∀ k l u, H k u → H l u → k = l)
    (hcover : ∀ z : Z, ∃ (k l : Fin 2) (q : T k l), z.1 = (g k q.1.1.1, g l q.1.2.1)) :
    Function.Bijective mapOut := by
  constructor
  · rintro ⟨⟨a, b⟩, p⟩ ⟨⟨c, d⟩, q⟩ h
    have he := (hval a b p).symm.trans ((congrArg Subtype.val h).trans (hval c d q))
    have h1 : g a (e a b p).1.1.1 = g c (e c d q).1.1.1 := congrArg Prod.fst he
    have h2 : g b (e a b p).1.2.1 = g d (e c d q).1.2.1 := congrArg Prod.snd he
    have hac : a = c := huniq a c _ (hH a b p).1 (h1.symm ▸ (hH c d q).1)
    have hbd : b = d := huniq b d _ (hH a b p).2 (h2.symm ▸ (hH c d q).2)
    subst c; subst d
    have hq : e a b p = e a b q := by
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · exact (hfg a b p).1.symm.trans ((congrArg (f a) h1).trans (hfg a b q).1)
      · exact (hfg a b p).2.symm.trans ((congrArg (f b) h2).trans (hfg a b q).2)
    exact congrArg (fun x => ((a, b), x)) ((e a b).injective hq)
  · intro z
    obtain ⟨k, l, q, hq⟩ := hcover z
    refine ⟨((k, l), (e k l).symm q), Subtype.ext ?_⟩
    rw [hval, Equiv.apply_symm_apply]; exact hq.symm

private theorem hyb_twoBlock_bijective
    {Q : Type} {Z : Set (ClosedD2 × ClosedD2)}
    (T : Fin 2 → Set (ClosedD2 × ClosedD2))
    (e : ∀ k : Fin 2, Q ≃ T k)
    (f g : Fin 2 → Euc2 → Euc2)
    (H : Fin 2 → Euc2 → Prop)
    (mapOut : Fin 2 × Q → Z)
    (hval : ∀ k p, ((mapOut (k, p)).1.1, (mapOut (k, p)).1.2.1) = ((e k p).1.1, g k (e k p).1.2.1))
    (hH : ∀ k p, H k (g k (e k p).1.2.1))
    (hfg : ∀ k p, f k (g k (e k p).1.2.1) = (e k p).1.2.1)
    (huniq : ∀ k l u, H k u → H l u → k = l)
    (hcover : ∀ z : Z, ∃ (k : Fin 2) (q : T k), (z.1.1, z.1.2.1) = (q.1.1, g k q.1.2.1)) :
    Function.Bijective mapOut := by
  constructor
  · rintro ⟨a, p⟩ ⟨c, q⟩ h
    have he := (hval a p).symm.trans ((congrArg (fun z : Z => (z.1.1, z.1.2.1)) h).trans (hval c q))
    have h1 : (e a p).1.1 = (e c q).1.1 := (Prod.mk.inj he).1
    have h2 : g a (e a p).1.2.1 = g c (e c q).1.2.1 := (Prod.mk.inj he).2
    have hac : a = c := huniq a c _ (hH a p) (h2.symm ▸ hH c q)
    subst c
    have hq : e a p = e a q := by
      apply Subtype.ext; apply Prod.ext
      · exact h1
      · apply Subtype.ext
        exact (hfg a p).symm.trans ((congrArg (f a) h2).trans (hfg a q))
    exact congrArg (fun x => (a, x)) ((e a).injective hq)
  · intro z
    obtain ⟨k, q, hq⟩ := hcover z
    refine ⟨(k, (e k).symm q), Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))⟩
    · have hv := (Prod.mk.inj (hval k ((e k).symm q))).1
      rw [Equiv.apply_symm_apply] at hv
      exact hv.trans (Prod.mk.inj hq).1.symm
    · have hv := (Prod.mk.inj (hval k ((e k).symm q))).2
      rw [Equiv.apply_symm_apply] at hv
      exact hv.trans (Prod.mk.inj hq).2.symm

private lemma hyb_twoBlock_sum_zero {Q Z : Type*} [Fintype Q] [Fintype Z]
    (e : Fin 2 × Q ≃ Z) (f : Z → ℤ) (s : Q → ℤ) (ε_s : ℤ)
    (hsign : ∀ k p, f (e (k, p)) = (if k = 0 then (1 : ℤ) else -1) * ε_s * s p) :
    ∑ z : Z, f z = 0 := by
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have h01 : ∀ p : Q, f (e (0, p)) + f (e (1, p)) = 0 := fun p => by
    rw [hsign 0 p, hsign 1 p]; simp
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ => h01 p

/-- Local two-parallel-sheet chart witness on a contracted handle cap `D`, giving an embedded
4D chart `e_par` inside `V_room \ range D_self.disc.core` in which `D.disc.core` consists
EXACTLY of two disjoint flat sheets `(w, +c_par, 0)` and `(w, -c_par, 0)`. Used to insert a
balanced opposite-sign pair of transverse self-DPs inside `V_room` without touching `D_self`. -/
structure ParallelSheetBox4D
    {K : Set M} {b b_self : FramedDiskBoundary M K}
    (D : SmoothCap4D b) (D_self : SmoothCap4D b_self) (V_room : Set M) where
  e_par : OpenPartialHomeomorph M Euc4
  u₀ : Euc2
  r_u : ℝ
  c_par : ℝ
  Φ₀ : Euc2 → Euc2
  Φ₁ : Euc2 → Euc2
  Φ₀_inv : Euc2 → Euc2
  Φ₁_inv : Euc2 → Euc2
  s₀ : ℤ
  s₁ : ℤ
  hr_u : 0 < r_u
  hc_par : 0 < c_par
  hru_lt : r_u < c_par / 2
  he_max : e_par ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M
  htgt : euc2ProdToEuc4 '' (Metric.ball u₀ r_u ×ˢ Metric.ball (0 : Euc2) (3 * c_par)) ⊆ e_par.target
  hsub_room : e_par.symm '' (euc2ProdToEuc4 '' (Metric.ball u₀ r_u ×ˢ Metric.ball (0 : Euc2) (3 * c_par))) ⊆ V_room
  hdisj_self : Disjoint (e_par.symm '' (euc2ProdToEuc4 '' (Metric.ball u₀ r_u ×ˢ Metric.ball (0 : Euc2) (3 * c_par))))
    (Set.range D_self.disc.core)
  hs₀ : s₀ = 1 ∨ s₀ = -1
  hs₁ : s₁ = 1 ∨ s₁ = -1
  hΦ_open : ∀ w ∈ Metric.ball u₀ r_u, ‖Φ₀_inv w‖ < 1 ∧ ‖Φ₁_inv w‖ < 1
  hΦ_rinv : ∀ w ∈ Metric.ball u₀ r_u, Φ₀ (Φ₀_inv w) = w ∧ Φ₁ (Φ₁_inv w) = w
  hΦ_linv0 : ∀ x ∈ Φ₀_inv '' Metric.ball u₀ r_u, Φ₀_inv (Φ₀ x) = x
  hΦ_linv1 : ∀ x ∈ Φ₁_inv '' Metric.ball u₀ r_u, Φ₁_inv (Φ₁ x) = x
  hΦ_disj : Disjoint (Φ₀_inv '' Metric.ball u₀ r_u) (Φ₁_inv '' Metric.ball u₀ r_u)
  hΦ0_open_img : IsOpen (Φ₀_inv '' Metric.ball u₀ r_u)
  hΦ0_contOn : ContinuousOn Φ₀ (Φ₀_inv '' Metric.ball u₀ r_u)
  hΦ0_inv_contOn : ContinuousOn Φ₀_inv (Metric.ball u₀ r_u)
  hΦ0_det : ∀ w ∈ Metric.ball u₀ r_u,
    DifferentiableAt ℝ Φ₀ (Φ₀_inv w) ∧
    LinearMap.det (fderiv ℝ Φ₀ (Φ₀_inv w)).toLinearMap ≠ 0 ∧
    (if 0 < LinearMap.det (fderiv ℝ Φ₀ (Φ₀_inv w)).toLinearMap then (1 : ℤ) else -1) = s₀
  hΦ1_det : ∀ w ∈ Metric.ball u₀ r_u,
    DifferentiableAt ℝ Φ₁ (Φ₁_inv w) ∧
    LinearMap.det (fderiv ℝ Φ₁ (Φ₁_inv w)).toLinearMap ≠ 0 ∧
    (if 0 < LinearMap.det (fderiv ℝ Φ₁ (Φ₁_inv w)).toLinearMap then (1 : ℤ) else -1) = s₁
  hgerm0 : ∀ w ∈ Metric.ball u₀ r_u,
    discCoreMap4D D.disc =ᶠ[𝓝 (Φ₀_inv w)]
      fun x => e_par.symm (euc2ProdToEuc4 (Φ₀ x, WithLp.toLp 2 ![c_par, 0]))
  hgerm1 : ∀ w ∈ Metric.ball u₀ r_u,
    discCoreMap4D D.disc =ᶠ[𝓝 (Φ₁_inv w)]
      fun x => e_par.symm (euc2ProdToEuc4 (Φ₁ x, WithLp.toLp 2 ![-c_par, 0]))
  hclassify : ∀ x : ClosedD2,
    D.disc.core x ∈ e_par.symm '' (euc2ProdToEuc4 '' (Metric.ball u₀ r_u ×ˢ Metric.ball (0 : Euc2) (3 * c_par))) →
    x.1 ∈ Φ₀_inv '' Metric.ball u₀ r_u ∨ x.1 ∈ Φ₁_inv '' Metric.ball u₀ r_u

private lemma hyb_exists_clean_box
    {K : Set M} {b₁ b_self : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (D_self : SmoothCap4D b_self)
    (hC1_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2}.Finite)
    (hC1_cross_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C₁.disc.core p.2}.Finite)
    (A_forb : Set M) (hA_closed : IsClosed A_forb)
    (hC1_open_disj_A : Disjoint (C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) A_forb) :
    ∃ (u₀ : Euc2) (r_loc : ℝ) (e_loc : OpenPartialHomeomorph M Euc4) (r_box : ℝ),
      ‖u₀‖ < 1 / 4 ∧ 0 < r_loc ∧ 0 < r_box ∧ r_box ≤ min (r_loc / 4) (1 / 8) ∧
      e_loc ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
      e_loc.target = euc2ProdToEuc4 '' (Metric.ball u₀ r_loc ×ˢ Metric.ball (0 : Euc2) r_loc) ∧
      e_loc.source = C₁.disc.extMap '' e_loc.target ∧
      (∀ x w : Euc2, ‖x - u₀‖ < r_loc → ‖w‖ < r_loc →
        e_loc.symm (euc2ProdToEuc4 (x, w)) = C₁.disc.extMap (euc2ProdToEuc4 (x, w)) ∧
        e_loc (C₁.disc.extMap (euc2ProdToEuc4 (x, w))) = euc2ProdToEuc4 (x, w)) ∧
      let K_box := C₁.disc.extMap '' (euc2ProdToEuc4 '' (Metric.closedBall u₀ r_box ×ˢ Metric.closedBall (0 : Euc2) r_box))
      IsCompact K_box ∧
      K_box ⊆ C₁.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 / 2} ∧
      Disjoint K_box (Set.range D_self.disc.core) ∧
      Disjoint K_box A_forb ∧
      (∀ p : StandardHandle, ‖(p.2 : Euc2)‖ ≤ r_box → C₁.disc.framing p ∈ K_box → ‖(p.1 : Euc2) - u₀‖ < r_loc) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  let Bad : Set Euc2 :=
    ((fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) '' {p | p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2}) ∪
    ((fun p : ClosedD2 × ClosedD2 => (p.2 : Euc2)) '' {p | D_self.disc.core p.1 = C₁.disc.core p.2})
  have hBad_fin : Bad.Finite := (hC1_fin.image _).union (hC1_cross_fin.image _)
  let seg : ℝ → Euc2 := fun t => WithLp.toLp 2 ![t, 0]
  have hseg_inj : Function.Injective seg := fun a b h => by
    have h0 := congrArg (fun v : Euc2 => v 0) h; simpa [seg] using h0
  have hseg_sub : seg '' Set.Ioo (0 : ℝ) (1 / 4) ⊆ Metric.ball (0 : Euc2) (1 / 4) := by
    rintro _ ⟨t, ⟨ht0, ht4⟩, rfl⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖seg t‖ ^ 2 = t ^ 2 := by rw [euc2_norm_sq_expand]; simp [seg]
    nlinarith only [hsq, norm_nonneg (seg t), ht0, ht4]
  have hInf : (seg '' Set.Ioo (0 : ℝ) (1 / 4)).Infinite :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 4)).image hseg_inj.injOn
  obtain ⟨u₀, hu₀_seg, hu₀_nBad⟩ := (hInf.sdiff hBad_fin).nonempty
  have hu₀_norm : ‖u₀‖ < 1 / 4 := mem_ball_zero_iff.mp (hseg_sub hu₀_seg)
  have hu₀_open : u₀ ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith only [hu₀_norm])
  let u₀_cl : ClosedD2 := ⟨u₀, mem_closedBall_zero_iff.mpr (by linarith only [hu₀_norm])⟩
  have hu₀_nodp : ∀ y : ClosedD2, C₁.disc.core y = C₁.disc.core u₀_cl → y = u₀_cl := fun y hEq => by
    by_contra hne
    exact hu₀_nBad (Or.inl ⟨(u₀_cl, y), ⟨Ne.symm hne, hEq.symm⟩, rfl⟩)
  have hu₀_nself : C₁.disc.core u₀_cl ∉ Set.range D_self.disc.core := by
    rintro ⟨x, hx⟩
    exact hu₀_nBad (Or.inr ⟨(x, u₀_cl), hx, rfl⟩)
  have hu₀_nA : C₁.disc.core u₀_cl ∉ A_forb :=
    Set.disjoint_left.mp hC1_open_disj_A ⟨(u₀_cl, ⟨0, mem_closedBall_self zero_le_one⟩), hu₀_open, rfl⟩
  obtain ⟨r_loc, e_loc, hrl_pos, _, _, hel_max, hel_tgt, hel_src, hel_inv⟩ :=
    disc_local_core_chart_4d C₁.disc C₁.bij_fderiv hu₀_open
  let K_far0 : Set M := C₁.disc.core '' {x : ClosedD2 | r_loc / 2 ≤ ‖(x : Euc2) - u₀‖}
  have hKfar0_cl : IsClosed K_far0 :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      C₁.disc.core.continuous).isClosed
  have hu₀_nKfar0 : C₁.disc.core u₀_cl ∉ K_far0 := by
    rintro ⟨x, hx, hEq⟩
    have hx0 := hu₀_nodp x hEq
    change r_loc / 2 ≤ ‖(x : Euc2) - u₀‖ at hx
    rw [hx0] at hx; simp [u₀_cl] at hx; linarith only [hx, hrl_pos]
  have hSelf_cl : IsClosed (Set.range D_self.disc.core) := (isCompact_range D_self.disc.core.continuous).isClosed
  let W_ok : Set M := (Set.range D_self.disc.core)ᶜ ∩ A_forbᶜ ∩ K_far0ᶜ
  have hWok_open : IsOpen W_ok := (hSelf_cl.isOpen_compl.inter hA_closed.isOpen_compl).inter hKfar0_cl.isOpen_compl
  have hu₀_Wok : C₁.disc.core u₀_cl ∈ W_ok := ⟨⟨hu₀_nself, hu₀_nA⟩, hu₀_nKfar0⟩
  obtain ⟨δ_W, hδW_pos, hδW_sub⟩ := Metric.isOpen_iff.mp hWok_open _ hu₀_Wok
  have hKfar_sub_open : {p : StandardHandle | r_loc / 2 ≤ ‖(p.1 : Euc2) - u₀‖ ∧ (p.2 : Euc2) = 0} ⊆
      C₁.disc.framing ⁻¹' (Metric.closedBall (C₁.disc.core u₀_cl) (δ_W / 2))ᶜ := by
    intro p ⟨hfar, hv0⟩ hmem
    have hcore : C₁.disc.framing p = C₁.disc.core p.1 := by
      have : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hv0)
      rw [this]; rfl
    have hlt : dist (C₁.disc.core p.1) (C₁.disc.core u₀_cl) < δ_W := by
      rw [← hcore]; exact lt_of_le_of_lt (Metric.mem_closedBall.mp hmem) (by linarith only [hδW_pos])
    exact (hδW_sub hlt).2 ⟨p.1, hfar, rfl⟩
  have hKfar_cpt : IsCompact {p : StandardHandle | r_loc / 2 ≤ ‖(p.1 : Euc2) - u₀‖ ∧ (p.2 : Euc2) = 0} :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  obtain ⟨η_v, hηv_pos, hηv_sub⟩ := hKfar_cpt.exists_thickening_subset_open
    (Metric.isClosed_closedBall.isOpen_compl.preimage C₁.disc.framing.continuous) hKfar_sub_open
  have hExt_cont : Continuous (fun q : Euc2 × Euc2 => C₁.disc.extMap (euc2ProdToEuc4 q)) :=
    C₁.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have h0_mem : C₁.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ Metric.ball (C₁.disc.core u₀_cl) (δ_W / 2) := by
    have heq : C₁.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = C₁.disc.core u₀_cl :=
      C₁.disc.extMap_eq (u₀_cl, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [heq]; exact Metric.mem_ball_self (by positivity)
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage hExt_cont) (u₀, (0 : Euc2)) h0_mem
  let r_box : ℝ := min (min (r_loc / 4) (1 / 8)) (min (η_v / 2) (η_b / 2))
  have hrb_pos : 0 < r_box := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hrb_le1 : r_box ≤ min (r_loc / 4) (1 / 8) := min_le_left _ _
  have hrb_rl : r_box ≤ r_loc / 4 := hrb_le1.trans (min_le_left _ _)
  have hrb_8 : r_box ≤ 1 / 8 := hrb_le1.trans (min_le_right _ _)
  have hrb_ηv : r_box ≤ η_v / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrb_ηb : r_box ≤ η_b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u₀, r_loc, e_loc, r_box, hu₀_norm, hrl_pos, hrb_pos, hrb_le1, hel_max, hel_tgt, hel_src, hel_inv, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall u₀ r_box).prod (isCompact_closedBall (0 : Euc2) r_box)).image
      euc2ProdToEuc4CLM.continuous).image C₁.disc.contMDiff_extMap.continuous
  · rintro _ ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩
    have hx_le : ‖x - u₀‖ ≤ r_box := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    have hw_le : ‖w‖ ≤ r_box := mem_closedBall_zero_iff.mp hw
    have hx_half : ‖x‖ < 1 / 2 := by
      have htri := norm_add_le (x - u₀) u₀; rw [sub_add_cancel] at htri; linarith only [htri, hx_le, hu₀_norm, hrb_8]
    let p : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr (by linarith only [hx_half])⟩,
      ⟨w, mem_closedBall_zero_iff.mpr (by linarith only [hw_le, hrb_8])⟩)
    exact ⟨p, hx_half, (C₁.disc.extMap_eq p).symm⟩
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩ hS
    have hdist : dist (x, w) (u₀, (0 : Euc2)) < η_b := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith only [hrb_ηb, hηb_pos]),
        lt_of_le_of_lt (by simpa using Metric.mem_closedBall.mp hw) (by linarith only [hrb_ηb, hηb_pos])⟩
    have hball : dist (C₁.disc.extMap (euc2ProdToEuc4 (x, w))) (C₁.disc.core u₀_cl) < δ_W :=
      lt_trans (hηb_sub hdist) (by linarith only [hδW_pos])
    exact (hδW_sub hball).1.1 hS
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩ hA
    have hdist : dist (x, w) (u₀, (0 : Euc2)) < η_b := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith only [hrb_ηb, hηb_pos]),
        lt_of_le_of_lt (by simpa using Metric.mem_closedBall.mp hw) (by linarith only [hrb_ηb, hηb_pos])⟩
    have hball : dist (C₁.disc.extMap (euc2ProdToEuc4 (x, w))) (C₁.disc.core u₀_cl) < δ_W :=
      lt_trans (hηb_sub hdist) (by linarith only [hδW_pos])
    exact (hδW_sub hball).1.2 hA
  · intro p hp2 hpK
    rcases hpK with ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, hpEq⟩
    have hdist : dist (x, w) (u₀, (0 : Euc2)) < η_b := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith only [hrb_ηb, hηb_pos]),
        lt_of_le_of_lt (by simpa using Metric.mem_closedBall.mp hw) (by linarith only [hrb_ηb, hηb_pos])⟩
    have hball : C₁.disc.framing p ∈ Metric.closedBall (C₁.disc.core u₀_cl) (δ_W / 2) := by
      rw [← hpEq]; exact Metric.ball_subset_closedBall (hηb_sub hdist)
    by_contra hge
    have hfar : r_loc / 2 ≤ ‖(p.1 : Euc2) - u₀‖ := by linarith only [not_lt.mp hge, hrl_pos]
    let p0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hdp : dist p p0 < η_v := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_zero_right]
      linarith only [hp2, hrb_ηv, hηv_pos]
    exact hηv_sub (Metric.mem_thickening_iff.mpr ⟨p0, ⟨hfar, rfl⟩, hdp⟩) hball

set_option maxHeartbeats 4000000 in
/-- **Cross-Balanced Single Punctured-Torus Handle Contraction (`hybrid_contractHandle_crossBalanced`)**:
Contracts `(S, j)` along `C_A` inside `V_amb` while ALSO guaranteeing that against an external
cap `D_self` (disjoint from `S.torusMap j '' modelPuncturedTorus4D` and jointly transverse /
triple-free with `C_A`), the contracted cap `D` has:
- exact self-transversality, finiteness, triple-freeness, and zero self-DP sign sum, AND
- exact cross-transversality, finiteness, zero triple points with `D_self`, AND **exact zero
  cross-intersection sign sum** `∑ q, sign(D_self, D, q.1, q.2) = 0`! -/
theorem hybrid_contractHandle_crossBalanced
    (orient : SmoothOrientation4D M)
    {K : Set M} {b b_self : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_transv : ∀ x y : ClosedD2, x ≠ y → C_A.disc.core x = C_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_A.disc) (discCoreMap4D C_A.disc) x.1 y.1 ≠ 0)
    (hCA_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_A.disc.core p.1 = C_A.disc.core p.2}.Finite)
    (hCA_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      C_A.disc.core x = C_A.disc.core y → C_A.disc.core x ≠ C_A.disc.core z)
    (D_self : SmoothCap4D b_self)
    (hSelf_disj_tor : Disjoint (range D_self.disc.core) (S.torusMap j '' modelPuncturedTorus4D))
    (hCA_disj_bSelf : Disjoint (range C_A.disc.framing) (range b_self.map))
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hCross_tr : ∀ x y : ClosedD2, D_self.disc.core x = C_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C_A.disc) x.1 y.1 ≠ 0)
    (hCross_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C_A.disc.core p.2}.Finite)
    (hNT_self : ∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ C_A.disc.core y)
    (hNT_CA : ∀ x y₁ y₂ : ClosedD2, y₁ ≠ y₂ → C_A.disc.core y₁ = C_A.disc.core y₂ →
      C_A.disc.core y₁ ≠ D_self.disc.core x)
    (b_seam : FramedDiskBoundary M K)
    (hb_seam : ∀ p : attachingRegion,
      b_seam.map p = S.baseMap (affDisc4D (punctureCenter S.toThickened.genus j)
        (punctureRadius S.toThickened.genus) (handleToEuc4 p.1)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_seam,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∧
      (∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z) ∧
      (∃ hfin_ord : (orderedDPSet4D (discCoreMap4D D.disc)).Finite,
        ∑ q ∈ hfin_ord.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) q.1 q.2 = 0) ∧
      (∀ x u : ClosedD2, D_self.disc.core x = D.disc.core u →
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) x.1 u.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D.disc.core p.2}.Finite ∧
      (∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
        D_self.disc.core x₁ ≠ D.disc.core u) ∧
      (∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D.disc.core u₁ = D.disc.core u₂ →
        D.disc.core u₁ ≠ D_self.disc.core x) ∧
      (∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D.disc.core p.2}.Finite,
        ∑ q ∈ hfin_cr.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) q.1.1 q.2.1 = 0) ∧
      Nonempty (ParallelSheetBox4D D D_self (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hSelf_closed : IsClosed (range D_self.disc.core) :=
    (isCompact_range D_self.disc.core.continuous).isClosed
  have hSelf_disj_bA : Disjoint (range D_self.disc.core) (range (S.toThickened.basisA j).map) :=
    hSelf_disj_tor.mono_right ((S.basisA_subset_bdry j).trans sdiff_subset)
  -- Step 1: Collar-injective AND `D_self`-collar-disjoint radial zoom `C₁` of `C_A`!
  obtain ⟨a_z, ha_z, hC1_col, hC1_col_disj_self, hC1_transv, hC1_fin, hC1_nt⟩ :=
    hybrid_exists_collar_inj_and_disj_half orient C_A hCA_transv hCA_fin hCA_nt
      (range D_self.disc.core) hSelf_closed hSelf_disj_bA
  let C₁ : SmoothCap4D (S.toThickened.basisA j) := C_A.radZoom ha_z
  have hC1_rng : Set.range C₁.disc.framing = Set.range C_A.disc.framing := C_A.radZoom_range_eq ha_z
  have hC1_open : C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := C_A.radZoom_open_eq ha_z
  let rz : ClosedD2 → ClosedD2 := fun u =>
    ⟨radZoom2D a_z u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_z u.1).mpr
      (mem_closedBall_zero_iff.mp u.2))⟩
  have hrz_inj : Function.Injective rz := fun u v h => Subtype.ext <| by
    have h2 := congrArg (radZoomInv2D a_z) (congrArg Subtype.val h)
    rwa [radZoom2D_leftInv ha_z, radZoom2D_leftInv ha_z] at h2
  have hC1_core_rz : ∀ u : ClosedD2, C₁.disc.core u = C_A.disc.core (rz u) := fun _ => rfl
  have hC1_dp_int : ∀ x y : ClosedD2, x ≠ y → C₁.disc.core x = C₁.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := fun x y hxy hEq => by
    have hx : ‖(x : Euc2)‖ < 1 / 2 := by
      by_contra hge
      exact hxy (Prod.mk.inj (hC1_col (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        (y, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hge) hEq)).1
    have hy : ‖(y : Euc2)‖ < 1 / 2 := by
      by_contra hge
      exact hxy (Prod.mk.inj (hC1_col (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        (x, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hge) hEq.symm)).1.symm
    exact ⟨by linarith, by linarith⟩
  -- Cross properties of `(D_self, C₁)`:
  have hC1_cross_open : ∀ x y : ClosedD2, D_self.disc.core x = C₁.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := fun x y hEq => by
    constructor
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_
      let p : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      exact Set.disjoint_left.mp hCA_disj_bSelf (hC1_rng ▸ C₁.disc.range_core_subset ⟨y, rfl⟩)
        ⟨p, (D_self.disc.agrees_boundary p).symm.trans hEq⟩
    · by_contra hge
      have hy : 1 / 2 ≤ ‖(y : Euc2)‖ := by linarith [not_lt.mp hge]
      exact Set.disjoint_left.mp hC1_col_disj_self
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hy, rfl⟩ ⟨x, hEq⟩
  have hC1_cross_tr : ∀ x y : ClosedD2, D_self.disc.core x = C₁.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have hcore_C1 : discCoreMap4D C₁.disc = discCoreMap4D C_A.disc ∘ radZoom2D a_z :=
      funext (C_A.radZoom_core_props orient ha_z).1
    have hCA_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_self.disc x.1) ∘ discCoreMap4D C_A.disc) (radZoom2D a_z y.1) := by
      let e := chartAt Euc4 (discCoreMap4D D_self.disc x.1)
      have hEqc : discCoreMap4D C_A.disc (radZoom2D a_z y.1) = discCoreMap4D D_self.disc x.1 := by
        rw [discCoreMap4D_eq_core D_self.disc x]
        have h1 : discCoreMap4D C_A.disc (radZoom2D a_z y.1) = C_A.disc.core (rz y) :=
          discCoreMap4D_eq_core C_A.disc (rz y)
        rw [h1, ← hC1_core_rz y, hEq]
      have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D C_A.disc (radZoom2D a_z y.1)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (hEqc ▸ mem_chart_source Euc4 _)
      have hc : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_A.disc) (radZoom2D a_z y.1) :=
        C_A.disc.contMDiff_extMap.contMDiffAt.comp (radZoom2D a_z y.1)
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (he.comp (radZoom2D a_z y.1) hc)).differentiableAt (by simp)
    have hdet_pos := det_fderiv_radZoom2D_pos ha_z y.1
    rw [hcore_C1, manifoldTransverseSign4D_comp_diffeo_right orient hCA_diff
      ((contDiff_radZoom2D ha_z).differentiable (by simp) y.1) hdet_pos.ne', ite_eq_left hdet_pos, one_mul]
    exact hCross_tr x (rz y) (hEq.trans (hC1_core_rz y))
  have hC1_cross_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C₁.disc.core p.2}.Finite := by
    refine (hCross_fin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1, rz p.2))
      (fun a _ b _ h => Prod.ext (Prod.mk.inj h).1 (hrz_inj (Prod.mk.inj h).2))).subset ?_
    rintro ⟨x, y⟩ hEq; exact hEq.trans (hC1_core_rz y)
  have hC1_nt_self : ∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ C₁.disc.core y := fun x₁ x₂ y hne hEq => by
    rw [hC1_core_rz y]; exact hNT_self x₁ x₂ (rz y) hne hEq
  have hC1_nt_C1 : ∀ x y₁ y₂ : ClosedD2, y₁ ≠ y₂ → C₁.disc.core y₁ = C₁.disc.core y₂ →
      C₁.disc.core y₁ ≠ D_self.disc.core x := fun x y₁ y₂ hne hEq => by
    rw [hC1_core_rz y₁, hC1_core_rz y₂] at hEq; rw [hC1_core_rz y₁]
    exact hNT_CA x (rz y₁) (rz y₂) (fun h => hne (hrz_inj h)) hEq
  -- Obtain BOTH self-offset stability `ε_off` AND cross-offset stability `ε_cross`!
  obtain ⟨ε_off, hε_off_pos, hε_off_le, hpar_eqv, hpar_nt⟩ :=
    disc_parallelOffset_signs_tripleFree orient C₁.disc hC1_dp_int hC1_transv hC1_fin hC1_nt
  obtain ⟨ε_cr, hε_cr_pos, hε_cr_le, hcr_eqv, hcr_nt_self, hcr_nt_C1⟩ :=
    hybrid_cross_parallelOffset_signs orient D_self C₁ hC1_cross_open hC1_cross_tr hC1_cross_fin
      hSelf_fin hC1_nt_self hC1_nt_C1
  let ε_both : ℝ := min ε_off ε_cr
  have hεb_pos : 0 < ε_both := lt_min hε_off_pos hε_cr_pos
  have hεb_le : ε_both ≤ 1 / 4 := (min_le_left _ _).trans hε_off_le
  obtain ⟨u₀, r_loc, e_loc, r_box, hu₀_norm, hrl_pos, hrb_pos, hrb_le1, hel_max, hel_tgt, hel_src, hel_inv,
      hKbox_cpt, hKbox_half, hKbox_disj_self, hKbox_disj_S, hKbox_iso⟩ :=
    hyb_exists_clean_box C₁ D_self hC1_fin hC1_cross_fin S.toThickened.thickening
      S.toThickened.isCompact_thickening.isClosed (hCA_disj.mono_left hC1_open.subset)
  let K_box : Set M := C₁.disc.extMap '' (euc2ProdToEuc4 '' (Metric.closedBall u₀ r_box ×ˢ Metric.closedBall (0 : Euc2) r_box))
  have hrb_rl : r_box ≤ r_loc / 4 := hrb_le1.trans (min_le_left _ _)
  have hrb_8 : r_box ≤ 1 / 8 := hrb_le1.trans (min_le_right _ _)
  obtain ⟨ρ, hρ0, hρ_eb, hρ_rb, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε_both / 2 ∧ ρ ≤ r_box / 4 ∧ ρ ≤ 1 :=
    ⟨min (ε_both / 2) (r_box / 4), lt_min (by linarith only [hεb_pos]) (by linarith only [hrb_pos]),
      min_le_left _ _, min_le_right _ _, by linarith only [min_le_left (ε_both / 2) (r_box / 4), hεb_le]⟩
  let C₂ : SmoothCap4D (S.toThickened.basisA j) := C₁.thinNormal hρ0 hρ1 (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num)
  have hC2_rng : Set.range C₂.disc.framing ⊆ Set.range C_A.disc.framing :=
    (C₁.thinNormal_range_subset hρ0 hρ1 _ _).trans hC1_rng.subset
  have hC2_open : C₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    (C₁.thinNormal_open_subset hρ0 hρ1 _ _).trans hC1_open.subset
  have hC2_disj : Disjoint (C₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening := hCA_disj.mono_left hC2_open
  have hC2_col : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      C₂.disc.framing p = C₂.disc.framing q → p = q := C₁.thinNormal_collar_inj hρ0 hρ1 _ _ hC1_col
  let Avoid : Set M := Set.range D_self.disc.core ∪ K_box
  have hAvoid_closed : IsClosed Avoid := hSelf_closed.union hKbox_cpt.isClosed
  have hAvoid_disj_tor : Disjoint Avoid (S.torusMap j '' modelPuncturedTorus4D) :=
    Disjoint.union_left hSelf_disj_tor (hKbox_disj_S.mono_right (by
      rw [S.thickening_eq]; exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) j).trans subset_union_right))
  have hC1_col_disj_Kbox : Disjoint (C₁.disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖}) K_box := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
    rcases hKbox_half hK with ⟨q, hq, hEq⟩
    have hpq := hC1_col p q hp hEq.symm
    change 1 / 2 ≤ ‖(p.1 : Euc2)‖ at hp
    change ‖(q.1 : Euc2)‖ < 1 / 2 at hq
    rw [hpq] at hp; linarith only [hp, hq]
  have hC1_col_disj_avoid : Disjoint (C₁.disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖}) Avoid :=
    Disjoint.union_right hC1_col_disj_self hC1_col_disj_Kbox
  have hC2_col_disj_self : Disjoint (C₂.disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖})
      Avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hS
    have hm : C₂.disc.framing p ∈ C₁.disc.framing '' {q : StandardHandle | 1 / 2 ≤ ‖(q.1 : Euc2)‖} := by
      let s : ℝ := thinNormalScale ρ (5 / 8) ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      refine ⟨(p.1, ⟨s • p.2.1, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]⟩), hp, rfl⟩
    exact Set.disjoint_left.mp hC1_col_disj_avoid hm hS
  -- Offset vectors `w_off 0 = (+ρ/2, 0)` and `w_off 1 = (-ρ/2, 0)`:
  let w_off : Fin 2 → Euc2 := ![WithLp.toLp 2 ![ρ / 2, 0], WithLp.toLp 2 ![-(ρ / 2), 0]]
  have hw_off_norm : ∀ k : Fin 2, ‖w_off k‖ < ε_both := fun k => by
    fin_cases k
    · have hsq : ‖w_off 0‖ ^ 2 = (ρ / 2) ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off]
      have hn : ‖w_off 0‖ = ρ / 2 := by nlinarith only [hsq, norm_nonneg (w_off 0), hρ0]
      change ‖w_off 0‖ < ε_both; rw [hn]; linarith only [hρ_eb, hεb_pos]
    · have hsq : ‖w_off 1‖ ^ 2 = (ρ / 2) ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off]
      have hn : ‖w_off 1‖ = ρ / 2 := by nlinarith only [hsq, norm_nonneg (w_off 1), hρ0]
      change ‖w_off 1‖ < ε_both; rw [hn]; linarith only [hρ_eb, hεb_pos]
  have hw_off_lt_off : ∀ k : Fin 2, ‖w_off k‖ < ε_off := fun k => (hw_off_norm k).trans_le (min_le_left _ _)
  have hw_off_lt_cr : ∀ k : Fin 2, ‖w_off k‖ < ε_cr := fun k => (hw_off_norm k).trans_le (min_le_right _ _)
  have hw_off_le1 : ∀ k : Fin 2, ‖w_off k‖ ≤ 1 := fun k => by linarith only [hw_off_norm k, hεb_le]
  have hw_off_ne : w_off 0 ≠ w_off 1 := fun h => by
    have h0 := congrArg (fun v : Euc2 => v 0) h
    simp only [w_off, Matrix.cons_val_zero, Matrix.cons_val_one] at h0; linarith only [h0, hρ0]
  have hw_off_inj : ∀ a b : Fin 2, a ≠ b → w_off a ≠ w_off b := fun a b hab => by
    rcases hyb_fin2_cases a with rfl | rfl <;> rcases hyb_fin2_cases b with rfl | rfl
    · exact absurd rfl hab
    · exact hw_off_ne
    · exact hw_off_ne.symm
    · exact absurd rfl hab
  -- Step 2: Shrink `V_amb` and `W_tor` to completely avoid `Avoid := range D_self.disc.core ∪ K_box`!
  let V_amb' : Set M := V_amb ∩ Avoidᶜ
  have hVamb'_open : IsOpen V_amb' := hVamb_open.inter hAvoid_closed.isOpen_compl
  have hVamb'_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb' := fun x hx =>
    ⟨hVamb_tor hx, fun hS => Set.disjoint_left.mp hAvoid_disj_tor hS hx⟩
  have hVamb'_K : Disjoint V_amb' K := hVamb_K.mono_left inter_subset_left
  have htor_cpt : IsCompact modelPuncturedTorus4D := v2Asm_isCompact_modelPuncturedTorus4D
  obtain ⟨W_tor0, _, hWtor0_open, htor_sub_W0, hW0_sub_dom, htor_injW0, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  let W_tor : Set Euc4 := W_tor0 ∩ (S.torusMap j) ⁻¹' Avoidᶜ
  have hWtor_open : IsOpen W_tor :=
    ((S.contMDiffOn_torusMap j).continuousOn.mono hW0_sub_dom).isOpen_inter_preimage
      hWtor0_open hAvoid_closed.isOpen_compl
  have htor_sub_W : modelPuncturedTorus4D ⊆ W_tor := fun z hz =>
    ⟨htor_sub_W0 hz, fun hS => Set.disjoint_left.mp hAvoid_disj_tor hS ⟨z, hz, rfl⟩⟩
  have hW_sub_dom : W_tor ⊆ S.torusOpenDom j := inter_subset_left.trans hW0_sub_dom
  have htor_injW : Set.InjOn (S.torusMap j) W_tor := htor_injW0.mono inter_subset_left
  have hWtor_disj_self : Disjoint (S.torusMap j '' W_tor) Avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨_, hw, rfl⟩ hS; exact hw.2 hS
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  have hKbase_closed : IsClosed K_base_M :=
    (((isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos).isCompact.image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)).isClosed
  let V_int : Set M := V_amb' ∩ K_base_Mᶜ
  have hVint_open : IsOpen V_int := hVamb'_open.inter hKbase_closed.isOpen_compl
  have hVint_K : Disjoint V_int K := hVamb'_K.mono_left inter_subset_left
  have hVint_disj_self : Disjoint V_int Avoid :=
    Set.disjoint_left.mpr fun _ hx hS => hx.1.2 hS
  have hC2_closed : IsClosed (Set.range C₂.disc.framing) := (isCompact_range C₂.disc.framing.continuous).isClosed
  let V_pants : Set M := V_amb' ∩ (Set.range C₂.disc.framing)ᶜ
  have hVpants_open : IsOpen V_pants := hVamb'_open.inter hC2_closed.isOpen_compl
  have hbasisA_props : ∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧ torusBasisAMap p ∈ torusThickOpenDom ∧
      (torusThickInvPhi (torusBasisAMap p)) 0 < 1 / 4 ∧
      1 / 16 < ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 := fun p => by
    have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith [norm_nonneg torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
      have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have hφ_gt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have htor : torusBasisAMap p ∈ modelPuncturedTorus4D :=
      ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ⟩), ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hinv := torusThickInv_leftInverse hθ hφ hv
    refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor, ?_, ?_⟩
    · change (torusThickInvPhi (torusThickMap _ _ _)) 0 < 1 / 4
      rw [hinv.2.1]; simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, mul_one, mul_zero, sub_zero]; linarith
    · change 1 / 16 < ‖torusThickInvTheta (torusThickMap _ _ _) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusThickMap _ _ _) - torusBaseE0‖ ^ 2
      rw [hinv.1, hinv.2.1]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  have hVpants_tor : S.torusMap j '' (modelPuncturedTorus4D ∩
      (torusThickOpenDom ∩ {w : Euc4 | 0 < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})) ⊆ V_pants := by
    rintro _ ⟨w, ⟨hw_tor, _, _, hw_gt⟩, rfl⟩
    refine ⟨hVamb'_tor ⟨w, hw_tor, rfl⟩, ?_⟩
    rintro ⟨p, hpEq⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · exact Set.disjoint_left.mp hC2_disj ⟨p, mem_ball_zero_iff.mpr hlt, hpEq⟩
        (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw_tor, rfl⟩))
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      have hbq : C₂.disc.framing p = S.torusMap j (torusBasisAMap q) :=
        (C₂.disc.agrees_boundary q).trans (S.basisA_eq j q)
      have hw_eq : w = torusBasisAMap q := S.injOn_torus j hw_tor (hbasisA_props q).1 (hpEq.symm.trans hbq)
      have h78 : 7 / 8 < (torusThickInvPhi w) 0 := hw_gt
      rw [hw_eq] at h78; linarith [(hbasisA_props q).2.2.1]
  obtain ⟨ε, U_base, F_base, hε, hUbase_open, hPpants_sub, hFbase_cd, hFbase_bij, hFbase_inj,
    hFbase_phi78, hFbase_img, hFbase_not_base, hFbase_outer, hFbase_neg, hFbase_pos, _⟩ :=
    torusPantsBase4D S j W_tor hWtor_open htor_sub_W hW_sub_dom V_pants hVpants_open hVpants_tor
  have hbasisA_in_Vint : Set.range (S.toThickened.basisA j).map ⊆ V_int := by
    rintro _ ⟨p, rfl⟩; rw [S.basisA_eq j p]
    exact ⟨hVamb'_tor ⟨_, (hbasisA_props p).1, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j (hbasisA_props p).1 (hbasisA_props p).2.2.2⟩
  -- Step 3: Build the two exact sign-separated bent caps `D_neg_raw`, `D_pos_raw`, reparametrize + `radZoom 42`!
  have mkBdy : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ b_s : FramedDiskBoundary M K,
        ∀ p : attachingRegion,
          b_s.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1) := fun sgn hsgn => by
    have habs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with rfl | rfl <;> norm_num
    let f : attachingRegion → Euc4 := fun p => torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1
    have hf_tor : ∀ p, f p ∈ modelPuncturedTorus4D := fun p =>
      ⟨((⟨p.1.1.1, p.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 habs)⟩),
        p.1.2), ⟨by
          change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
          rw [norm_sq_chordS1_sub_e0 habs]
          rcases hsgn with rfl | rfl <;> linarith only [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], mem_univ _⟩, rfl⟩
    have hf_cont : Continuous f := by
      unfold f torusThickMap
      have h1 : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc2)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h2))).smul h1).prodMk
          ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h2))).smul continuous_const))
    have hcomp_cont : Continuous (fun p : attachingRegion => S.torusMap j (f p)) :=
      (S.contMDiffOn_torusMap j).continuousOn.comp_continuous hf_cont fun p => S.torus_subset_dom j (hf_tor p)
    have hcomp_inj : Function.Injective (fun p : attachingRegion => S.torusMap j (f p)) := fun p₁ p₂ hEq => by
      have hfEq := S.injOn_torus j (hf_tor p₁) (hf_tor p₂) hEq
      have hi1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₁.2) (norm_chordS1 habs) (mem_closedBall_zero_iff.mp p₁.1.2.2)
      have hi2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₂.2) (norm_chordS1 habs) (mem_closedBall_zero_iff.mp p₂.1.2.2)
      have hu : p₁.1.1.1 = p₂.1.1.1 := by rw [← hi1.1, ← hi2.1]; exact congrArg torusThickInvTheta hfEq
      have hv : p₁.1.2.1 = p₂.1.2.1 := by rw [← hi1.2.2, ← hi2.2.2]; exact congrArg torusThickInvV hfEq
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
    have hcomp_att : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ⟨{ map := fun p => S.torusMap j (f p)
             isEmbedding := (hcomp_cont.isClosedEmbedding hcomp_inj).isEmbedding
             disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
               rintro _ ⟨p, rfl⟩; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hf_tor p, rfl⟩)) },
      fun _ => rfl⟩
  obtain ⟨b_neg_raw, hb_neg_raw⟩ := mkBdy (-1) (Or.inr rfl)
  obtain ⟨b_pos_raw, hb_pos_raw⟩ := mkBdy 1 (Or.inl rfl)
  obtain ⟨D_neg_raw, hDn_rng, hDn_openW, hDn_openM, hDn_col, _, hDn_ch_col, hDn_disj_opp, hDn_inner, hDn_core⟩ :=
    torusBendCap4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C₂ hC2_disj hC2_col false
      b_neg_raw (by simpa [bendSgn] using hb_neg_raw) V_int hVint_open hbasisA_in_Vint hVint_K
  obtain ⟨D_pos_raw, hDp_rng, hDp_openW, hDp_openM, hDp_col, _, hDp_ch_col, hDp_disj_opp, hDp_inner, hDp_core⟩ :=
    torusBendCap4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C₂ hC2_disj hC2_col true
      b_pos_raw (by simpa [bendSgn] using hb_pos_raw) V_int hVint_open hbasisA_in_Vint hVint_K
  -- Notice: `{1/3 ≤ ‖u‖}` collars of BOTH `D_neg_raw` and `D_pos_raw` are disjoint from `Avoid`!
  have hBend_col_disj_self : ∀ (pos : Bool),
      Disjoint ((bendSubCap4D C₂ pos).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1})
        Avoid := fun pos => by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp, _⟩, rfl⟩ hS
    have hv_ex : ∃ vp : ClosedD2, (bendSubCap4D C₂ pos).disc.framing p = C₂.disc.framing (p.1, vp) := by
      cases pos <;> exact ⟨_, rfl⟩
    obtain ⟨vp, hvp⟩ := hv_ex
    exact Set.disjoint_left.mp hC2_col_disj_self ⟨(p.1, vp), hp, hvp.symm⟩ hS
  have hDn_col_disj_self : Disjoint (D_neg_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖})
      Avoid :=
    (Disjoint.union_left (hWtor_disj_self.mono_left (image_mono inter_subset_left))
      (hBend_col_disj_self false)).mono_left hDn_ch_col
  have hDp_col_disj_self : Disjoint (D_pos_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖})
      Avoid :=
    (Disjoint.union_left (hWtor_disj_self.mono_left (image_mono inter_subset_left))
      (hBend_col_disj_self true)).mono_left hDp_ch_col
  have hraw_disj_01 : Disjoint (D_neg_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖})
      (Set.range D_pos_raw.disc.framing) := by
    rw [Set.disjoint_left]; rintro y hy0 ⟨q, hqEq⟩
    by_cases hq_ge : 1 / 3 ≤ ‖(q.1 : Euc2)‖
    · have hy1 : y ∈ D_pos_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} := ⟨q, hq_ge, hqEq⟩
      rcases hDn_ch_col hy0 with ⟨w0, hw0, rfl⟩ | ⟨p0, _, rfl⟩
      · rcases hDp_ch_col hy1 with ⟨w1, hw1, hEq⟩ | ⟨p1, _, hEq⟩
        · have hw := htor_injW hw0.1 hw1.1 hEq.symm
          have hlt : 0 < (-1 : ℝ) * (torusThickInvPhi w0) 1 := by simpa [bendSgn] using hw0.2.2
          have hgt : 0 < (1 : ℝ) * (torusThickInvPhi w1) 1 := by simpa [bendSgn] using hw1.2.2
          rw [hw] at hlt; linarith
        · exact Set.disjoint_left.mp hDn_disj_opp hy0 ⟨p1, hEq⟩
      · exact Set.disjoint_left.mp hDp_disj_opp hy1 ⟨p0, rfl⟩
    · exact Set.disjoint_left.mp hDn_disj_opp hy0 (hqEq ▸ hDp_inner q (not_le.mp hq_ge))
  have hraw_disj_10 : Disjoint (D_pos_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖})
      (Set.range D_neg_raw.disc.framing) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨q, hqEq⟩
    by_cases hq_ge : 1 / 3 ≤ ‖(q.1 : Euc2)‖
    · have hy0 : y ∈ D_neg_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} := ⟨q, hq_ge, hqEq⟩
      rcases hDp_ch_col hy1 with ⟨w1, hw1, rfl⟩ | ⟨p1, _, rfl⟩
      · rcases hDn_ch_col hy0 with ⟨w0, hw0, hEq⟩ | ⟨p0, _, hEq⟩
        · have hw := htor_injW hw1.1 hw0.1 hEq.symm
          have hgt : 0 < (1 : ℝ) * (torusThickInvPhi w1) 1 := by simpa [bendSgn] using hw1.2.2
          have hlt : 0 < (-1 : ℝ) * (torusThickInvPhi w0) 1 := by simpa [bendSgn] using hw0.2.2
          rw [hw] at hgt; linarith
        · exact Set.disjoint_left.mp hDp_disj_opp hy1 ⟨p0, hEq⟩
      · exact Set.disjoint_left.mp hDn_disj_opp hy0 ⟨p1, rfl⟩
    · exact Set.disjoint_left.mp hDp_disj_opp hy1 (hqEq ▸ hDn_inner q (not_le.mp hq_ge))
  have ha42 : (1 : ℝ) ≤ 42 := by norm_num
  have ha42_ge : (4 : ℝ) / (1 - (19 / 20 : ℝ) ^ 2) ≤ 42 := by norm_num
  let D0_pre := ((D_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε)
  let D1_pre := ((D_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε)
  let D0 := D0_pre.radZoom ha42
  let D1 := D1_pre.radZoom ha42
  let c : Fin 2 → Euc2 := ![pantsHoleNeg, pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 6, 3 / 10]
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => Fin.cases
    (((b_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε))
    (fun _ => (((b_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε))) k
  let D_k : ∀ k : Fin 2, SmoothCap4D (b_k k) := fun k => Fin.cases D0 (fun _ => D1) k
  let ψ : Fin 2 → Euc2 → Euc2 := fun k u =>
    -(if k = 0 then mobiusNeg2D (conjEps2D ε (radZoom2D 42 u)) else mobiusPos2D (conjEps2D ε (radZoom2D 42 u)))
  let ψ_inv : Fin 2 → Euc2 → Euc2 := fun k z =>
    radZoomInv2D 42 (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))
  have hψ_le1 : ∀ (k : Fin 2) (u : Euc2), ‖u‖ ≤ 1 → ‖ψ k u‖ ≤ 1 := fun k u hu => by
    have hr1 : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by
      rw [hyb_conjEps2D_norm hε]; exact (radZoom2D_norm_le_one_iff ha42 u).mpr hu
    dsimp only [ψ]; rw [norm_neg]; split_ifs
    · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by linarith)).mpr hr1
    · exact (DiscAuto2D.mobiusPos.norm_le_one_iff _ (by linarith)).mpr hr1
  have hψ_leftInv : ∀ (k : Fin 2) (u : Euc2), ‖u‖ ≤ 1 → ψ_inv k (ψ k u) = u := fun k u hu => by
    have hr1 : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by
      rw [hyb_conjEps2D_norm hε]; exact (radZoom2D_norm_le_one_iff ha42 u).mpr hu
    dsimp only [ψ_inv, ψ]; rw [neg_neg]; split_ifs
    · rw [mobiusNeg2D_invol (by linarith), hyb_conjEps2D_invol hε, radZoom2D_leftInv ha42]
    · rw [mobiusPos2D_leftInv (by linarith), hyb_conjEps2D_invol hε, radZoom2D_leftInv ha42]
  have hψ_rightInv : ∀ (k : Fin 2) (z : Euc2), ‖z‖ ≤ 1 → ψ k (ψ_inv k z) = z := fun k z hz => by
    have hm1 : ‖if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)‖ ≤ 1 := by
      split_ifs
      · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by rw [norm_neg]; linarith)).mpr (by rw [norm_neg]; exact hz)
      · exact DiscAuto2D.mobiusPos.inv_norm_le_one (-z) (by rw [norm_neg]; exact hz)
    have hcm1 : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ≤ 1 := by
      rw [hyb_conjEps2D_norm hε]; exact hm1
    have hdom : (42 - 1 : ℝ) * ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 < 42 := by
      have hsq : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 ≤ 1 := by
        nlinarith only [hcm1, norm_nonneg (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))]
      linarith only [hsq]
    dsimp only [ψ, ψ_inv]
    rw [radZoom2D_rightInv ha42 hdom, hyb_conjEps2D_invol hε]; split_ifs
    · rw [mobiusNeg2D_invol (by rw [norm_neg]; linarith), neg_neg]
    · rw [mobiusPos2D_rightInv (by rw [norm_neg]; linarith), neg_neg]
  have hψ_inv_le1 : ∀ (k : Fin 2) (z : Euc2), ‖z‖ ≤ 1 → ‖ψ_inv k z‖ ≤ 1 := fun k z hz => by
    have hm1 : ‖if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)‖ ≤ 1 := by
      split_ifs
      · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by rw [norm_neg]; linarith)).mpr (by rw [norm_neg]; exact hz)
      · exact DiscAuto2D.mobiusPos.inv_norm_le_one (-z) (by rw [norm_neg]; exact hz)
    have hcm1 : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ≤ 1 := by
      rw [hyb_conjEps2D_norm hε]; exact hm1
    have hdom : (42 - 1 : ℝ) * ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 < 42 := by
      have hsq : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 ≤ 1 := by
        nlinarith only [hcm1, norm_nonneg (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))]
      linarith only [hsq]
    exact (radZoom2D_norm_le_one_iff ha42 _).mp ((radZoom2D_rightInv ha42 hdom).symm ▸ hcm1)
  have hψ_collar_gt : ∀ (k : Fin 2) (u : Euc2), 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → 1 / 3 < ‖ψ k u‖ := fun k u hlo hhi => by
    have hr_gt : 19 / 20 < ‖radZoom2D 42 u‖ := radZoom2D_norm_gt_of_ge_half (by norm_num) (by norm_num) ha42 ha42_ge hlo
    have hr_le : ‖radZoom2D 42 u‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha42 u).mpr hhi
    have hc_gt : 19 / 20 ≤ ‖conjEps2D ε (radZoom2D 42 u)‖ := by rw [hyb_conjEps2D_norm hε]; exact hr_gt.le
    have hc_le : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by rw [hyb_conjEps2D_norm hε]; exact hr_le
    dsimp only [ψ]; rw [norm_neg]; split_ifs
    · exact mobiusNeg2D_norm_gt_third_of_ge hc_gt hc_le
    · exact mobiusPos2D_norm_gt_third_of_ge hc_gt hc_le
  have hψ_inv_lt_half : ∀ (k : Fin 2) (z : Euc2), ‖z‖ < 1 / 3 → ‖ψ_inv k z‖ < 1 / 2 := fun k z hz => by
    by_contra hge
    have h1 := hψ_collar_gt k (ψ_inv k z) (not_lt.mp hge) (hψ_inv_le1 k z (by linarith))
    rw [hψ_rightInv k z (by linarith)] at h1; linarith
  let mkRawH : Fin 2 → StandardHandle → StandardHandle := fun k p =>
    (⟨ψ k p.1.1, mem_closedBall_zero_iff.mpr (hψ_le1 k p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have hD0_framing : ∀ p : StandardHandle, D0.disc.framing p = D_neg_raw.disc.framing (mkRawH 0 p) := fun _ => rfl
  have hD1_framing : ∀ p : StandardHandle, D1.disc.framing p = D_pos_raw.disc.framing (mkRawH 1 p) := fun _ => rfl
  -- Step 4: Glue `D_k` into `F_M := S.torusMap j ∘ F_base` via `glueCapsIntoPuncturedBase4D_exact` (`m = 2`)!
  let F_M : Euc4 → M := S.torusMap j ∘ F_base
  let U_M : Set Euc4 := U_base ∩ F_base ⁻¹' (S.torusOpenDom j)
  have hUM_open : IsOpen U_M := hFbase_cd.continuousOn.isOpen_inter_preimage hUbase_open (S.isOpen_torusOpenDom j)
  have hFM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_M U_M :=
    (S.contMDiffOn_torusMap j).comp (hFbase_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFM_bij : ∀ z ∈ U_M, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_M z) ∘ F_M) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (F_base z)) ∘ S.torusMap j) (F_base z) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.torusMap j (F_base z))) (S.torusMap j (F_base z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (F_base z) hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ F_base z := (hFbase_cd.contDiffAt (hUbase_open.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (F_base z)) ∘ S.torusMap j) ∘ F_base) z)
    rw [fderiv_comp z h1 h2]
    exact (S.bij_fderiv_torusMap j (F_base z) hz.2).comp (hFbase_bij z hz.1)
  have hPeq : {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖} =
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖} := by
    ext p; constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ k; fin_cases k <;> assumption
  have hFM_dom : handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖} ⊆ U_M := by
    rw [hPeq]; intro z hz; exact ⟨hPpants_sub hz, hW_sub_dom (hFbase_phi78 z hz).1⟩
  have hFM_inj : Set.InjOn F_M (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}) := by
    rw [hPeq]; intro z₁ hz₁ z₂ hz₂ hEq
    exact hFbase_inj hz₁ hz₂ (htor_injW (hFbase_phi78 z₁ hz₁).1 (hFbase_phi78 z₂ hz₂).1 hEq)
  have hFM_K : Disjoint (F_M '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖})) K := by
    rw [hPeq, Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyK
    rcases hFbase_img z hz with hT | hV
    · exact Set.disjoint_left.mp S.toThickened.disjoint_K (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)) hyK
    · exact Set.disjoint_left.mp hVamb'_K hV.1 hyK
  have hD_open_disj : ∀ k : Fin 2,
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_M '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin 2, r l ≤ ‖(p.1 : Euc2) - c l‖})) := fun k => by
    rw [hPeq, Set.disjoint_left]; rintro y hyD ⟨z, hzP, hyEq⟩
    have hD_sub : y ∈ (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
      fin_cases k
      · change y ∈ D0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} at hyD
        dsimp only [D0, D0_pre] at hyD
        rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
          SmoothCap4D.reparamDiscAuto_open_eq] at hyD
        exact hDn_openW hyD
      · change y ∈ D1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} at hyD
        dsimp only [D1, D1_pre] at hyD
        rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
          SmoothCap4D.reparamDiscAuto_open_eq] at hyD
        exact hDp_openW hyD
    rcases hD_sub with ⟨w, hw, hwEq⟩ | hC2
    · have hwEq' : w = F_base z := htor_injW hw.1 (hFbase_phi78 z hzP).1 (hwEq.trans hyEq.symm)
      have hlt : (torusThickInvPhi w) 0 < 7 / 8 := hw.2.2
      rw [hwEq'] at hlt; linarith [(hFbase_phi78 z hzP).2.2]
    · rcases hFbase_img z hzP with hT | hVp
      · exact Set.disjoint_left.mp hC2_disj hC2
          (by rw [← hyEq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))
      · rcases hC2 with ⟨p, _, hpEq⟩; exact hVp.2 ⟨p, hpEq.trans hyEq.symm⟩
  have hDk_col_inj : ∀ (k : Fin 2) (p q : StandardHandle),
      1 / 2 ≤ ‖(p.1 : Euc2)‖ → (D_k k).disc.framing p = (D_k k).disc.framing q → p = q := fun k p q hp hEq => by
    have hgt := hψ_collar_gt k p.1.1 hp (mem_closedBall_zero_iff.mp p.1.2)
    fin_cases k
    · change D0.disc.framing p = D0.disc.framing q at hEq
      rw [hD0_framing p, hD0_framing q] at hEq
      have hpair := hDn_col (mkRawH 0 p) (mkRawH 0 q) hgt.le hEq
      have hψeq : ψ 0 p.1.1 = ψ 0 q.1.1 := congrArg Subtype.val (Prod.mk.inj hpair).1
      have hu : p.1.1 = q.1.1 := by
        have := congrArg (ψ_inv 0) hψeq
        rwa [hψ_leftInv 0 _ (mem_closedBall_zero_iff.mp p.1.2), hψ_leftInv 0 _ (mem_closedBall_zero_iff.mp q.1.2)] at this
      exact Prod.ext (Subtype.ext hu) (Prod.mk.inj hpair).2
    · change D1.disc.framing p = D1.disc.framing q at hEq
      rw [hD1_framing p, hD1_framing q] at hEq
      have hpair := hDp_col (mkRawH 1 p) (mkRawH 1 q) hgt.le hEq
      have hψeq : ψ 1 p.1.1 = ψ 1 q.1.1 := congrArg Subtype.val (Prod.mk.inj hpair).1
      have hu : p.1.1 = q.1.1 := by
        have := congrArg (ψ_inv 1) hψeq
        rwa [hψ_leftInv 1 _ (mem_closedBall_zero_iff.mp p.1.2), hψ_leftInv 1 _ (mem_closedBall_zero_iff.mp q.1.2)] at this
      exact Prod.ext (Subtype.ext hu) (Prod.mk.inj hpair).2
  have hDk_col_disj : ∀ k l : Fin 2, k ≠ l →
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖})
        (Set.range (D_k l).disc.framing) := fun k l hkl => by
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
      have hgt := hψ_collar_gt 0 p.1.1 hp (mem_closedBall_zero_iff.mp p.1.2)
      exact Set.disjoint_left.mp hraw_disj_01
        ⟨mkRawH 0 p, hgt.le, (hD0_framing p).symm⟩ ⟨mkRawH 1 q, (hD1_framing q).symm.trans hq⟩
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
      have hgt := hψ_collar_gt 1 p.1.1 hp (mem_closedBall_zero_iff.mp p.1.2)
      exact Set.disjoint_left.mp hraw_disj_10
        ⟨mkRawH 1 p, hgt.le, (hD1_framing p).symm⟩ ⟨mkRawH 0 q, (hD0_framing q).symm.trans hq⟩
    · exact absurd rfl hkl
  have hcr_pos : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> simp [r]
  have hcr_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith only [hsq, norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith only [hsq, norm_nonneg pantsHolePos32]
  have hcr_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := by
    have hsep : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith only [hsq, norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · change (1 / 6 : ℝ) + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; linarith
    · change (3 / 10 : ℝ) + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev]; linarith
    · exact absurd rfl hne
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_M (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    fin_cases k
    · change b_neg_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusNeg.attachingCoord
        ((DiscAuto2D.conjEps hε).attachingCoord p))) =
        S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)))
      rw [hb_neg_raw, hFbase_neg p]; rfl
    · change b_pos_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusPos.attachingCoord
        ((DiscAuto2D.conjEps hε).attachingCoord p))) =
        S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)))
      rw [hb_pos_raw, hFbase_pos p]; rfl
  let sgn_k : Fin 2 → ℝ := fun k => if k = 0 then -1 else 1
  let W_ch : Fin 2 → Set Euc4 := fun k =>
    W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | 0 < sgn_k k * (torusThickInvPhi w) 1})
  have hWch_open : ∀ k : Fin 2, IsOpen (W_ch k) := fun k => by
    have hcont : ContinuousOn (fun w : Euc4 => sgn_k k * (torusThickInvPhi w) 1) torusThickOpenDom :=
      continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)
    exact hWtor_open.inter (hcont.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ))))
  let oppIdx : Fin 2 → Fin 2 := fun k => if k = 0 then 1 else 0
  let V_k : Fin 2 → Set M := fun k =>
    (V_int ∩ (S.torusMap j '' W_ch k)) ∩ (Set.range (D_k (oppIdx k)).disc.framing)ᶜ
  have hVk_open : ∀ k : Fin 2, IsOpen (V_k k) := fun k =>
    (hVint_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (hWch_open k)
      (inter_subset_left.trans hW_sub_dom))).inter (isCompact_range (D_k (oppIdx k)).disc.framing.continuous).isClosed.isOpen_compl
  have hVk_seam : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_k k := fun k => by
    rintro _ ⟨p, rfl⟩
    have hnot_opp : (b_k k).map p ∉ Set.range (D_k (oppIdx k)).disc.framing := by
      have hne_opp : k ≠ oppIdx k := by fin_cases k <;> decide
      have hm : (b_k k).map p ∈ (D_k k).disc.framing '' {q : StandardHandle | 1 / 2 ≤ ‖(q.1 : Euc2)‖} :=
        ⟨p.1, by change 1 / 2 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num,
          (D_k k).disc.agrees_boundary p⟩
      exact Set.disjoint_left.mp (hDk_col_disj k (oppIdx k) hne_opp) hm
    rw [hb_k_eq k p]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · fin_cases k
      · change S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))) ∈ V_int
        rw [hFbase_neg p]
        have hθ1 : ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1))‖ = 1 := by
          rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of (by rw [hyb_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 ((-1) * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; linarith only [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
             mem_univ _⟩, rfl⟩
        have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
        exact ⟨hVamb'_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor (by
          rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]; linarith only [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖])⟩
      · change S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))) ∈ V_int
        rw [hFbase_pos p]
        have hθ1 : ‖-(mobiusPos2D (conjEps2D ε p.1.1.1))‖ = 1 := by
          rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of (by rw [hyb_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 (1 * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; linarith only [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
             mem_univ _⟩, rfl⟩
        have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
        exact ⟨hVamb'_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor (by
          rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]; linarith only [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖])⟩
    · fin_cases k
      · change S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))) ∈ S.torusMap j '' W_ch 0
        rw [hFbase_neg p]
        have hθ1 : ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1))‖ = 1 := by
          rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of (by rw [hyb_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 ((-1) * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; linarith only [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
             mem_univ _⟩, rfl⟩
        refine ⟨_, ⟨htor_sub_W htor, modelPuncturedTorus4D_subset_openDom htor, ?_⟩, rfl⟩
        change 0 < sgn_k 0 * (torusThickInvPhi (torusThickMap _ _ _)) 1
        rw [(torusThickInv_leftInverse hθ1 hφ1 hv1).2.1]
        have hpos15 : 0 < Real.sqrt (1 - ((-1 : ℝ) * (1 / 2)) ^ 2 / 4) := Real.sqrt_pos.mpr (by norm_num)
        change 0 < (-1 : ℝ) * ((-1) * (1 / 2) * Real.sqrt (1 - ((-1) * (1 / 2)) ^ 2 / 4))
        nlinarith only [hpos15]
      · change S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))) ∈ S.torusMap j '' W_ch 1
        rw [hFbase_pos p]
        have hθ1 : ‖-(mobiusPos2D (conjEps2D ε p.1.1.1))‖ = 1 := by
          rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of (by rw [hyb_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 (1 * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; linarith only [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
             mem_univ _⟩, rfl⟩
        refine ⟨_, ⟨htor_sub_W htor, modelPuncturedTorus4D_subset_openDom htor, ?_⟩, rfl⟩
        change 0 < sgn_k 1 * (torusThickInvPhi (torusThickMap _ _ _)) 1
        rw [(torusThickInv_leftInverse hθ1 hφ1 hv1).2.1]
        have hpos15 : 0 < Real.sqrt (1 - ((1 : ℝ) * (1 / 2)) ^ 2 / 4) := Real.sqrt_pos.mpr (by norm_num)
        change 0 < (1 : ℝ) * (1 * (1 / 2) * Real.sqrt (1 - (1 * (1 / 2)) ^ 2 / 4))
        nlinarith only [hpos15]
    · rwa [← hb_k_eq k p]
  have hVk_K : ∀ k : Fin 2, Disjoint (V_k k) K := fun k => hVint_K.mono_left (inter_subset_left.trans inter_subset_left)
  have hVk_pw : Pairwise fun k l : Fin 2 => Disjoint (V_k k) (V_k l) := by
    intro k l hkl; rw [Set.disjoint_left]; intro y hyk hyl
    rcases hyk.1.2 with ⟨wk, hwk, rfl⟩
    rcases hyl.1.2 with ⟨wl, hwl, hEq⟩
    have hw := htor_injW hwk.1 hwl.1 hEq.symm
    have h1 : 0 < sgn_k k * (torusThickInvPhi wk) 1 := hwk.2.2
    have h2 : 0 < sgn_k l * (torusThickInvPhi wl) 1 := hwl.2.2
    rw [hw] at h1
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · have hs1 : sgn_k 0 = -1 := by simp [sgn_k]
      have hs2 : sgn_k 1 = 1 := by simp [sgn_k]
      change 0 < sgn_k 0 * _ at h1; change 0 < sgn_k 1 * _ at h2; rw [hs1] at h1; rw [hs2] at h2; linarith
    · have hs1 : sgn_k 1 = 1 := by simp [sgn_k]
      have hs2 : sgn_k 0 = -1 := by simp [sgn_k]
      change 0 < sgn_k 1 * _ at h1; change 0 < sgn_k 0 * _ at h2; rw [hs1] at h1; rw [hs2] at h2; linarith
    · exact absurd rfl hkl
  have hVk_disj_other : ∀ k l : Fin 2, k ≠ l → Disjoint (V_k k) (Set.range (D_k l).disc.framing) := fun k l hkl => by
    have hl : l = oppIdx k := by fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | rfl
    rw [hl]; exact disjoint_compl_left.mono_left inter_subset_right
  obtain ⟨D, ε_col, hε_col_pos, _, hD_far, hD_rng, hD_core_ev, hD_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact c r hcr_pos hcr_in hcr_disj
      F_M U_M hUM_open hFM_cd hFM_bij hFM_dom hFM_inj hFM_K
      (fun p => (hFbase_outer p).trans (hb_seam p).symm)
      b_k hb_k_eq D_k hD_open_disj hDk_col_inj hDk_col_disj
      V_k hVk_open hVk_seam hVk_K hVk_pw hVk_disj_other
  -- Step 5: Verify range containment and base disjointness of `D`!
  have hDk_rng_sub : ∀ k : Fin 2, Set.range (D_k k).disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_int := fun k => by
    fin_cases k
    · change Set.range D0.disc.framing ⊆ _
      dsimp only [D0, D0_pre]
      rw [SmoothCap4D.radZoom_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq]
      exact hDn_rng.trans (union_subset_union_left _ (union_subset_union_right _ hC2_rng))
    · change Set.range D1.disc.framing ⊆ _
      dsimp only [D1, D1_pre]
      rw [SmoothCap4D.radZoom_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq]
      exact hDp_rng.trans (union_subset_union_left _ (union_subset_union_right _ hC2_rng))
  have hDk_disj_base : ∀ k : Fin 2, Disjoint (Set.range (D_k k).disc.framing) K_base_M := fun k => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyB
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · have hyOpen : (D_k k).disc.framing p ∈
          (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
          V_int ∪ (C₂.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) := by
        have hm : (D_k k).disc.framing p ∈ (D_k k).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
          ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
        fin_cases k
        · change D0.disc.framing p ∈ D0.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
          dsimp only [D0, D0_pre] at hm
          rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
            SmoothCap4D.reparamDiscAuto_open_eq] at hm
          exact hDn_openM hm
        · change D1.disc.framing p ∈ D1.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
          dsimp only [D1, D1_pre] at hm
          rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
            SmoothCap4D.reparamDiscAuto_open_eq] at hm
          exact hDp_openM hm
      rcases hyOpen with (⟨w, ⟨hw_tor, _, hw_lt⟩, hwEq⟩ | hVi) | hC2
      · have hw_phi1 : ‖torusThickInvPhi w‖ = 1 := by
          rcases hw_tor with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
          rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.1]
          exact mem_sphere_zero_iff_norm.mp φ.2
        have hgt16 : 1 / 16 < ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 := by
          have hsq : ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 = 2 - 2 * (torusThickInvPhi w) 0 := by
            rw [euc2_norm_sq_expand]
            simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
            have hs := euc2_norm_sq_expand (torusThickInvPhi w); rw [hw_phi1] at hs; linarith only [hs]
          linarith only [hsq, sq_nonneg ‖torusThickInvTheta w - torusBaseE0‖, show (torusThickInvPhi w) 0 < 7 / 8 from hw_lt]
        exact torusMap_not_mem_base_of_punct_gt S j hw_tor hgt16 (hwEq.symm ▸ hyB)
      · exact hVi.2 hyB
      · exact Set.disjoint_left.mp hC2_disj hC2 (by rw [S.thickening_eq]; exact Or.inl hyB)
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      have hmem := (D_k k).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact (hVk_seam k ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hmem.symm⟩).1.1.2 hyB
  have hD_rng_final : Set.range D.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb := by
    intro y hy
    rcases hD_rng hy with (hB | hDk) | hV
    · rw [hPeq] at hB; rcases hB with ⟨z, hzP, rfl⟩
      rcases hFbase_img z hzP with hT | hVp
      · exact Or.inl (Or.inl hT)
      · exact Or.inr hVp.1.1
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      rcases hDk_rng_sub k hk with (hT | hC) | hVi
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hVi.1.1
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩; exact Or.inr hk.1.1.1.1
  have hD_disj_base : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) K_base_M := by
    rw [Set.disjoint_left]; rintro y hyOpen hyB
    have hyRng : y ∈ Set.range D.disc.framing := by rcases hyOpen with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hD_rng hyRng with (hB | hDk) | hV
    · rw [hPeq] at hB; rcases hB with ⟨_, ⟨p, hpP, rfl⟩, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact hFbase_not_base p hpP hlt hyB
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp D.open_disj_bdy hyOpen ⟨q, ((hFbase_outer q).trans (hb_seam q).symm).symm⟩
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩; exact Set.disjoint_left.mp (hDk_disj_base k) hk hyB
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩; exact hk.1.1.2 hyB
  -- Step 6: Coordinate maps `Φ k`, `Φ_inv k` and exact core germ on `{‖u - c k‖ < (1/2) * r k, ‖Φ k u‖ < 1/2}`!
  let Φ : Fin 2 → Euc2 → Euc2 := fun k u => (3 / 2 : ℝ) • ψ k ((r k)⁻¹ • (u - c k))
  let Φ_inv : Fin 2 → Euc2 → Euc2 := fun k x => c k + r k • ψ_inv k ((2 / 3 : ℝ) • x)
  have hΦ_leftInv : ∀ (k : Fin 2) (u : Euc2), ‖u - c k‖ ≤ r k → Φ_inv k (Φ k u) = u := fun k u hu => by
    have hn : ‖(r k)⁻¹ • (u - c k)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k), inv_mul_le_iff₀ (hcr_pos k), mul_one]; exact hu
    dsimp only [Φ_inv, Φ]
    rw [smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul, hψ_leftInv k _ hn,
      smul_smul, mul_inv_cancel₀ (hcr_pos k).ne', one_smul, add_sub_cancel]
  have hΦ_rightInv : ∀ (k : Fin 2) (x : Euc2), ‖x‖ < 1 / 2 → Φ k (Φ_inv k x) = x := fun k x hx => by
    have hn : ‖(2 / 3 : ℝ) • x‖ < 1 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith
    dsimp only [Φ, Φ_inv]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hcr_pos k).ne', one_smul,
      hψ_rightInv k _ (by linarith), smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul]
  have hΦ_inv_hole : ∀ (k : Fin 2) (x : Euc2), ‖x‖ < 1 / 2 →
      ‖Φ_inv k x - c k‖ < (1 / 2) * r k ∧ ‖Φ_inv k x‖ < 1 := fun k x hx => by
    have hn : ‖(2 / 3 : ℝ) • x‖ < 1 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith
    have hψlt := hψ_inv_lt_half k _ hn
    have hd : ‖Φ_inv k x - c k‖ < (1 / 2) * r k := by
      dsimp only [Φ_inv]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos k)]
      nlinarith only [hψlt, hcr_pos k]
    refine ⟨hd, ?_⟩
    calc ‖Φ_inv k x‖ = ‖c k + (Φ_inv k x - c k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c k‖ + ‖Φ_inv k x - c k‖ := norm_add_le _ _
      _ < ‖c k‖ + r k := by linarith [hcr_pos k]
      _ < 1 := hcr_in k
  have hD_core_germ : ∀ (k : Fin 2) (u : Euc2),
      ‖u - c k‖ < (1 / 2) * r k → ‖Φ k u‖ < 1 / 2 →
      discCoreMap4D D.disc =ᶠ[𝓝 u] discOffsetCore4D C₁.disc (w_off k) ∘ Φ k := by
    intro k u hu hΦu
    let u' : Euc2 := (r k)⁻¹ • (u - c k)
    have hu'_lt : ‖u'‖ < 1 / 2 := by
      dsimp only [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k), inv_mul_lt_iff₀ (hcr_pos k)]
      linarith
    have hψ_lt : ‖ψ k u'‖ < 1 / 3 := by
      have h1 : ‖(3 / 2 : ℝ) • ψ k u'‖ < 1 / 2 := hΦu
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1; linarith
    have hev1 : discCoreMap4D D.disc =ᶠ[𝓝 u] fun x => discCoreMap4D (D_k k).disc ((r k)⁻¹ • (x - c k)) := by
      have h4 := hD_core_ev k (euc2ProdToEuc4 (u, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
      have hcont : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
        euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
      refine (h4.comp_tendsto hcont.continuousAt.tendsto).mono fun x hx => ?_
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hx
    have haff_cont : Continuous (fun x : Euc2 => (r k)⁻¹ • (x - c k)) :=
      Continuous.const_smul (continuous_id.sub continuous_const) (r k)⁻¹
    have hψ_ev : discCoreMap4D (D_k k).disc =ᶠ[𝓝 u'] fun x =>
        C₂.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • ψ k x, WithLp.toLp 2 ![-(sgn_k k * (1 / 2)), 0])) := by
      have hrz_cont : Continuous (radZoom2D 42) := (contDiff_radZoom2D ha42).continuous
      have hrz_le : ‖radZoom2D 42 u'‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha42 u').mpr (by linarith)
      have hcj_le : ‖conjEps2D ε (radZoom2D 42 u')‖ ≤ 1 := by rw [hyb_conjEps2D_norm hε]; exact hrz_le
      fin_cases k
      · have hm_le : ‖mobiusNeg2D (conjEps2D ε (radZoom2D 42 u'))‖ ≤ 1 :=
          (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by linarith)).mpr hcj_le
        have h_rz : discCoreMap4D D0.disc =ᶠ[𝓝 u'] discCoreMap4D D0_pre.disc ∘ radZoom2D 42 :=
          Filter.EventuallyEq.of_eq (funext (D0_pre.radZoom_core_props orient ha42).1)
        have h_e1 : discCoreMap4D D0_pre.disc =ᶠ[𝓝 (radZoom2D 42 u')]
            discCoreMap4D ((D_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).disc ∘ conjEps2D ε :=
          discCoreMap4D_reparamDiscAuto_ev _ (DiscAuto2D.conjEps hε) hrz_le
        have h_e2 : discCoreMap4D ((D_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).disc =ᶠ[𝓝 (conjEps2D ε (radZoom2D 42 u'))]
            discCoreMap4D (D_neg_raw.reparamDiscAuto DiscAuto2D.neg).disc ∘ mobiusNeg2D :=
          discCoreMap4D_reparamDiscAuto_ev _ DiscAuto2D.mobiusNeg hcj_le
        have h_e3 : discCoreMap4D (D_neg_raw.reparamDiscAuto DiscAuto2D.neg).disc =ᶠ[𝓝 (mobiusNeg2D (conjEps2D ε (radZoom2D 42 u')))]
            discCoreMap4D D_neg_raw.disc ∘ (fun y : Euc2 => -y) :=
          discCoreMap4D_reparamDiscAuto_ev _ DiscAuto2D.neg hm_le
        have h_e4 := hDn_core (ψ 0 u') hψ_lt
        have hc1 : ContinuousAt (radZoom2D 42) u' := hrz_cont.continuousAt
        have hc2 : ContinuousAt (conjEps2D ε ∘ radZoom2D 42) u' := (hyb_contDiff_conjEps2D ε).continuous.continuousAt.comp hc1
        have hmob : ContinuousAt mobiusNeg2D (conjEps2D ε (radZoom2D 42 u')) :=
          DiscAuto2D.mobiusNeg.contDiffOn_toFun.continuousOn.continuousAt
            ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith only [hcj_le] : ‖conjEps2D ε (radZoom2D 42 u')‖ < 5 / 4))
        have hc3 : ContinuousAt (mobiusNeg2D ∘ (conjEps2D ε ∘ radZoom2D 42)) u' :=
          ContinuousAt.comp (f := conjEps2D ε ∘ radZoom2D 42) hmob hc2
        have hc4 : ContinuousAt (ψ 0) u' := continuous_neg.continuousAt.comp hc3
        exact h_rz.trans ((h_e1.comp_tendsto hc1.tendsto).trans
          ((h_e2.comp_tendsto hc2.tendsto).trans ((h_e3.comp_tendsto hc3.tendsto).trans (h_e4.comp_tendsto hc4.tendsto))))
      · have hm_le : ‖mobiusPos2D (conjEps2D ε (radZoom2D 42 u'))‖ ≤ 1 :=
          (DiscAuto2D.mobiusPos.norm_le_one_iff _ (by linarith only [hcj_le])).mpr hcj_le
        have h_rz : discCoreMap4D D1.disc =ᶠ[𝓝 u'] discCoreMap4D D1_pre.disc ∘ radZoom2D 42 :=
          Filter.EventuallyEq.of_eq (funext (D1_pre.radZoom_core_props orient ha42).1)
        have h_e1 : discCoreMap4D D1_pre.disc =ᶠ[𝓝 (radZoom2D 42 u')]
            discCoreMap4D ((D_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).disc ∘ conjEps2D ε :=
          discCoreMap4D_reparamDiscAuto_ev _ (DiscAuto2D.conjEps hε) hrz_le
        have h_e2 : discCoreMap4D ((D_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).disc =ᶠ[𝓝 (conjEps2D ε (radZoom2D 42 u'))]
            discCoreMap4D (D_pos_raw.reparamDiscAuto DiscAuto2D.neg).disc ∘ mobiusPos2D :=
          discCoreMap4D_reparamDiscAuto_ev _ DiscAuto2D.mobiusPos hcj_le
        have h_e3 : discCoreMap4D (D_pos_raw.reparamDiscAuto DiscAuto2D.neg).disc =ᶠ[𝓝 (mobiusPos2D (conjEps2D ε (radZoom2D 42 u')))]
            discCoreMap4D D_pos_raw.disc ∘ (fun y : Euc2 => -y) :=
          discCoreMap4D_reparamDiscAuto_ev _ DiscAuto2D.neg hm_le
        have h_e4 := hDp_core (ψ 1 u') hψ_lt
        have hc1 : ContinuousAt (radZoom2D 42) u' := hrz_cont.continuousAt
        have hc2 : ContinuousAt (conjEps2D ε ∘ radZoom2D 42) u' := (hyb_contDiff_conjEps2D ε).continuous.continuousAt.comp hc1
        have hmob : ContinuousAt mobiusPos2D (conjEps2D ε (radZoom2D 42 u')) :=
          DiscAuto2D.mobiusPos.contDiffOn_toFun.continuousOn.continuousAt
            ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith only [hcj_le] : ‖conjEps2D ε (radZoom2D 42 u')‖ < 5 / 4))
        have hc3 : ContinuousAt (mobiusPos2D ∘ (conjEps2D ε ∘ radZoom2D 42)) u' :=
          ContinuousAt.comp (f := conjEps2D ε ∘ radZoom2D 42) hmob hc2
        have hc4 : ContinuousAt (ψ 1) u' := continuous_neg.continuousAt.comp hc3
        exact h_rz.trans ((h_e1.comp_tendsto hc1.tendsto).trans
          ((h_e2.comp_tendsto hc2.tendsto).trans ((h_e3.comp_tendsto hc3.tendsto).trans (h_e4.comp_tendsto hc4.tendsto))))
    have hΦ_contAt : ContinuousAt (Φ k) u :=
      (hyb_det_fderiv_phiHole hε k (c k) (hcr_pos k) (by linarith only [hu'_lt] : ‖(r k)⁻¹ • (u - c k)‖ ≤ 1)).1.continuousAt
    have hΦ_ball : {x : Euc2 | ‖Φ k x‖ < 5 / 8} ∈ 𝓝 u :=
      hΦ_contAt.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖Φ k u‖ < 5 / 8 from hΦu.trans (by norm_num)))
    filter_upwards [hev1, hψ_ev.comp_tendsto haff_cont.continuousAt.tendsto, hΦ_ball] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx2 ⊢
    rw [hx1, hx2]
    change C₁.disc.extMap (thinNormalMap4D ρ (5 / 8) (euc2ProdToEuc4 (Φ k x, WithLp.toLp 2 ![-(sgn_k k * (1 / 2)), 0]))) =
      C₁.disc.extMap (euc2ProdToEuc4 (Φ k x, w_off k))
    rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact le_of_lt hx3)]
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; apply congrArg euc2ProdToEuc4
    apply Prod.ext
    · rfl
    · change ρ • (WithLp.toLp 2 ![-(sgn_k k * (1 / 2)), 0] : Euc2) = w_off k
      rcases hyb_fin2_cases k with rfl | rfl <;>
        (ext i; rcases hyb_fin2_cases i with rfl | rfl <;>
          (simp only [sgn_k, w_off, ↓reduceIte, Fin.reduceEq, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
  -- Unique hole index for any `u` with `‖u - c k‖ < (1/2) * r k`:
  have hhole_uniq : ∀ (k l : Fin 2) (u : Euc2), ‖u - c k‖ < (1 / 2) * r k → ‖u - c l‖ < (1 / 2) * r l → k = l := by
    intro k l u hk hl; by_contra hne
    have hsep := hcr_disj hne
    have htri : ‖c k - c l‖ ≤ ‖u - c k‖ + ‖u - c l‖ := by
      rw [show c k - c l = (u - c l) - (u - c k) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    linarith only [hsep, htri, hk, hl, hcr_pos k, hcr_pos l]
  have hoff_diff : ∀ (m : M) (w : Euc2) (x : Euc2), discOffsetCore4D C₁.disc w x ∈ (chartAt Euc4 m).source →
      DifferentiableAt ℝ (chartAt Euc4 m ∘ discOffsetCore4D C₁.disc w) x := fun m w x hm => by
    let e := chartAt Euc4 m
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discOffsetCore4D C₁.disc w x) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt (e.open_source.mem_nhds hm)
    have hcm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discOffsetCore4D C₁.disc w) x :=
      C₁.disc.contMDiff_extMap.contMDiffAt.comp x
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp x hcm)).differentiableAt (by simp)
  -- Step 7: Self-DP classification & exact 4-block cancellation (`∑ self-DP signs = 0`)!
  have hDP_classify : ∀ u₁ u₂ : Euc2, u₁ ∈ ClosedD2 → u₂ ∈ ClosedD2 → u₁ ≠ u₂ →
      discCoreMap4D D.disc u₁ = discCoreMap4D D.disc u₂ →
      ∃ (k₁ k₂ : Fin 2), ‖u₁ - c k₁‖ < (1 / 2) * r k₁ ∧ ‖u₂ - c k₂‖ < (1 / 2) * r k₂ ∧
        ‖Φ k₁ u₁‖ < 1 / 2 ∧ ‖Φ k₂ u₂‖ < 1 / 2 ∧
        (Φ k₁ u₁ ≠ Φ k₂ u₂ ∨ w_off k₁ ≠ w_off k₂) ∧
        discOffsetCore4D C₁.disc (w_off k₁) (Φ k₁ u₁) = discOffsetCore4D C₁.disc (w_off k₂) (Φ k₂ u₂) := by
    intro u₁ u₂ hu₁ hu₂ hne hEq
    let p₁ : StandardHandle := (⟨u₁, hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p₂ : StandardHandle := (⟨u₂, hu₂⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpEq : D.disc.framing p₁ = D.disc.framing p₂ := by
      rw [← D.disc.extMap_eq, ← D.disc.extMap_eq]; exact hEq
    have hk1_ex : ∃ k₁ : Fin 2, ‖u₁ - c k₁‖ < (1 / 2) * r k₁ := by
      by_contra hno; push Not at hno
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hD_noncore_inj p₁ p₂ hno hpEq))
    have hk2_ex : ∃ k₂ : Fin 2, ‖u₂ - c k₂‖ < (1 / 2) * r k₂ := by
      by_contra hno; push Not at hno
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hD_noncore_inj p₂ p₁ hno hpEq.symm)).symm
    obtain ⟨k₁, hk1⟩ := hk1_ex; obtain ⟨k₂, hk2⟩ := hk2_ex
    have hD1_eq : discCoreMap4D D.disc u₁ = discCoreMap4D (D_k k₁).disc ((r k₁)⁻¹ • (u₁ - c k₁)) := by
      have h4 := (hD_core_ev k₁ (euc2ProdToEuc4 (u₁, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk1) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using h4
    have hD2_eq : discCoreMap4D D.disc u₂ = discCoreMap4D (D_k k₂).disc ((r k₂)⁻¹ • (u₂ - c k₂)) := by
      have h4 := (hD_core_ev k₂ (euc2ProdToEuc4 (u₂, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk2) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using h4
    have hu1'_lt : ‖(r k₁)⁻¹ • (u₁ - c k₁)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₁), inv_mul_lt_iff₀ (hcr_pos k₁)]; linarith only [hk1]
    have hu2'_lt : ‖(r k₂)⁻¹ • (u₂ - c k₂)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₂), inv_mul_lt_iff₀ (hcr_pos k₂)]; linarith only [hk2]
    have hψ_lt_of : ∀ (a b' : Fin 2) (ua ub : Euc2), ua ≠ ub →
        ‖(r a)⁻¹ • (ua - c a)‖ < 1 / 2 → ‖(r b')⁻¹ • (ub - c b')‖ < 1 / 2 →
        discCoreMap4D (D_k a).disc ((r a)⁻¹ • (ua - c a)) = discCoreMap4D (D_k b').disc ((r b')⁻¹ • (ub - c b')) →
        ‖ψ a ((r a)⁻¹ • (ua - c a))‖ < 1 / 3 := by
      intro a b' ua ub hne_u ha' hb' hEqab
      by_contra hge; push Not at hge
      let qa : StandardHandle := (⟨(r a)⁻¹ • (ua - c a), mem_closedBall_zero_iff.mpr (by linarith only [ha'])⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let qb : StandardHandle := (⟨(r b')⁻¹ • (ub - c b'), mem_closedBall_zero_iff.mpr (by linarith only [hb'])⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hqEq : (D_k a).disc.framing qa = (D_k b').disc.framing qb := by
        rw [← (D_k a).disc.extMap_eq, ← (D_k b').disc.extMap_eq]; exact hEqab
      by_cases hab : a = b'
      · subst hab
        fin_cases a
        · change D0.disc.framing qa = D0.disc.framing qb at hqEq
          rw [hD0_framing qa, hD0_framing qb] at hqEq
          have hpair := hDn_col (mkRawH 0 qa) (mkRawH 0 qb) hge hqEq
          have hinv := congrArg (ψ_inv 0) (congrArg Subtype.val (Prod.mk.inj hpair).1)
          rw [hψ_leftInv 0 _ (le_trans ha'.le (by norm_num)), hψ_leftInv 0 _ (le_trans hb'.le (by norm_num))] at hinv
          exact hne_u (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (hcr_pos 0).ne') hinv))
        · change D1.disc.framing qa = D1.disc.framing qb at hqEq
          rw [hD1_framing qa, hD1_framing qb] at hqEq
          have hpair := hDp_col (mkRawH 1 qa) (mkRawH 1 qb) hge hqEq
          have hinv := congrArg (ψ_inv 1) (congrArg Subtype.val (Prod.mk.inj hpair).1)
          rw [hψ_leftInv 1 _ (le_trans ha'.le (by norm_num)), hψ_leftInv 1 _ (le_trans hb'.le (by norm_num))] at hinv
          exact hne_u (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (hcr_pos 1).ne') hinv))
      · fin_cases a <;> fin_cases b'
        · exact absurd rfl hab
        · change D0.disc.framing qa = D1.disc.framing qb at hqEq
          rw [hD0_framing qa, hD1_framing qb] at hqEq
          exact Set.disjoint_left.mp hraw_disj_01 ⟨mkRawH 0 qa, hge, rfl⟩ ⟨mkRawH 1 qb, hqEq.symm⟩
        · change D1.disc.framing qa = D0.disc.framing qb at hqEq
          rw [hD1_framing qa, hD0_framing qb] at hqEq
          exact Set.disjoint_left.mp hraw_disj_10 ⟨mkRawH 1 qa, hge, rfl⟩ ⟨mkRawH 0 qb, hqEq.symm⟩
        · exact absurd rfl hab
    have hψ1_lt := hψ_lt_of k₁ k₂ u₁ u₂ hne hu1'_lt hu2'_lt (hD1_eq.symm.trans (hEq.trans hD2_eq))
    have hψ2_lt := hψ_lt_of k₂ k₁ u₂ u₁ hne.symm hu2'_lt hu1'_lt (hD2_eq.symm.trans (hEq.symm.trans hD1_eq))
    have hΦ1_lt : ‖Φ k₁ u₁‖ < 1 / 2 := by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hψ1_lt]
    have hΦ2_lt : ‖Φ k₂ u₂‖ < 1 / 2 := by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hψ2_lt]
    have h1_val := (hD_core_germ k₁ u₁ hk1 hΦ1_lt).self_of_nhds
    have h2_val := (hD_core_germ k₂ u₂ hk2 hΦ2_lt).self_of_nhds
    refine ⟨k₁, k₂, hk1, hk2, hΦ1_lt, hΦ2_lt, ?_, h1_val.symm.trans (hEq.trans h2_val)⟩
    by_cases hkk : k₁ = k₂
    · left; subst hkk; intro hΦeq
      have h1 := congrArg (Φ_inv k₁) hΦeq
      rw [hΦ_leftInv k₁ u₁ (by linarith only [hk1, hcr_pos k₁]), hΦ_leftInv k₁ u₂ (by linarith only [hk2, hcr_pos k₁])] at h1
      exact hne h1
    · right; exact hw_off_inj k₁ k₂ hkk
  let S₁ : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2}
  let _ : Fintype S₁ := hC1_fin.fintype
  have hpar_choose : ∀ k₁ k₂ : Fin 2,
      ∃ e : S₁ ≃ {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ w_off k₁ ≠ w_off k₂) ∧
          discOffsetCore4D C₁.disc (w_off k₁) p.1.1 = discOffsetCore4D C₁.disc (w_off k₂) p.2.1},
        ∀ p : S₁, manifoldTransverseSign4D orient (discOffsetCore4D C₁.disc (w_off k₁))
            (discOffsetCore4D C₁.disc (w_off k₂)) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1 :=
    fun k₁ k₂ => hpar_eqv (w_off k₁) (w_off k₂) (hw_off_lt_off k₁) (hw_off_lt_off k₂)
  choose e_blk he_blk_sgn using hpar_choose
  have hoff_lt_half : ∀ (k₁ k₂ : Fin 2) (x y : ClosedD2),
      (x ≠ y ∨ w_off k₁ ≠ w_off k₂) →
      discOffsetCore4D C₁.disc (w_off k₁) x.1 = discOffsetCore4D C₁.disc (w_off k₂) y.1 →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 := fun k₁ k₂ x y hne hEq => by
    let p₁ : StandardHandle := (x, ⟨w_off k₁, mem_closedBall_zero_iff.mpr (hw_off_le1 k₁)⟩)
    let p₂ : StandardHandle := (y, ⟨w_off k₂, mem_closedBall_zero_iff.mpr (hw_off_le1 k₂)⟩)
    have hfp : C₁.disc.framing p₁ = C₁.disc.framing p₂ := by
      rw [← C₁.disc.extMap_eq, ← C₁.disc.extMap_eq]; exact hEq
    constructor
    · by_contra hge
      have hp := hC1_col p₁ p₂ (not_lt.mp hge) hfp
      rcases hne with h | h
      · exact h (Prod.mk.inj hp).1
      · exact h (congrArg Subtype.val (Prod.mk.inj hp).2)
    · by_contra hge
      have hp := hC1_col p₂ p₁ (not_lt.mp hge) hfp.symm
      rcases hne with h | h
      · exact h (Prod.mk.inj hp).1.symm
      · exact h (congrArg Subtype.val (Prod.mk.inj hp).2).symm
  let toDP : (Fin 2 × Fin 2) × S₁ → orderedDPSet4D (discCoreMap4D D.disc) := fun ⟨⟨k₁, k₂⟩, p⟩ =>
    let q := (e_blk k₁ k₂ p).1
    let hlt := hoff_lt_half k₁ k₂ q.1 q.2 (e_blk k₁ k₂ p).2.1 (e_blk k₁ k₂ p).2.2
    let h1 := hΦ_inv_hole k₁ q.1.1 hlt.1
    let h2 := hΦ_inv_hole k₂ q.2.1 hlt.2
    let u₁ := Φ_inv k₁ q.1.1
    let u₂ := Φ_inv k₂ q.2.1
    ⟨(u₁, u₂), mem_closedBall_zero_iff.mpr h1.2.le, mem_closedBall_zero_iff.mpr h2.2.le,
      by
        intro huEq; change u₁ = u₂ at huEq
        have hkk : k₁ = k₂ := hhole_uniq k₁ k₂ u₁ h1.1 (by rw [huEq]; exact h2.1)
        subst k₂
        have hqEq : q.1.1 = q.2.1 := by
          rw [← hΦ_rightInv k₁ q.1.1 hlt.1, ← hΦ_rightInv k₁ q.2.1 hlt.2]; exact congrArg (Φ k₁) huEq
        rcases (e_blk k₁ k₁ p).2.1 with hne | hne
        · exact hne (Subtype.ext hqEq)
        · exact hne rfl,
      by
        have hg1 := (hD_core_germ k₁ u₁ h1.1 (by rw [hΦ_rightInv k₁ q.1.1 hlt.1]; exact hlt.1)).self_of_nhds
        have hg2 := (hD_core_germ k₂ u₂ h2.1 (by rw [hΦ_rightInv k₂ q.2.1 hlt.2]; exact hlt.2)).self_of_nhds
        rw [hg1, hg2]; dsimp only [Function.comp_apply]
        rw [hΦ_rightInv k₁ q.1.1 hlt.1, hΦ_rightInv k₂ q.2.1 hlt.2]
        exact (e_blk k₁ k₂ p).2.2⟩
  let T : Fin 2 → Fin 2 → Set (ClosedD2 × ClosedD2) := fun k₁ k₂ =>
    {q | (q.1 ≠ q.2 ∨ w_off k₁ ≠ w_off k₂) ∧
      discOffsetCore4D C₁.disc (w_off k₁) q.1.1 = discOffsetCore4D C₁.disc (w_off k₂) q.2.1}
  have htoBij : Function.Bijective toDP := by
    apply hyb_fourBlock_bijective T e_blk Φ Φ_inv (fun k u => ‖u - c k‖ < (1 / 2) * r k) toDP
    · intro k₁ k₂ p; rfl
    · intro k₁ k₂ p
      have hlt := hoff_lt_half k₁ k₂ (e_blk k₁ k₂ p).1.1 (e_blk k₁ k₂ p).1.2
        (e_blk k₁ k₂ p).2.1 (e_blk k₁ k₂ p).2.2
      exact ⟨(hΦ_inv_hole k₁ _ hlt.1).1, (hΦ_inv_hole k₂ _ hlt.2).1⟩
    · intro k₁ k₂ p
      have hlt := hoff_lt_half k₁ k₂ (e_blk k₁ k₂ p).1.1 (e_blk k₁ k₂ p).1.2
        (e_blk k₁ k₂ p).2.1 (e_blk k₁ k₂ p).2.2
      exact ⟨hΦ_rightInv k₁ _ hlt.1, hΦ_rightInv k₂ _ hlt.2⟩
    · exact hhole_uniq
    · intro z
      obtain ⟨k₁, k₂, hk1, hk2, hΦ1, hΦ2, hne, hoff⟩ :=
        hDP_classify z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let x : ClosedD2 := ⟨Φ k₁ z.1.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ1])⟩
      let y : ClosedD2 := ⟨Φ k₂ z.1.2, mem_closedBall_zero_iff.mpr (by linarith only [hΦ2])⟩
      refine ⟨k₁, k₂, ⟨(x, y), ⟨hne.imp (fun h h' => h (congrArg Subtype.val h')) id, hoff⟩⟩,
        Prod.ext (hΦ_leftInv k₁ z.1.1 (by linarith only [hk1, hcr_pos k₁])).symm
          (hΦ_leftInv k₂ z.1.2 (by linarith only [hk2, hcr_pos k₂])).symm⟩
  let e_all : (Fin 2 × Fin 2) × S₁ ≃ orderedDPSet4D (discCoreMap4D D.disc) :=
    Equiv.ofBijective toDP htoBij
  have hsign_blk : ∀ (k₁ k₂ : Fin 2) (p : S₁),
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc)
          (e_all ((k₁, k₂), p)).1.1 (e_all ((k₁, k₂), p)).1.2 =
        (if k₁ = k₂ then (1 : ℤ) else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1 := by
    intro k₁ k₂ p
    set q := (e_blk k₁ k₂ p).1
    have hlt := hoff_lt_half k₁ k₂ q.1 q.2 (e_blk k₁ k₂ p).2.1 (e_blk k₁ k₂ p).2.2
    have h1 := hΦ_inv_hole k₁ q.1.1 hlt.1
    have h2 := hΦ_inv_hole k₂ q.2.1 hlt.2
    set u₁ := Φ_inv k₁ q.1.1; set u₂ := Φ_inv k₂ q.2.1
    have hΦ1_eq : Φ k₁ u₁ = q.1.1 := hΦ_rightInv k₁ q.1.1 hlt.1
    have hΦ2_eq : Φ k₂ u₂ = q.2.1 := hΦ_rightInv k₂ q.2.1 hlt.2
    have hg1 := hD_core_germ k₁ u₁ h1.1 (hΦ1_eq.symm ▸ hlt.1)
    have hg2 := hD_core_germ k₂ u₂ h2.1 (hΦ2_eq.symm ▸ hlt.2)
    change manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) u₁ u₂ = _
    rw [manifoldTransverseSign4D_congr_nhds orient hg1 hg2]
    have hd1 := hyb_det_fderiv_phiHole hε k₁ (c k₁) (hcr_pos k₁) (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₁), inv_mul_le_iff₀ (hcr_pos k₁), mul_one]
      linarith only [h1.1, hcr_pos k₁])
    have hd2 := hyb_det_fderiv_phiHole hε k₂ (c k₂) (hcr_pos k₂) (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₂), inv_mul_le_iff₀ (hcr_pos k₂), mul_one]
      linarith only [h2.1, hcr_pos k₂])
    have hEq_off : discOffsetCore4D C₁.disc (w_off k₁) (Φ k₁ u₁) = discOffsetCore4D C₁.disc (w_off k₂) (Φ k₂ u₂) := by
      rw [hΦ1_eq, hΦ2_eq]; exact (e_blk k₁ k₂ p).2.2
    rw [manifoldTransverseSign4D_comp_diffeo_left orient
      (hoff_diff _ (w_off k₁) (Φ k₁ u₁) (mem_chart_source Euc4 _)) hd1.1 hd1.2.1]
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (hoff_diff _ (w_off k₂) (Φ k₂ u₂) (hEq_off ▸ mem_chart_source Euc4 _)) hd2.1 hd2.2.1]
    rw [hd1.2.2, hd2.2.2, hΦ1_eq, hΦ2_eq, he_blk_sgn k₁ k₂ p]
    rcases hyb_fin2_cases k₁ with rfl | rfl <;> rcases hyb_fin2_cases k₂ with rfl | rfl <;>
      by_cases hεpos : 0 < ε <;> simp only [hεpos, ↓reduceIte, Fin.reduceEq,
        one_mul, neg_mul, mul_one, mul_neg, neg_neg]
  have hfin_ord : (orderedDPSet4D (discCoreMap4D D.disc)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e_all)
  have hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite := by
    refine (hfin_ord.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
      (fun a _ b _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    exact ⟨x.2, y.2, fun h => hxy (Subtype.ext h), by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq⟩
  have hD_transv : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    have hmem : (x.1, y.1) ∈ orderedDPSet4D (discCoreMap4D D.disc) :=
      ⟨x.2, y.2, fun h => hxy (Subtype.ext h), by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq⟩
    obtain ⟨⟨⟨k₁, k₂⟩, p⟩, hpEq⟩ := e_all.surjective ⟨(x.1, y.1), hmem⟩
    have hx : (e_all ((k₁, k₂), p)).1.1 = x.1 := congrArg (fun z => z.1.1) hpEq
    have hy : (e_all ((k₁, k₂), p)).1.2 = y.1 := congrArg (fun z => z.1.2) hpEq
    rw [← hx, ← hy, hsign_blk k₁ k₂ p]
    exact mul_ne_zero (by split_ifs <;> norm_num) (hC1_transv p.1.1 p.1.2 p.2.1 p.2.2)
  have hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z := by
    intro x y z hxy hxz hyz hEq12 hEq13
    have h12_c : discCoreMap4D D.disc x.1 = discCoreMap4D D.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq12
    have h13_c : discCoreMap4D D.disc x.1 = discCoreMap4D D.disc z.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq13
    obtain ⟨k₁, k₂, hk1, hk2, hΦ1, hΦ2, h12_ne, h12_off⟩ :=
      hDP_classify x.1 y.1 x.2 y.2 (fun h => hxy (Subtype.ext h)) h12_c
    obtain ⟨k₁', k₃, hk1', hk3, _, hΦ3, h13_ne, h13_off⟩ :=
      hDP_classify x.1 z.1 x.2 z.2 (fun h => hxz (Subtype.ext h)) h13_c
    have hk1_eq : k₁' = k₁ := hhole_uniq k₁' k₁ x.1 hk1' hk1
    subst k₁'
    let u₁ : ClosedD2 := ⟨Φ k₁ x.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ1])⟩
    let u₂ : ClosedD2 := ⟨Φ k₂ y.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ2])⟩
    let u₃ : ClosedD2 := ⟨Φ k₃ z.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ3])⟩
    have h23_ne : u₂ ≠ u₃ ∨ w_off k₂ ≠ w_off k₃ := by
      by_cases hkk : k₂ = k₃
      · left; subst k₃; intro hu23
        have h1 := congrArg (fun q : ClosedD2 => Φ_inv k₂ q.1) hu23
        dsimp only [u₂, u₃] at h1
        rw [hΦ_leftInv k₂ y.1 (by linarith only [hk2, hcr_pos k₂]), hΦ_leftInv k₂ z.1 (by linarith only [hk3, hcr_pos k₂])] at h1
        exact hyz (Subtype.ext h1)
      · right; exact hw_off_inj k₂ k₃ hkk
    exact hpar_nt u₁ u₂ u₃ (w_off k₁) (w_off k₂) (w_off k₃)
      (hw_off_lt_off k₁) (hw_off_lt_off k₂) (hw_off_lt_off k₃)
      (h12_ne.imp (fun h h' => h (congrArg Subtype.val h')) id)
      (h13_ne.imp (fun h h' => h (congrArg Subtype.val h')) id) h23_ne h12_off h13_off
  have hsum_zero : ∑ q ∈ hfin_ord.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) q.1 q.2 = 0 :=
    orderedDP_sum_zero_of_four_blocks orient hfin_ord e_all
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1)
      hsign_blk
  -- Step 8: Unified `Avoid`-classification (covering BOTH `D_self` cross-DPs AND the parallel-sheet box `K_box`!)
  have hAvoid_classify : ∀ (u : ClosedD2), D.disc.core u ∈ Avoid →
      ∃ k : Fin 2, ‖u.1 - c k‖ < (1 / 2) * r k ∧ ‖Φ k u.1‖ < 1 / 2 ∧
        D.disc.core u = discOffsetCore4D C₁.disc (w_off k) (Φ k u.1) := by
    intro u hInAv
    have hk_ex : ∃ k : Fin 2, ‖u.1 - c k‖ < (1 / 2) * r k := by
      by_contra hno; push Not at hno
      by_cases hfar : ∀ k : Fin 2, (1 + ε_col) * r k ≤ ‖u.1 - c k‖
      · let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEq_FM : D.disc.core u = F_M (handleToEuc4 p_u) := by
          have := hD_far p_u hfar; exact this
        have hp_P : p_u ∈ {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
            (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖} := by
          have h0 := hfar 0; have h1 := hfar 1
          change (1 + ε_col) * (1 / 6 : ℝ) ≤ ‖u.1 - pantsHoleNeg‖ at h0
          change (1 + ε_col) * (3 / 10 : ℝ) ≤ ‖u.1 - pantsHolePos32‖ at h1
          exact ⟨by nlinarith only [h0, hε_col_pos], by nlinarith only [h1, hε_col_pos]⟩
        rcases hFbase_img (handleToEuc4 p_u) ⟨p_u, hp_P, rfl⟩ with hT | hVp
        · exact Set.disjoint_left.mp hAvoid_disj_tor (by change F_M (handleToEuc4 p_u) ∈ Avoid; rwa [← hEq_FM]) hT
        · exact hVp.1.2 (by change F_M (handleToEuc4 p_u) ∈ Avoid; rwa [← hEq_FM])
      · let p_u : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hmem_rng : D.disc.core u ∈ range D.disc.framing := ⟨p_u, rfl⟩
        rcases hD_rng hmem_rng with (hB | hDk) | hV
        · rw [hPeq] at hB; rcases hB with ⟨z, hzP, hzu⟩
          rcases hFbase_img z hzP with hT | hVp
          · exact Set.disjoint_left.mp hAvoid_disj_tor (by change F_M z ∈ Avoid; rwa [hzu]) hT
          · exact hVp.1.2 (by change F_M z ∈ Avoid; rwa [hzu])
        · rcases mem_iUnion.mp hDk with ⟨k, ⟨q, hqu⟩⟩
          by_cases hq_ge : 1 / 2 ≤ ‖(q.1 : Euc2)‖
          · have hgt := hψ_collar_gt k q.1.1 hq_ge (mem_closedBall_zero_iff.mp q.1.2)
            rcases hyb_fin2_cases k with rfl | rfl
            · change D0.disc.framing q = D.disc.core u at hqu
              rw [hD0_framing q] at hqu
              exact Set.disjoint_left.mp hDn_col_disj_self ⟨mkRawH 0 q, hgt.le, hqu⟩ hInAv
            · change D1.disc.framing q = D.disc.core u at hqu
              rw [hD1_framing q] at hqu
              exact Set.disjoint_left.mp hDp_col_disj_self ⟨mkRawH 1 q, hgt.le, hqu⟩ hInAv
          · have hq_lt : ‖(q.1 : Euc2)‖ < 1 / 2 := not_le.mp hq_ge
            let z_q : Euc2 := c k + r k • q.1.1
            have hz_in : ‖z_q‖ < 1 := by
              calc ‖z_q‖ ≤ ‖c k‖ + ‖r k • q.1.1‖ := norm_add_le _ _
                _ = ‖c k‖ + r k * ‖q.1.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos k)]
                _ < ‖c k‖ + r k := by nlinarith only [hq_lt, hcr_pos k]
                _ < 1 := hcr_in k
            have hz_dist : ‖z_q - c k‖ < (1 / 2) * r k := by
              dsimp only [z_q]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos k)]
              nlinarith only [hq_lt, hcr_pos k]
            let p_q : StandardHandle := (⟨z_q, mem_closedBall_zero_iff.mpr hz_in.le⟩, q.2)
            have hD_pq : D.disc.framing p_q = (D_k k).disc.framing q := by
              have h4 := (hD_core_ev k (handleToEuc4 p_q)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hz_dist)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.2.2)).self_of_nhds
              dsimp only at h4
              rw [← D.disc.extMap_eq p_q, h4, ← (D_k k).disc.extMap_eq q]
              congr 1; unfold affDisc4DInv handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              congr 1; apply Prod.ext
              · dsimp only [p_q, z_q]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hcr_pos k).ne', one_smul]
              · rfl
            have hp_eq := hD_noncore_inj p_u p_q hno (hqu.symm.trans hD_pq.symm)
            have hu_eq : u.1 = z_q := congrArg (fun p : StandardHandle => (p.1 : Euc2)) hp_eq
            exact not_lt.mpr (hno k) (hu_eq ▸ hz_dist)
        · rcases mem_iUnion.mp hV with ⟨k, hk⟩
          exact Set.disjoint_left.mp hVint_disj_self hk.1.1 hInAv
    obtain ⟨k, hk⟩ := hk_ex
    have hu'_lt : ‖(r k)⁻¹ • (u.1 - c k)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k), inv_mul_lt_iff₀ (hcr_pos k)]; linarith only [hk]
    have hDk_eq : D.disc.core u = discCoreMap4D (D_k k).disc ((r k)⁻¹ • (u.1 - c k)) := by
      have h4 := (hD_core_ev k (euc2ProdToEuc4 (u.1, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
      rw [← discCoreMap4D_eq_core D.disc u]
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using h4
    have hψ_lt : ‖ψ k ((r k)⁻¹ • (u.1 - c k))‖ < 1 / 3 := by
      by_contra hge; push Not at hge
      let q_k : StandardHandle := (⟨(r k)⁻¹ • (u.1 - c k), mem_closedBall_zero_iff.mpr (by linarith only [hu'_lt])⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hq_eq : (D_k k).disc.framing q_k = D.disc.core u := by
        rw [← (D_k k).disc.extMap_eq q_k]; exact hDk_eq.symm
      rcases hyb_fin2_cases k with rfl | rfl
      · change D0.disc.framing q_k = D.disc.core u at hq_eq; rw [hD0_framing q_k] at hq_eq
        exact Set.disjoint_left.mp hDn_col_disj_self ⟨mkRawH 0 q_k, hge, hq_eq⟩ hInAv
      · change D1.disc.framing q_k = D.disc.core u at hq_eq; rw [hD1_framing q_k] at hq_eq
        exact Set.disjoint_left.mp hDp_col_disj_self ⟨mkRawH 1 q_k, hge, hq_eq⟩ hInAv
    have hΦ_lt : ‖Φ k u.1‖ < 1 / 2 := by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hψ_lt]
    have hval := (hD_core_germ k u.1 hk hΦ_lt).self_of_nhds
    rw [discCoreMap4D_eq_core D.disc u] at hval
    exact ⟨k, hk, hΦ_lt, hval⟩
  have hCross_classify : ∀ (x u : ClosedD2), D_self.disc.core x = D.disc.core u →
      ∃ k : Fin 2, ‖u.1 - c k‖ < (1 / 2) * r k ∧ ‖Φ k u.1‖ < 1 / 2 ∧
        D_self.disc.core x = discOffsetCore4D C₁.disc (w_off k) (Φ k u.1) := fun x u hEq => by
    obtain ⟨k, hk, hΦ, hv⟩ := hAvoid_classify u (Or.inl ⟨x, hEq⟩)
    exact ⟨k, hk, hΦ, hEq.trans hv⟩
  -- Build the exact 2-block cross bijection `e_cr_all : Fin 2 × Q₁ ≃ Q_D`!
  let Q₁ : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = C₁.disc.core p.2}
  let _ : Fintype Q₁ := hC1_cross_fin.fintype
  let Q_D : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = D.disc.core p.2}
  choose e_cr he_cr_sgn using fun k : Fin 2 => hcr_eqv (w_off k) (hw_off_lt_cr k)
  have hcr_y_lt_half : ∀ (k : Fin 2) (x y : ClosedD2),
      D_self.disc.core x = discOffsetCore4D C₁.disc (w_off k) y.1 → ‖(y : Euc2)‖ < 1 / 2 := by
    intro k x y hEq
    by_contra hge
    let p_y : StandardHandle := (y, ⟨w_off k, mem_closedBall_zero_iff.mpr (hw_off_le1 k)⟩)
    have hfp : C₁.disc.framing p_y = D_self.disc.core x := by rw [← C₁.disc.extMap_eq p_y]; exact hEq.symm
    exact Set.disjoint_left.mp hC1_col_disj_self ⟨p_y, not_lt.mp hge, hfp⟩ ⟨x, rfl⟩
  let toCross : Fin 2 × Q₁ → Q_D := fun ⟨k, p⟩ =>
    let q := (e_cr k p).1
    let hlt := hcr_y_lt_half k q.1 q.2 (e_cr k p).2
    let hinv := hΦ_inv_hole k q.2.1 hlt
    let u : ClosedD2 := ⟨Φ_inv k q.2.1, mem_closedBall_zero_iff.mpr hinv.2.le⟩
    ⟨(q.1, u), by
      have hg := (hD_core_germ k u.1 hinv.1 (by rw [hΦ_rightInv k q.2.1 hlt]; exact hlt)).self_of_nhds
      rw [discCoreMap4D_eq_core D.disc u] at hg
      change D_self.disc.core q.1 = D.disc.core u
      rw [hg]; dsimp only [Function.comp_apply, u]; rw [hΦ_rightInv k q.2.1 hlt]
      exact (e_cr k p).2⟩
  let T_cr : Fin 2 → Set (ClosedD2 × ClosedD2) := fun k =>
    {q | D_self.disc.core q.1 = discOffsetCore4D C₁.disc (w_off k) q.2.1}
  have htoCross_bij : Function.Bijective toCross := by
    apply hyb_twoBlock_bijective T_cr e_cr Φ Φ_inv (fun k u => ‖u - c k‖ < (1 / 2) * r k) toCross
    · intro k p; rfl
    · intro k p
      exact (hΦ_inv_hole k (e_cr k p).1.2.1 (hcr_y_lt_half k _ _ (e_cr k p).2)).1
    · intro k p
      exact hΦ_rightInv k (e_cr k p).1.2.1 (hcr_y_lt_half k _ _ (e_cr k p).2)
    · exact hhole_uniq
    · intro z
      obtain ⟨k, hk, hΦ, hEq⟩ := hCross_classify z.1.1 z.1.2 z.2
      let y : ClosedD2 := ⟨Φ k z.1.2.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ])⟩
      exact ⟨k, ⟨(z.1.1, y), hEq⟩, Prod.ext rfl (hΦ_leftInv k z.1.2.1 (by linarith only [hk, hcr_pos k])).symm⟩
  let e_cr_all : Fin 2 × Q₁ ≃ Q_D := Equiv.ofBijective toCross htoCross_bij
  have hcr_sign_blk : ∀ (k : Fin 2) (p : Q₁),
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc)
          (e_cr_all (k, p)).1.1.1 (e_cr_all (k, p)).1.2.1 =
        (if k = 0 then (1 : ℤ) else -1) * (if 0 < ε then (1 : ℤ) else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1 := by
    intro k p
    set q := (e_cr k p).1
    have hlt := hcr_y_lt_half k q.1 q.2 (e_cr k p).2
    have hinv := hΦ_inv_hole k q.2.1 hlt
    set u := Φ_inv k q.2.1
    have hΦ_eq : Φ k u = q.2.1 := hΦ_rightInv k q.2.1 hlt
    have hg := hD_core_germ k u hinv.1 (hΦ_eq.symm ▸ hlt)
    change manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) q.1.1 u = _
    rw [manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl hg]
    have hd := hyb_det_fderiv_phiHole hε k (c k) (hcr_pos k) (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k), inv_mul_le_iff₀ (hcr_pos k), mul_one]
      linarith only [hinv.1, hcr_pos k])
    have hEq_off : discOffsetCore4D C₁.disc (w_off k) (Φ k u) = discCoreMap4D D_self.disc q.1.1 := by
      rw [hΦ_eq, discCoreMap4D_eq_core D_self.disc q.1]; exact (e_cr k p).2.symm
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (hoff_diff _ (w_off k) (Φ k u) (hEq_off.symm ▸ mem_chart_source Euc4 _)) hd.1 hd.2.1]
    rw [hd.2.2, hΦ_eq, he_cr_sgn k p]
  have hQ_D_fin : Q_D.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ e_cr_all)
  have hCr_tr : ∀ x u : ClosedD2, D_self.disc.core x = D.disc.core u →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) x.1 u.1 ≠ 0 := by
    intro x u hEq
    obtain ⟨⟨k, p⟩, hpEq⟩ := e_cr_all.surjective ⟨(x, u), hEq⟩
    have hx : (e_cr_all (k, p)).1.1.1 = x.1 := congrArg (fun z => z.1.1.1) hpEq
    have hu : (e_cr_all (k, p)).1.2.1 = u.1 := congrArg (fun z => z.1.2.1) hpEq
    rw [← hx, ← hu, hcr_sign_blk k p]
    refine mul_ne_zero (mul_ne_zero (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (hC1_cross_tr p.1.1 p.1.2 p.2)
  have hCr_nt_self : ∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ D.disc.core u := by
    intro x₁ x₂ u hne hEq1 hEq2
    obtain ⟨k, _, hΦ, hOff⟩ := hCross_classify x₁ u hEq2
    exact hcr_nt_self x₁ x₂ ⟨Φ k u.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ])⟩ (w_off k)
      (hw_off_lt_cr k) hne hEq1 hOff
  have hCr_nt_D : ∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D.disc.core u₁ = D.disc.core u₂ →
      D.disc.core u₁ ≠ D_self.disc.core x := by
    intro x u₁ u₂ hne hEq12 hEq1x
    obtain ⟨k₁, hk1, hΦ1, hOff1⟩ := hCross_classify x u₁ hEq1x.symm
    obtain ⟨k₂, hk2, hΦ2, hOff2⟩ := hCross_classify x u₂ (hEq1x.symm.trans hEq12)
    let y₁ : ClosedD2 := ⟨Φ k₁ u₁.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ1])⟩
    let y₂ : ClosedD2 := ⟨Φ k₂ u₂.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ2])⟩
    have hyne : y₁ ≠ y₂ ∨ w_off k₁ ≠ w_off k₂ := by
      by_cases hkk : k₁ = k₂
      · left; subst hkk; intro hyEq
        have h1 := congrArg (fun q : ClosedD2 => Φ_inv k₁ q.1) hyEq
        dsimp only [y₁, y₂] at h1
        rw [hΦ_leftInv k₁ u₁.1 (by linarith only [hk1, hcr_pos k₁]), hΦ_leftInv k₁ u₂.1 (by linarith only [hk2, hcr_pos k₁])] at h1
        exact hne (Subtype.ext h1)
      · right; exact hw_off_inj k₁ k₂ hkk
    exact hcr_nt_C1 x y₁ y₂ (w_off k₁) (w_off k₂) (hw_off_lt_cr k₁) (hw_off_lt_cr k₂) hyne hOff1 hOff2
  have hCr_sum_zero : ∑ q ∈ hQ_D_fin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) q.1.1 q.2.1 = 0 := by
    let _ : Fintype Q_D := hQ_D_fin.fintype
    have hsum_eq : (∑ q ∈ hQ_D_fin.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) q.1.1 q.2.1) =
        ∑ z : Q_D, manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) z.1.1.1 z.1.2.1 := by
      rw [← Finset.sum_coe_sort hQ_D_fin.toFinset]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hQ_D_fin) _ _ (fun _ => rfl)
    rw [hsum_eq]
    exact hyb_twoBlock_sum_zero e_cr_all
      (fun z : Q_D => manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D.disc) z.1.1.1 z.1.2.1)
      (fun p : Q₁ => manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1)
      (if 0 < ε then (1 : ℤ) else -1) hcr_sign_blk
  -- Step 9: Package the parallel-sheet chart witness `ParallelSheetBox4D`!
  let c_par : ℝ := ρ / 2
  have hcpar_pos : 0 < c_par := by dsimp only [c_par]; linarith only [hρ0]
  have h3cpar_lt_rb : 3 * c_par < r_box := by dsimp only [c_par]; linarith only [hρ_rb, hrb_pos]
  let r_u : ℝ := min (r_box / 2) (c_par / 3)
  have hru_pos : 0 < r_u := lt_min (by linarith only [hrb_pos]) (by linarith only [hcpar_pos])
  have hru_lt_cpar : r_u < c_par / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hcpar_pos])
  have hru_lt_rb : r_u < r_box := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hrb_pos])
  have hball_half : ∀ w ∈ Metric.ball u₀ r_u, ‖w‖ < 1 / 2 := fun w hw => by
    have h1 : ‖w - u₀‖ < r_u := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have htri := norm_add_le (w - u₀) u₀; rw [sub_add_cancel] at htri
    linarith only [htri, h1, hru_lt_rb, hrb_8, hu₀_norm]
  have hBox_sub_Kbox : e_loc.symm '' (euc2ProdToEuc4 '' (Metric.ball u₀ r_u ×ˢ Metric.ball (0 : Euc2) (3 * c_par))) ⊆ K_box := by
    rintro _ ⟨_, ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩, rfl⟩
    have hw_rb : ‖w - u₀‖ < r_box := lt_trans (by rwa [Metric.mem_ball, dist_eq_norm] at hw) hru_lt_rb
    have hv_rb : ‖v‖ < r_box := lt_trans (mem_ball_zero_iff.mp hv) h3cpar_lt_rb
    rw [(hel_inv w v (by linarith only [hw_rb, hrb_rl, hrl_pos]) (by linarith only [hv_rb, hrb_rl, hrl_pos])).1]
    exact ⟨_, ⟨(w, v), ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw_rb.le),
      mem_closedBall_zero_iff.mpr hv_rb.le⟩, rfl⟩, rfl⟩
  have hΦ0_img_eq : Φ_inv 0 '' Metric.ball u₀ r_u =
      {x : Euc2 | ‖x - c 0‖ < (1 / 2) * r 0} ∩ (Φ 0) ⁻¹' Metric.ball u₀ r_u := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      have hwh := hball_half w hw
      exact ⟨(hΦ_inv_hole 0 w hwh).1, by change Φ 0 (Φ_inv 0 w) ∈ Metric.ball u₀ r_u; rw [hΦ_rightInv 0 w hwh]; exact hw⟩
    · rintro ⟨hx, hΦx⟩
      have hx' : ‖x - c 0‖ < (1 / 2) * r 0 := hx
      exact ⟨Φ 0 x, hΦx, hΦ_leftInv 0 x (by linarith only [hx', hcr_pos 0])⟩
  have hΦ0_cont_hole : ContinuousOn (Φ 0) {x : Euc2 | ‖x - c 0‖ < (1 / 2) * r 0} := fun x hx =>
    (hyb_det_fderiv_phiHole hε 0 (c 0) (hcr_pos 0) (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos 0), inv_mul_le_iff₀ (hcr_pos 0), mul_one]
      have : ‖x - c 0‖ < (1 / 2) * r 0 := hx; linarith only [this, hcr_pos 0])).1.continuousAt.continuousWithinAt
  have hΦ0_open_img : IsOpen (Φ_inv 0 '' Metric.ball u₀ r_u) := by
    rw [hΦ0_img_eq]
    exact hΦ0_cont_hole.isOpen_inter_preimage
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const) Metric.isOpen_ball
  have hΦ0_inv_contOn : ContinuousOn (Φ_inv 0) (Metric.ball u₀ r_u) := by
    intro w hw
    have hwh := hball_half w hw
    have h23 : ‖-((2 / 3 : ℝ) • w)‖ < 1 / 3 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith only [hwh]
    have hc1 : ContinuousAt (fun x : Euc2 => -((2 / 3 : ℝ) • x)) w :=
      ((continuous_id.const_smul (2 / 3 : ℝ)).neg).continuousAt
    have hmob : ContinuousAt mobiusNeg2D (-((2 / 3 : ℝ) • w)) :=
      DiscAuto2D.mobiusNeg.contDiffOn_toFun.continuousOn.continuousAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith only [h23] : ‖-((2 / 3 : ℝ) • w)‖ < 5 / 4))
    have hc2 : ContinuousAt (fun x : Euc2 => conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • x)))) w :=
      (hyb_contDiff_conjEps2D ε).continuous.continuousAt.comp
        (f := fun x : Euc2 => mobiusNeg2D (-((2 / 3 : ℝ) • x)))
        (hmob.comp (f := fun x : Euc2 => -((2 / 3 : ℝ) • x)) hc1)
    have hcm1 : ‖conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • w)))‖ ≤ 1 := by
      rw [hyb_conjEps2D_norm hε]
      exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by linarith only [h23])).mpr (by linarith only [h23])
    have hdom : (42 - 1 : ℝ) * ‖conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • w)))‖ ^ 2 < 42 := by
      have hsq : ‖conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • w)))‖ ^ 2 ≤ 1 := by
        nlinarith only [hcm1, norm_nonneg (conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • w))))]
      linarith only [hsq]
    have hrz : ContinuousAt (radZoomInv2D 42) (conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • w)))) :=
      (contDiffOn_radZoomInv2D ha42).continuousOn.continuousAt
        ((isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const).mem_nhds hdom)
    have hca : ContinuousAt (Φ_inv 0) w := by
      have hEq : Φ_inv 0 = fun x : Euc2 => c 0 + r 0 • radZoomInv2D 42 (conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • x)))) := by
        funext x; simp [Φ_inv, ψ_inv]
      rw [hEq]
      exact continuousAt_const.add
        ((hrz.comp (f := fun x : Euc2 => conjEps2D ε (mobiusNeg2D (-((2 / 3 : ℝ) • x)))) hc2).const_smul (r 0))
    exact hca.continuousWithinAt
  have hParBox : ParallelSheetBox4D D D_self (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := {
    e_par := e_loc
    u₀ := u₀
    r_u := r_u
    c_par := c_par
    Φ₀ := Φ 0
    Φ₁ := Φ 1
    Φ₀_inv := Φ_inv 0
    Φ₁_inv := Φ_inv 1
    s₀ := (1 : ℤ) * (if 0 < ε then (1 : ℤ) else -1)
    s₁ := (-1 : ℤ) * (if 0 < ε then (1 : ℤ) else -1)
    hr_u := hru_pos
    hc_par := hcpar_pos
    hru_lt := hru_lt_cpar
    he_max := hel_max
    htgt := by
      rw [hel_tgt]; rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
      exact ⟨(w, v), ⟨Metric.ball_subset_ball (by linarith only [hru_lt_rb, hrb_rl, hrl_pos]) hw,
        Metric.ball_subset_ball (by linarith only [h3cpar_lt_rb, hrb_rl, hrl_pos]) hv⟩, rfl⟩
    hsub_room := hBox_sub_Kbox.trans (hKbox_half.trans (hC1_open ▸ image_mono fun p hp =>
      mem_ball_zero_iff.mpr (lt_trans hp (by norm_num))))
    hdisj_self := hKbox_disj_self.mono_left hBox_sub_Kbox
    hs₀ := by by_cases h : 0 < ε <;> simp [h]
    hs₁ := by by_cases h : 0 < ε <;> simp [h]
    hΦ_open := fun w hw => ⟨(hΦ_inv_hole 0 w (hball_half w hw)).2, (hΦ_inv_hole 1 w (hball_half w hw)).2⟩
    hΦ_rinv := fun w hw => ⟨hΦ_rightInv 0 w (hball_half w hw), hΦ_rightInv 1 w (hball_half w hw)⟩
    hΦ_linv0 := by rintro _ ⟨w, hw, rfl⟩; rw [hΦ_rightInv 0 w (hball_half w hw)]
    hΦ_linv1 := by rintro _ ⟨w, hw, rfl⟩; rw [hΦ_rightInv 1 w (hball_half w hw)]
    hΦ_disj := by
      rw [Set.disjoint_left]; rintro _ ⟨w0, hw0, rfl⟩ ⟨w1, hw1, hEq⟩
      have h01 := hhole_uniq 0 1 (Φ_inv 0 w0) (hΦ_inv_hole 0 w0 (hball_half w0 hw0)).1
        (hEq ▸ (hΦ_inv_hole 1 w1 (hball_half w1 hw1)).1)
      exact Fin.zero_ne_one h01
    hΦ0_open_img := hΦ0_open_img
    hΦ0_contOn := hΦ0_cont_hole.mono (by rw [hΦ0_img_eq]; exact fun _ hx => hx.1)
    hΦ0_inv_contOn := hΦ0_inv_contOn
    hΦ0_det := fun w hw => by
      have hd := hyb_det_fderiv_phiHole hε 0 (c 0) (hcr_pos 0) (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos 0), inv_mul_le_iff₀ (hcr_pos 0), mul_one]
        linarith only [(hΦ_inv_hole 0 w (hball_half w hw)).1, hcr_pos 0])
      refine ⟨hd.1, hd.2.1, ?_⟩
      exact hd.2.2.trans (by rw [ite_eq_left rfl])
    hΦ1_det := fun w hw => by
      have hd := hyb_det_fderiv_phiHole hε 1 (c 1) (hcr_pos 1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos 1), inv_mul_le_iff₀ (hcr_pos 1), mul_one]
        linarith only [(hΦ_inv_hole 1 w (hball_half w hw)).1, hcr_pos 1])
      refine ⟨hd.1, hd.2.1, ?_⟩
      exact hd.2.2.trans (by rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)])
    hgerm0 := fun w hw => by
      have hwh := hball_half w hw
      have hinv := hΦ_inv_hole 0 w hwh
      have hg := hD_core_germ 0 (Φ_inv 0 w) hinv.1 (by rw [hΦ_rightInv 0 w hwh]; exact hwh)
      have hcont : ContinuousAt (Φ 0) (Φ_inv 0 w) :=
        (hyb_det_fderiv_phiHole hε 0 (c 0) (hcr_pos 0) (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos 0), inv_mul_le_iff₀ (hcr_pos 0), mul_one]
          linarith only [hinv.1, hcr_pos 0])).1.continuousAt
      have hw_dist : ‖w - u₀‖ < r_u := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      have hball_nhds : {x : Euc2 | ‖Φ 0 x - u₀‖ < r_loc} ∈ 𝓝 (Φ_inv 0 w) :=
        hcont.preimage_mem_nhds ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
          (by change ‖Φ 0 (Φ_inv 0 w) - u₀‖ < r_loc; rw [hΦ_rightInv 0 w hwh]; linarith only [hw_dist, hru_lt_rb, hrb_rl, hrl_pos]))
      have hwn : ‖w_off 0‖ < r_loc := by
        have hsq : ‖w_off 0‖ ^ 2 = c_par ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off, c_par]
        have hn : ‖w_off 0‖ = c_par := by nlinarith only [hsq, norm_nonneg (w_off 0), hcpar_pos]
        rw [hn]; linarith only [h3cpar_lt_rb, hcpar_pos, hrb_rl, hrl_pos]
      filter_upwards [hg, hball_nhds] with x hx1 hx2
      rw [hx1]; dsimp only [Function.comp_apply, discOffsetCore4D]
      exact ((hel_inv (Φ 0 x) (w_off 0) hx2 hwn).1).symm
    hgerm1 := fun w hw => by
      have hwh := hball_half w hw
      have hinv := hΦ_inv_hole 1 w hwh
      have hg := hD_core_germ 1 (Φ_inv 1 w) hinv.1 (by rw [hΦ_rightInv 1 w hwh]; exact hwh)
      have hcont : ContinuousAt (Φ 1) (Φ_inv 1 w) :=
        (hyb_det_fderiv_phiHole hε 1 (c 1) (hcr_pos 1) (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos 1), inv_mul_le_iff₀ (hcr_pos 1), mul_one]
          linarith only [hinv.1, hcr_pos 1])).1.continuousAt
      have hw_dist : ‖w - u₀‖ < r_u := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      have hball_nhds : {x : Euc2 | ‖Φ 1 x - u₀‖ < r_loc} ∈ 𝓝 (Φ_inv 1 w) :=
        hcont.preimage_mem_nhds ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
          (by change ‖Φ 1 (Φ_inv 1 w) - u₀‖ < r_loc; rw [hΦ_rightInv 1 w hwh]; linarith only [hw_dist, hru_lt_rb, hrb_rl, hrl_pos]))
      have hwn : ‖w_off 1‖ < r_loc := by
        have hsq : ‖w_off 1‖ ^ 2 = c_par ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off, c_par]
        have hn : ‖w_off 1‖ = c_par := by nlinarith only [hsq, norm_nonneg (w_off 1), hcpar_pos]
        rw [hn]; linarith only [h3cpar_lt_rb, hcpar_pos, hrb_rl, hrl_pos]
      filter_upwards [hg, hball_nhds] with x hx1 hx2
      rw [hx1]; dsimp only [Function.comp_apply, discOffsetCore4D]
      exact ((hel_inv (Φ 1 x) (w_off 1) hx2 hwn).1).symm
    hclassify := fun x hxBox => by
      obtain ⟨k, hk, hΦ, hv⟩ := hAvoid_classify x (Or.inr (hBox_sub_Kbox hxBox))
      rcases hxBox with ⟨_, ⟨⟨w, v⟩, ⟨hw, hv_b⟩, rfl⟩, hxEq⟩
      have hw_rl : ‖w - u₀‖ < r_loc := lt_trans (by rwa [Metric.mem_ball, dist_eq_norm] at hw)
        (by linarith only [hru_lt_rb, hrb_rl, hrl_pos])
      have hv_rl : ‖v‖ < r_loc := lt_trans (mem_ball_zero_iff.mp hv_b)
        (by linarith only [h3cpar_lt_rb, hrb_rl, hrl_pos])
      have hwk_rb : ‖w_off k‖ ≤ r_box := by
        rcases hyb_fin2_cases k with rfl | rfl
        · have hsq : ‖w_off 0‖ ^ 2 = c_par ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off, c_par]
          have hn : ‖w_off 0‖ = c_par := by nlinarith only [hsq, norm_nonneg (w_off 0), hcpar_pos]
          rw [hn]; linarith only [h3cpar_lt_rb, hcpar_pos]
        · have hsq : ‖w_off 1‖ ^ 2 = c_par ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off, c_par]
          have hn : ‖w_off 1‖ = c_par := by nlinarith only [hsq, norm_nonneg (w_off 1), hcpar_pos]
          rw [hn]; linarith only [h3cpar_lt_rb, hcpar_pos]
      let p_k : StandardHandle := (⟨Φ k x.1, mem_closedBall_zero_iff.mpr (by linarith only [hΦ])⟩,
        ⟨w_off k, mem_closedBall_zero_iff.mpr (hw_off_le1 k)⟩)
      have hpK : C₁.disc.framing p_k ∈ K_box := by
        rw [← C₁.disc.extMap_eq p_k]; change discOffsetCore4D C₁.disc (w_off k) (Φ k x.1) ∈ K_box
        rw [← hv]; exact hBox_sub_Kbox ⟨_, ⟨(w, v), ⟨hw, hv_b⟩, rfl⟩, hxEq⟩
      have hΦ_rl : ‖Φ k x.1 - u₀‖ < r_loc := hKbox_iso p_k hwk_rb hpK
      have hwk_rl : ‖w_off k‖ < r_loc := by linarith only [hwk_rb, hrb_rl, hrl_pos]
      have hC_eq : C₁.disc.extMap (euc2ProdToEuc4 (Φ k x.1, w_off k)) = C₁.disc.extMap (euc2ProdToEuc4 (w, v)) := by
        rw [← (hel_inv w v hw_rl hv_rl).1, hxEq]; exact hv.symm
      have he_eq := congrArg e_loc hC_eq
      rw [(hel_inv (Φ k x.1) (w_off k) hΦ_rl hwk_rl).2, (hel_inv w v hw_rl hv_rl).2] at he_eq
      have hΦw : Φ k x.1 = w := (Prod.mk.inj (euc4ProdCLE.symm.injective he_eq)).1
      have hxl : Φ_inv k w = x.1 := by rw [← hΦw]; exact hΦ_leftInv k x.1 (by linarith only [hk, hcr_pos k])
      rcases hyb_fin2_cases k with rfl | rfl
      · exact Or.inl ⟨w, hw, hxl⟩
      · exact Or.inr ⟨w, hw, hxl⟩
  }
  exact ⟨D, hD_rng_final, hD_disj_base, hD_transv, hD_fin, hD_nt, ⟨hfin_ord, hsum_zero⟩,
    hCr_tr, hQ_D_fin, hCr_nt_self, hCr_nt_D, ⟨hQ_D_fin, hCr_sum_zero⟩, ⟨hParBox⟩⟩

end HybridHandleCross

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hybrid_contractHandle_crossBalanced
