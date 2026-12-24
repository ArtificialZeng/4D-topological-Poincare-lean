import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_BendBalance4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators


/-! ## Section 3 — Balanced Single-Handle Contraction (`contractPuncturedTorusA_balanced`) -/

section ContractPuncturedTorusBalanced

/-- Helper: `conjEps2D ε` preserves norm (`ε ∈ {1, -1}`). -/
private lemma asym_conjEps2D_norm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖conjEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖conjEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp only [conjEps2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hε with rfl | rfl <;> ring
  nlinarith [norm_nonneg (conjEps2D ε u), norm_nonneg u]

/-- Helper: `conjEps2D ε` is an involution (`ε ∈ {1, -1}`). -/
private lemma asym_conjEps2D_invol {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    conjEps2D ε (conjEps2D ε u) = u := by
  ext i; fin_cases i
  · simp [conjEps2D]
  · rcases hε with rfl | rfl <;> simp [conjEps2D]

/-- Helper: `conjEps2D ε` is `C^∞`. -/
private lemma asym_contDiff_conjEps2D (ε : ℝ) : ContDiff ℝ ∞ (conjEps2D ε) := by
  unfold conjEps2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Jacobian determinant sign of the composite hole chart
`u ↦ (3/2) • (-(mobius_k (conjEps2D ε (radZoom2D 42 (r⁻¹ • (u - c))))))`:
positive (`* ε`) for `k = 0` (`mobiusNeg2D`), negative (`* ε`) for `k = 1` (`mobiusPos2D`)! -/
private lemma det_fderiv_phiHole {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : Fin 2)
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
  have hd3 : DifferentiableAt ℝ f3 (f2 (f1 u)) := (asym_contDiff_conjEps2D ε).differentiable (by simp) _
  have hnorm_f3 : ‖f3 (f2 (f1 u))‖ ≤ 1 := by
    dsimp only [f3, f2, f1]
    rw [asym_conjEps2D_norm hε]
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

/-- Construct the four-block equivalence by abstracting the proof-bearing
maps before checking bijectivity.  This avoids unfolding the large
dependent gluing proofs in the inverse laws. -/
private theorem fourBlock_bijective
    {S : Type} {Z : Set (Euc2 × Euc2)}
    (T : Fin 2 → Fin 2 → Set (ClosedD2 × ClosedD2))
    (e : ∀ k l, S ≃ T k l)
    (f g : Fin 2 → Euc2 → Euc2)
    (H : Fin 2 → Euc2 → Prop)
    (mapOut : (Fin 2 × Fin 2) × S → Z)
    (hval : ∀ k l p, (mapOut ((k,l),p)).1 =
      (g k (e k l p).1.1.1, g l (e k l p).1.2.1))
    (hH : ∀ k l p, H k (g k (e k l p).1.1.1) ∧ H l (g l (e k l p).1.2.1))
    (hfg : ∀ k l p, f k (g k (e k l p).1.1.1) = (e k l p).1.1.1 ∧
      f l (g l (e k l p).1.2.1) = (e k l p).1.2.1)
    (huniq : ∀ k l u, H k u → H l u → k = l)
    (hcover : ∀ z : Z, ∃ (k l : Fin 2) (q : T k l), z.1 = (g k q.1.1.1, g l q.1.2.1)) :
    Function.Bijective mapOut := by
  constructor
  · rintro ⟨⟨a,b⟩,p⟩ ⟨⟨c,d⟩,q⟩ h
    have he := (hval a b p).symm.trans ((congrArg Subtype.val h).trans (hval c d q))
    have h1 : g a (e a b p).1.1.1 = g c (e c d q).1.1.1 := congrArg Prod.fst he
    have h2 : g b (e a b p).1.2.1 = g d (e c d q).1.2.1 := congrArg Prod.snd he
    have hac : a = c := huniq a c _ (hH a b p).1 (h1.symm ▸ (hH c d q).1)
    have hbd : b = d := huniq b d _ (hH a b p).2 (h2.symm ▸ (hH c d q).2)
    subst c
    subst d
    have hq : e a b p = e a b q := by
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · exact (hfg a b p).1.symm.trans ((congrArg (f a) h1).trans (hfg a b q).1)
      · exact (hfg a b p).2.symm.trans ((congrArg (f b) h2).trans (hfg a b q).2)
    exact congrArg (fun x => ((a,b),x)) ((e a b).injective hq)
  · intro z
    obtain ⟨k,l,q,hq⟩ := hcover z
    refine ⟨((k,l),(e k l).symm q), Subtype.ext ?_⟩
    rw [hval, Equiv.apply_symm_apply]
    exact hq.symm

set_option maxHeartbeats 3200000 in
/-- **Balanced Single Punctured-Torus Handle Contraction (`contractPuncturedTorusA_balanced`)**:
Upgrades `contractPuncturedTorusA` to prove exact transversality, finiteness, triple-freeness,
and exact zero ordered double-point sign sum (`∑ q ∈ hfin.toFinset, sign q = 0`, hence
`discSelfInterSignSum orient D.disc = 0`) whenever `C_A` is transverse, finite, and triple-free! -/
theorem contractPuncturedTorusA_balanced
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_transv : ∀ x y : ClosedD2, x ≠ y → C_A.disc.core x = C_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_A.disc) (discCoreMap4D C_A.disc) x.1 y.1 ≠ 0)
    (hCA_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_A.disc.core p.1 = C_A.disc.core p.2}.Finite)
    (hCA_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      C_A.disc.core x = C_A.disc.core y → C_A.disc.core x ≠ C_A.disc.core z)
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
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) q.1 q.2 = 0) := by
  classical
  -- Step 1: Collar-injective radial zoom `C₁` of `C_A`, parallel-offset stability, and normal thinning `C₂`.
  obtain ⟨a_z, ha_z, hC1_col, hC1_transv, hC1_fin, hC1_nt⟩ :=
    C_A.exists_collar_inj_half orient hCA_transv hCA_fin hCA_nt
  let C₁ : SmoothCap4D (S.toThickened.basisA j) := C_A.radZoom ha_z
  have hC1_rng : Set.range C₁.disc.framing = Set.range C_A.disc.framing := C_A.radZoom_range_eq ha_z
  have hC1_open : C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := C_A.radZoom_open_eq ha_z
  have hC1_dp_int : ∀ x y : ClosedD2, x ≠ y → C₁.disc.core x = C₁.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := fun x y hxy hEq => by
    have hx : ‖(x : Euc2)‖ < 1 / 2 := by
      by_contra hge
      have := hC1_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) (y, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hge) hEq
      exact hxy (Prod.mk.inj this).1
    have hy : ‖(y : Euc2)‖ < 1 / 2 := by
      by_contra hge
      have := hC1_col (y, ⟨0, mem_closedBall_self zero_le_one⟩) (x, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hge) hEq.symm
      exact hxy (Prod.mk.inj this).1.symm
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ε_off, hε_off_pos, hε_off_le, hpar_eqv, hpar_nt⟩ :=
    disc_parallelOffset_signs_tripleFree orient C₁.disc hC1_dp_int hC1_transv hC1_fin hC1_nt
  let ρ : ℝ := ε_off / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith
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
  -- Offset vectors `w_off 0 = (+ρ/2, 0)` and `w_off 1 = (-ρ/2, 0)`:
  let w_off : Fin 2 → Euc2 := ![WithLp.toLp 2 ![ρ / 2, 0], WithLp.toLp 2 ![-(ρ / 2), 0]]
  have hw_off_norm : ∀ k : Fin 2, ‖w_off k‖ < ε_off := fun k => by
    fin_cases k
    · dsimp only
      have hsq : ‖w_off 0‖ ^ 2 = (ρ / 2) ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off]
      have hn : ‖w_off 0‖ = ρ / 2 := by nlinarith [norm_nonneg (w_off 0)]
      change ‖w_off 0‖ < ε_off; rw [hn]; dsimp only [ρ]; linarith
    · dsimp only
      have hsq : ‖w_off 1‖ ^ 2 = (ρ / 2) ^ 2 := by rw [euc2_norm_sq_expand]; simp [w_off]
      have hn : ‖w_off 1‖ = ρ / 2 := by nlinarith [norm_nonneg (w_off 1)]
      change ‖w_off 1‖ < ε_off; rw [hn]; dsimp only [ρ]; linarith
  have hw_off_le1 : ∀ k : Fin 2, ‖w_off k‖ ≤ 1 := fun k => by linarith [hw_off_norm k, hε_off_le]
  have hw_off_ne : w_off 0 ≠ w_off 1 := fun h => by
    have h0 := congrArg (fun v : Euc2 => v 0) h
    simp only [w_off, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  -- Step 2: Compactness of `modelPuncturedTorus4D`, `W_tor`, `V_int`, `torusPantsBase4D`.
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
  obtain ⟨W_tor, _, hWtor_open, htor_sub_W, hW_sub_dom, htor_injW, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  have hKbase_closed : IsClosed K_base_M :=
    (((isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos).isCompact.image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)).isClosed
  let V_int : Set M := V_amb ∩ K_base_Mᶜ
  have hVint_open : IsOpen V_int := hVamb_open.inter hKbase_closed.isOpen_compl
  have hVint_K : Disjoint V_int K := hVamb_K.mono_left inter_subset_left
  have hC2_closed : IsClosed (Set.range C₂.disc.framing) := (isCompact_range C₂.disc.framing.continuous).isClosed
  let V_pants : Set M := V_amb ∩ (Set.range C₂.disc.framing)ᶜ
  have hVpants_open : IsOpen V_pants := hVamb_open.inter hC2_closed.isOpen_compl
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
    refine ⟨hVamb_tor ⟨w, hw_tor, rfl⟩, ?_⟩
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
    rintro _ ⟨p, rfl⟩
    rw [S.basisA_eq j p]
    exact ⟨hVamb_tor ⟨_, (hbasisA_props p).1, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j (hbasisA_props p).1 (hbasisA_props p).2.2.2⟩
  -- Step 3: Build the two exact sign-separated bent caps `D_neg_raw`, `D_pos_raw`, reparametrize + `radZoom 42`!
  have mkBdy : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ b_s : FramedDiskBoundary M K,
        ∀ p : attachingRegion,
          b_s.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1) := fun sgn hsgn => by
    have habs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with rfl | rfl <;> norm_num
    let f : attachingRegion → Euc4 := fun p => torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1
    have hf_tor : ∀ p, f p ∈ modelPuncturedTorus4D := fun p =>
      ⟨((⟨p.1.1.1, p.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 habs)⟩),
        p.1.2), ⟨by
          change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
          rw [norm_sq_chordS1_sub_e0 habs]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], mem_univ _⟩, rfl⟩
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
  obtain ⟨D_neg_raw, hDn_rng, hDn_openW, hDn_openM, hDn_col, hDn_ch_rng, hDn_ch_col, hDn_disj_opp, hDn_inner, hDn_core⟩ :=
    torusBendCap4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C₂ hC2_disj hC2_col false
      b_neg_raw (by simpa [bendSgn] using hb_neg_raw) V_int hVint_open hbasisA_in_Vint hVint_K
  obtain ⟨D_pos_raw, hDp_rng, hDp_openW, hDp_openM, hDp_col, hDp_ch_rng, hDp_ch_col, hDp_disj_opp, hDp_inner, hDp_core⟩ :=
    torusBendCap4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C₂ hC2_disj hC2_col true
      b_pos_raw (by simpa [bendSgn] using hb_pos_raw) V_int hVint_open hbasisA_in_Vint hVint_K
  -- Mutual collar disjointness between `D_neg_raw` and `D_pos_raw`!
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
  -- Reparametrize by `neg`, `mobiusNeg`/`mobiusPos`, `conjEps hε`, and `radZoom 42`!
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
  -- Explicit 2D coordinate maps `ψ k` and `ψ_inv k` between `D_k k` and `D_raw k`:
  let ψ : Fin 2 → Euc2 → Euc2 := fun k u =>
    -(if k = 0 then mobiusNeg2D (conjEps2D ε (radZoom2D 42 u)) else mobiusPos2D (conjEps2D ε (radZoom2D 42 u)))
  let ψ_inv : Fin 2 → Euc2 → Euc2 := fun k z =>
    radZoomInv2D 42 (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))
  have hψ_le1 : ∀ (k : Fin 2) (u : Euc2), ‖u‖ ≤ 1 → ‖ψ k u‖ ≤ 1 := fun k u hu => by
    have hr1 : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by
      rw [asym_conjEps2D_norm hε]; exact (radZoom2D_norm_le_one_iff ha42 u).mpr hu
    dsimp only [ψ]; rw [norm_neg]; split_ifs
    · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by linarith)).mpr hr1
    · exact (DiscAuto2D.mobiusPos.norm_le_one_iff _ (by linarith)).mpr hr1
  have hψ_leftInv : ∀ (k : Fin 2) (u : Euc2), ‖u‖ ≤ 1 → ψ_inv k (ψ k u) = u := fun k u hu => by
    have hr1 : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by
      rw [asym_conjEps2D_norm hε]; exact (radZoom2D_norm_le_one_iff ha42 u).mpr hu
    dsimp only [ψ_inv, ψ]; rw [neg_neg]
    split_ifs
    · rw [mobiusNeg2D_invol (by linarith), asym_conjEps2D_invol hε, radZoom2D_leftInv ha42]
    · rw [mobiusPos2D_leftInv (by linarith), asym_conjEps2D_invol hε, radZoom2D_leftInv ha42]
  have hψ_rightInv : ∀ (k : Fin 2) (z : Euc2), ‖z‖ ≤ 1 → ψ k (ψ_inv k z) = z := fun k z hz => by
    have hm1 : ‖if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)‖ ≤ 1 := by
      split_ifs
      · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by rw [norm_neg]; linarith)).mpr (by rw [norm_neg]; exact hz)
      · exact DiscAuto2D.mobiusPos.inv_norm_le_one (-z) (by rw [norm_neg]; exact hz)
    have hcm1 : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ≤ 1 := by
      rw [asym_conjEps2D_norm hε]; exact hm1
    have hdom : (42 - 1 : ℝ) * ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 < 42 := by
      have hsq : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))]
      nlinarith
    dsimp only [ψ, ψ_inv]
    rw [radZoom2D_rightInv ha42 hdom, asym_conjEps2D_invol hε]
    split_ifs
    · rw [mobiusNeg2D_invol (by rw [norm_neg]; linarith), neg_neg]
    · rw [mobiusPos2D_rightInv (by rw [norm_neg]; linarith), neg_neg]
  have hψ_inv_le1 : ∀ (k : Fin 2) (z : Euc2), ‖z‖ ≤ 1 → ‖ψ_inv k z‖ ≤ 1 := fun k z hz => by
    have hm1 : ‖if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)‖ ≤ 1 := by
      split_ifs
      · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by rw [norm_neg]; linarith)).mpr (by rw [norm_neg]; exact hz)
      · exact DiscAuto2D.mobiusPos.inv_norm_le_one (-z) (by rw [norm_neg]; exact hz)
    have hcm1 : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ≤ 1 := by
      rw [asym_conjEps2D_norm hε]; exact hm1
    have hdom : (42 - 1 : ℝ) * ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 < 42 := by
      have hsq : ‖conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z))‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))]
      nlinarith
    have hrz : radZoom2D 42 (ψ_inv k z) = conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)) :=
      radZoom2D_rightInv ha42 hdom
    exact (radZoom2D_norm_le_one_iff ha42 _).mp (hrz.symm ▸ hcm1)
  have hψ_collar_gt : ∀ (k : Fin 2) (u : Euc2), 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → 1 / 3 < ‖ψ k u‖ := fun k u hlo hhi => by
    have hr_gt : 19 / 20 < ‖radZoom2D 42 u‖ := radZoom2D_norm_gt_of_ge_half (by norm_num) (by norm_num) ha42 ha42_ge hlo
    have hr_le : ‖radZoom2D 42 u‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha42 u).mpr hhi
    have hc_gt : 19 / 20 ≤ ‖conjEps2D ε (radZoom2D 42 u)‖ := by rw [asym_conjEps2D_norm hε]; exact hr_gt.le
    have hc_le : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by rw [asym_conjEps2D_norm hε]; exact hr_le
    dsimp only [ψ]; rw [norm_neg]; split_ifs
    · exact mobiusNeg2D_norm_gt_third_of_ge hc_gt hc_le
    · exact mobiusPos2D_norm_gt_third_of_ge hc_gt hc_le
  have hψ_inv_lt_half : ∀ (k : Fin 2) (z : Euc2), ‖z‖ < 1 / 3 → ‖ψ_inv k z‖ < 1 / 2 := fun k z hz => by
    by_contra hge
    have h1 := hψ_collar_gt k (ψ_inv k z) (not_lt.mp hge) (hψ_inv_le1 k z (by linarith))
    rw [hψ_rightInv k z (by linarith)] at h1; linarith
  let mkRawH : Fin 2 → StandardHandle → StandardHandle := fun k p =>
    (⟨ψ k p.1.1, mem_closedBall_zero_iff.mpr (hψ_le1 k p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have hD0_framing : ∀ p : StandardHandle, D0.disc.framing p = D_neg_raw.disc.framing (mkRawH 0 p) := fun p => rfl
  have hD1_framing : ∀ p : StandardHandle, D1.disc.framing p = D_pos_raw.disc.framing (mkRawH 1 p) := fun p => rfl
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
    · exact Set.disjoint_left.mp hVamb_K hV.1 hyK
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
      nlinarith [norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith [norm_nonneg pantsHolePos32]
  have hcr_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := by
    have hsep : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith [norm_nonneg (pantsHoleNeg - pantsHolePos32)]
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
  -- Sign-separated seam open neighborhoods `V_k 0, V_k 1`!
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
          rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of (by rw [asym_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 ((-1) * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
             mem_univ _⟩, rfl⟩
        have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
        exact ⟨hVamb_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor (by
          rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖])⟩
      · change S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))) ∈ V_int
        rw [hFbase_pos p]
        have hθ1 : ‖-(mobiusPos2D (conjEps2D ε p.1.1.1))‖ = 1 := by
          rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of (by rw [asym_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 (1 * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
             mem_univ _⟩, rfl⟩
        have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
        exact ⟨hVamb_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor (by
          rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖])⟩
    · fin_cases k
      · change S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))) ∈ S.torusMap j '' W_ch 0
        rw [hFbase_neg p]
        have hθ1 : ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1))‖ = 1 := by
          rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of (by rw [asym_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 ((-1) * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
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
          rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of (by rw [asym_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
        have hφ1 : ‖chordS1 (1 * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
        have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        have htor : torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
            ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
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
    have hl : l = oppIdx k := by
      fin_cases k <;> fin_cases l
      · exact absurd rfl hkl
      · rfl
      · rfl
      · exact absurd rfl hkl
    rw [hl]; exact disjoint_compl_left.mono_left inter_subset_right
  obtain ⟨D, _, _, _, _, hD_rng, hD_core_ev, hD_noncore_inj⟩ :=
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
            have hs := euc2_norm_sq_expand (torusThickInvPhi w); rw [hw_phi1] at hs; nlinarith
          nlinarith [sq_nonneg ‖torusThickInvTheta w - torusBaseE0‖, show (torusThickInvPhi w) 0 < 7 / 8 from hw_lt]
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
      · exact Or.inr hVp.1
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      rcases hDk_rng_sub k hk with (hT | hC) | hVi
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hVi.1
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩; exact Or.inr hk.1.1.1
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
  -- Step 6: Exact 4-block double-point classification & algebraic sign cancellation!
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
      nlinarith [hcr_pos k]
    refine ⟨hd, ?_⟩
    calc ‖Φ_inv k x‖ = ‖c k + (Φ_inv k x - c k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c k‖ + ‖Φ_inv k x - c k‖ := norm_add_le _ _
      _ < ‖c k‖ + r k := by linarith [hcr_pos k]
      _ < 1 := hcr_in k
  -- Core germ identity on `{‖u - c k‖ < (1/2) * r k, ‖Φ k u‖ < 1/2}`:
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
    -- 1. `discCoreMap4D D.disc =ᶠ[𝓝 u] discCoreMap4D (D_k k).disc ∘ affInv`:
    have hev1 : discCoreMap4D D.disc =ᶠ[𝓝 u] fun x => discCoreMap4D (D_k k).disc ((r k)⁻¹ • (x - c k)) := by
      have h4 := hD_core_ev k (euc2ProdToEuc4 (u, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
      have hcont : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
        euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
      refine (h4.comp_tendsto hcont.continuousAt.tendsto).mono fun x hx => ?_
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hx
    -- 2. `discCoreMap4D (D_k k).disc =ᶠ[𝓝 u'] discCoreMap4D (D_raw k).disc ∘ ψ k`:
    have haff_cont : Continuous (fun x : Euc2 => (r k)⁻¹ • (x - c k)) := by
      fun_prop
    have hψ_ev : discCoreMap4D (D_k k).disc =ᶠ[𝓝 u'] fun x =>
        C₂.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • ψ k x, WithLp.toLp 2 ![-(sgn_k k * (1 / 2)), 0])) := by
      have hrz_cont : Continuous (radZoom2D 42) := (contDiff_radZoom2D ha42).continuous
      have hrz_le : ‖radZoom2D 42 u'‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha42 u').mpr (by linarith)
      have hcj_le : ‖conjEps2D ε (radZoom2D 42 u')‖ ≤ 1 := by rw [asym_conjEps2D_norm hε]; exact hrz_le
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
        have hc2 : ContinuousAt (conjEps2D ε ∘ radZoom2D 42) u' := (asym_contDiff_conjEps2D ε).continuous.continuousAt.comp hc1
        have hmob : ContinuousAt mobiusNeg2D (conjEps2D ε (radZoom2D 42 u')) :=
          DiscAuto2D.mobiusNeg.contDiffOn_toFun.continuousOn.continuousAt
            ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖conjEps2D ε (radZoom2D 42 u')‖ < 5 / 4))
        have hc3 : ContinuousAt (mobiusNeg2D ∘ (conjEps2D ε ∘ radZoom2D 42)) u' :=
          ContinuousAt.comp (f := conjEps2D ε ∘ radZoom2D 42) hmob hc2
        have hc4 : ContinuousAt (ψ 0) u' := continuous_neg.continuousAt.comp hc3
        exact h_rz.trans ((h_e1.comp_tendsto hc1.tendsto).trans
          ((h_e2.comp_tendsto hc2.tendsto).trans ((h_e3.comp_tendsto hc3.tendsto).trans (h_e4.comp_tendsto hc4.tendsto))))
      · have hm_le : ‖mobiusPos2D (conjEps2D ε (radZoom2D 42 u'))‖ ≤ 1 :=
          (DiscAuto2D.mobiusPos.norm_le_one_iff _ (by linarith)).mpr hcj_le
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
        have hc2 : ContinuousAt (conjEps2D ε ∘ radZoom2D 42) u' := (asym_contDiff_conjEps2D ε).continuous.continuousAt.comp hc1
        have hmob : ContinuousAt mobiusPos2D (conjEps2D ε (radZoom2D 42 u')) :=
          DiscAuto2D.mobiusPos.contDiffOn_toFun.continuousOn.continuousAt
            ((isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖conjEps2D ε (radZoom2D 42 u')‖ < 5 / 4))
        have hc3 : ContinuousAt (mobiusPos2D ∘ (conjEps2D ε ∘ radZoom2D 42)) u' :=
          ContinuousAt.comp (f := conjEps2D ε ∘ radZoom2D 42) hmob hc2
        have hc4 : ContinuousAt (ψ 1) u' := continuous_neg.continuousAt.comp hc3
        exact h_rz.trans ((h_e1.comp_tendsto hc1.tendsto).trans
          ((h_e2.comp_tendsto hc2.tendsto).trans ((h_e3.comp_tendsto hc3.tendsto).trans (h_e4.comp_tendsto hc4.tendsto))))
    -- 3. `C₂.extMap (y, (-(sgn_k k / 2), 0)) = discOffsetCore4D C₁.disc (w_off k) y` on `{‖y‖ < 5/8}`:
    have hΦ_contAt : ContinuousAt (Φ k) u := (det_fderiv_phiHole hε k (c k) (hcr_pos k) (by linarith : ‖(r k)⁻¹ • (u - c k)‖ ≤ 1)).1.continuousAt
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
      fin_cases k <;> (ext i; fin_cases i <;> simp [sgn_k, w_off, div_eq_mul_inv])
  -- Classify EVERY pair `(u₁, u₂) ∈ orderedDPSet4D (discCoreMap4D D.disc)`!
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
    obtain ⟨k₁, hk1⟩ := hk1_ex
    obtain ⟨k₂, hk2⟩ := hk2_ex
    have hD1_eq : discCoreMap4D D.disc u₁ = discCoreMap4D (D_k k₁).disc ((r k₁)⁻¹ • (u₁ - c k₁)) := by
      have h4 := (hD_core_ev k₁ (euc2ProdToEuc4 (u₁, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk1)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using h4
    have hD2_eq : discCoreMap4D D.disc u₂ = discCoreMap4D (D_k k₂).disc ((r k₂)⁻¹ • (u₂ - c k₂)) := by
      have h4 := (hD_core_ev k₂ (euc2ProdToEuc4 (u₂, 0))
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk2)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
      simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using h4
    have hu1'_lt : ‖(r k₁)⁻¹ • (u₁ - c k₁)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₁), inv_mul_lt_iff₀ (hcr_pos k₁)]; linarith
    have hu2'_lt : ‖(r k₂)⁻¹ • (u₂ - c k₂)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₂), inv_mul_lt_iff₀ (hcr_pos k₂)]; linarith
    have hψ1_lt : ‖ψ k₁ ((r k₁)⁻¹ • (u₁ - c k₁))‖ < 1 / 3 := by
      by_contra hge; push Not at hge
      let q₁ : StandardHandle := (⟨(r k₁)⁻¹ • (u₁ - c k₁), mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let q₂ : StandardHandle := (⟨(r k₂)⁻¹ • (u₂ - c k₂), mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hqEq : (D_k k₁).disc.framing q₁ = (D_k k₂).disc.framing q₂ := by
        rw [← (D_k k₁).disc.extMap_eq, ← (D_k k₂).disc.extMap_eq]
        exact hD1_eq.symm.trans (hEq.trans hD2_eq)
      by_cases hkk : k₁ = k₂
      · subst hkk
        fin_cases k₁
        · change D0.disc.framing q₁ = D0.disc.framing q₂ at hqEq
          rw [hD0_framing q₁, hD0_framing q₂] at hqEq
          have hpair := hDn_col (mkRawH 0 q₁) (mkRawH 0 q₂) hge hqEq
          have hψeq : ψ 0 ((r 0)⁻¹ • (u₁ - c 0)) = ψ 0 ((r 0)⁻¹ • (u₂ - c 0)) := congrArg Subtype.val (Prod.mk.inj hpair).1
          have hinv := congrArg (ψ_inv 0) hψeq
          rw [hψ_leftInv 0 ((r 0)⁻¹ • (u₁ - c 0)) (le_trans hu1'_lt.le (by norm_num)),
            hψ_leftInv 0 ((r 0)⁻¹ • (u₂ - c 0)) (le_trans hu2'_lt.le (by norm_num))] at hinv
          exact hne (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (hcr_pos 0).ne') hinv))
        · change D1.disc.framing q₁ = D1.disc.framing q₂ at hqEq
          rw [hD1_framing q₁, hD1_framing q₂] at hqEq
          have hpair := hDp_col (mkRawH 1 q₁) (mkRawH 1 q₂) hge hqEq
          have hψeq : ψ 1 ((r 1)⁻¹ • (u₁ - c 1)) = ψ 1 ((r 1)⁻¹ • (u₂ - c 1)) := congrArg Subtype.val (Prod.mk.inj hpair).1
          have hinv := congrArg (ψ_inv 1) hψeq
          rw [hψ_leftInv 1 ((r 1)⁻¹ • (u₁ - c 1)) (le_trans hu1'_lt.le (by norm_num)),
            hψ_leftInv 1 ((r 1)⁻¹ • (u₂ - c 1)) (le_trans hu2'_lt.le (by norm_num))] at hinv
          exact hne (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (hcr_pos 1).ne') hinv))
      · fin_cases k₁ <;> fin_cases k₂
        · exact absurd rfl hkk
        · change D0.disc.framing q₁ = D1.disc.framing q₂ at hqEq
          rw [hD0_framing q₁, hD1_framing q₂] at hqEq
          exact Set.disjoint_left.mp hraw_disj_01 ⟨mkRawH 0 q₁, hge, rfl⟩ ⟨mkRawH 1 q₂, hqEq.symm⟩
        · change D1.disc.framing q₁ = D0.disc.framing q₂ at hqEq
          rw [hD1_framing q₁, hD0_framing q₂] at hqEq
          exact Set.disjoint_left.mp hraw_disj_10 ⟨mkRawH 1 q₁, hge, rfl⟩ ⟨mkRawH 0 q₂, hqEq.symm⟩
        · exact absurd rfl hkk
    have hψ2_lt : ‖ψ k₂ ((r k₂)⁻¹ • (u₂ - c k₂))‖ < 1 / 3 := by
      by_contra hge; push Not at hge
      let q₁ : StandardHandle := (⟨(r k₁)⁻¹ • (u₁ - c k₁), mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let q₂ : StandardHandle := (⟨(r k₂)⁻¹ • (u₂ - c k₂), mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hqEq : (D_k k₂).disc.framing q₂ = (D_k k₁).disc.framing q₁ := by
        rw [← (D_k k₂).disc.extMap_eq, ← (D_k k₁).disc.extMap_eq]
        exact hD2_eq.symm.trans (hEq.symm.trans hD1_eq)
      by_cases hkk : k₁ = k₂
      · subst hkk
        fin_cases k₁
        · change D0.disc.framing q₂ = D0.disc.framing q₁ at hqEq
          rw [hD0_framing q₂, hD0_framing q₁] at hqEq
          have hpair := hDn_col (mkRawH 0 q₂) (mkRawH 0 q₁) hge hqEq
          have hψeq : ψ 0 ((r 0)⁻¹ • (u₂ - c 0)) = ψ 0 ((r 0)⁻¹ • (u₁ - c 0)) := congrArg Subtype.val (Prod.mk.inj hpair).1
          have hinv := congrArg (ψ_inv 0) hψeq
          rw [hψ_leftInv 0 ((r 0)⁻¹ • (u₁ - c 0)) (le_trans hu1'_lt.le (by norm_num)),
            hψ_leftInv 0 ((r 0)⁻¹ • (u₂ - c 0)) (le_trans hu2'_lt.le (by norm_num))] at hinv
          exact hne (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (hcr_pos 0).ne') hinv.symm))
        · change D1.disc.framing q₂ = D1.disc.framing q₁ at hqEq
          rw [hD1_framing q₂, hD1_framing q₁] at hqEq
          have hpair := hDp_col (mkRawH 1 q₂) (mkRawH 1 q₁) hge hqEq
          have hψeq : ψ 1 ((r 1)⁻¹ • (u₂ - c 1)) = ψ 1 ((r 1)⁻¹ • (u₁ - c 1)) := congrArg Subtype.val (Prod.mk.inj hpair).1
          have hinv := congrArg (ψ_inv 1) hψeq
          rw [hψ_leftInv 1 ((r 1)⁻¹ • (u₁ - c 1)) (le_trans hu1'_lt.le (by norm_num)),
            hψ_leftInv 1 ((r 1)⁻¹ • (u₂ - c 1)) (le_trans hu2'_lt.le (by norm_num))] at hinv
          exact hne (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (hcr_pos 1).ne') hinv.symm))
      · fin_cases k₁ <;> fin_cases k₂
        · exact absurd rfl hkk
        · change D1.disc.framing q₂ = D0.disc.framing q₁ at hqEq
          rw [hD1_framing q₂, hD0_framing q₁] at hqEq
          exact Set.disjoint_left.mp hraw_disj_10 ⟨mkRawH 1 q₂, hge, rfl⟩ ⟨mkRawH 0 q₁, hqEq.symm⟩
        · change D0.disc.framing q₂ = D1.disc.framing q₁ at hqEq
          rw [hD0_framing q₂, hD1_framing q₁] at hqEq
          exact Set.disjoint_left.mp hraw_disj_01 ⟨mkRawH 0 q₂, hge, rfl⟩ ⟨mkRawH 1 q₁, hqEq.symm⟩
        · exact absurd rfl hkk
    have hΦ1_lt : ‖Φ k₁ u₁‖ < 1 / 2 := by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
    have hΦ2_lt : ‖Φ k₂ u₂‖ < 1 / 2 := by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
    have h1_val := (hD_core_germ k₁ u₁ hk1 hΦ1_lt).self_of_nhds
    have h2_val := (hD_core_germ k₂ u₂ hk2 hΦ2_lt).self_of_nhds
    refine ⟨k₁, k₂, hk1, hk2, hΦ1_lt, hΦ2_lt, ?_, h1_val.symm.trans (hEq.trans h2_val)⟩
    by_cases hkk : k₁ = k₂
    · left; subst hkk; intro hΦeq
      have h1 := congrArg (Φ_inv k₁) hΦeq
      rw [hΦ_leftInv k₁ u₁ (by linarith [hcr_pos k₁]), hΦ_leftInv k₁ u₂ (by linarith [hcr_pos k₁])] at h1
      exact hne h1
    · right; fin_cases k₁ <;> fin_cases k₂
      · exact absurd rfl hkk
      · exact hw_off_ne
      · exact hw_off_ne.symm
      · exact absurd rfl hkk
  -- Build the exact 4-block bijection `e_all : (Fin 2 × Fin 2) × S₁ ≃ orderedDPSet4D (discCoreMap4D D.disc)`!
  let S₁ : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2}
  let _ : Fintype S₁ := hC1_fin.fintype
  have hpar_choose : ∀ k₁ k₂ : Fin 2,
      ∃ e : S₁ ≃ {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ w_off k₁ ≠ w_off k₂) ∧
          discOffsetCore4D C₁.disc (w_off k₁) p.1.1 = discOffsetCore4D C₁.disc (w_off k₂) p.2.1},
        ∀ p : S₁, manifoldTransverseSign4D orient (discOffsetCore4D C₁.disc (w_off k₁))
            (discOffsetCore4D C₁.disc (w_off k₂)) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1 :=
    fun k₁ k₂ => hpar_eqv (w_off k₁) (w_off k₂) (hw_off_norm k₁) (hw_off_norm k₂)
  choose e_blk he_blk_sgn using hpar_choose
  -- Every offset intersection `(x, y)` of `(w_off k₁, w_off k₂)` has `‖x‖ < 1/2` and `‖y‖ < 1/2`!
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
  -- Unique hole index for any `u` with `‖u - c k‖ < (1/2) * r k`:
  have hhole_uniq : ∀ (k l : Fin 2) (u : Euc2), ‖u - c k‖ < (1 / 2) * r k → ‖u - c l‖ < (1 / 2) * r l → k = l := by
    intro k l u hk hl
    by_contra hne
    have hsep := hcr_disj hne
    have htri : ‖c k - c l‖ ≤ ‖u - c k‖ + ‖u - c l‖ := by
      rw [show c k - c l = (u - c l) - (u - c k) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    linarith [hcr_pos k, hcr_pos l]
  -- Forward map `(Fin 2 × Fin 2) × S₁ → orderedDPSet4D (discCoreMap4D D.disc)`:
  let toDP : (Fin 2 × Fin 2) × S₁ → orderedDPSet4D (discCoreMap4D D.disc) := fun ⟨⟨k₁, k₂⟩, p⟩ =>
    let q := (e_blk k₁ k₂ p).1
    let hlt := hoff_lt_half k₁ k₂ q.1 q.2 (e_blk k₁ k₂ p).2.1 (e_blk k₁ k₂ p).2.2
    let h1 := hΦ_inv_hole k₁ q.1.1 hlt.1
    let h2 := hΦ_inv_hole k₂ q.2.1 hlt.2
    let u₁ := Φ_inv k₁ q.1.1
    let u₂ := Φ_inv k₂ q.2.1
    ⟨(u₁, u₂), mem_closedBall_zero_iff.mpr h1.2.le, mem_closedBall_zero_iff.mpr h2.2.le,
      by
        intro huEq
        change u₁ = u₂ at huEq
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
  -- Prove the inverse laws with abstract maps, avoiding expansion of
  -- proof-bearing gluing and choice terms.
  let T : Fin 2 → Fin 2 → Set (ClosedD2 × ClosedD2) := fun k₁ k₂ =>
    {q | (q.1 ≠ q.2 ∨ w_off k₁ ≠ w_off k₂) ∧
      discOffsetCore4D C₁.disc (w_off k₁) q.1.1 = discOffsetCore4D C₁.disc (w_off k₂) q.2.1}
  have htoBij : Function.Bijective toDP := by
    apply fourBlock_bijective T e_blk Φ Φ_inv
      (fun k u => ‖u - c k‖ < (1 / 2) * r k) toDP
    · intro k₁ k₂ p
      rfl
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
      obtain ⟨k₁,k₂,hk1,hk2,hΦ1,hΦ2,hne,hoff⟩ :=
        hDP_classify z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let x : ClosedD2 := ⟨Φ k₁ z.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      let y : ClosedD2 := ⟨Φ k₂ z.1.2, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hxy : (x,y) ∈ T k₁ k₂ := by
        refine ⟨?_,hoff⟩
        rcases hne with hne | hne
        · exact Or.inl (fun h => hne (congrArg Subtype.val h))
        · exact Or.inr hne
      refine ⟨k₁,k₂,⟨(x,y),hxy⟩,Prod.ext ?_ ?_⟩
      · exact (hΦ_leftInv k₁ z.1.1 (by linarith [hcr_pos k₁])).symm
      · exact (hΦ_leftInv k₂ z.1.2 (by linarith [hcr_pos k₂])).symm
  let e_all : (Fin 2 × Fin 2) × S₁ ≃ orderedDPSet4D (discCoreMap4D D.disc) :=
    Equiv.ofBijective toDP htoBij
  -- Sign transport on every `(k₁, k₂, p)`:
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
    set u₁ := Φ_inv k₁ q.1.1
    set u₂ := Φ_inv k₂ q.2.1
    have hΦ1_eq : Φ k₁ u₁ = q.1.1 := hΦ_rightInv k₁ q.1.1 hlt.1
    have hΦ2_eq : Φ k₂ u₂ = q.2.1 := hΦ_rightInv k₂ q.2.1 hlt.2
    have hg1 := hD_core_germ k₁ u₁ h1.1 (hΦ1_eq.symm ▸ hlt.1)
    have hg2 := hD_core_germ k₂ u₂ h2.1 (hΦ2_eq.symm ▸ hlt.2)
    change manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) u₁ u₂ = _
    rw [manifoldTransverseSign4D_congr_nhds orient hg1 hg2]
    have hd1 := det_fderiv_phiHole hε k₁ (c k₁) (hcr_pos k₁) (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₁), inv_mul_le_iff₀ (hcr_pos k₁), mul_one]
      linarith [h1.1, hcr_pos k₁])
    have hd2 := det_fderiv_phiHole hε k₂ (c k₂) (hcr_pos k₂) (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hcr_pos k₂), inv_mul_le_iff₀ (hcr_pos k₂), mul_one]
      linarith [h2.1, hcr_pos k₂])
    have hoff_diff : ∀ (m : M) (w : Euc2) (x : Euc2), discOffsetCore4D C₁.disc w x ∈ (chartAt Euc4 m).source →
        DifferentiableAt ℝ (chartAt Euc4 m ∘ discOffsetCore4D C₁.disc w) x := fun m w x hm => by
      let e := chartAt Euc4 m
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discOffsetCore4D C₁.disc w x) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt (e.open_source.mem_nhds hm)
      have hcm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discOffsetCore4D C₁.disc w) x :=
        C₁.disc.contMDiff_extMap.contMDiffAt.comp x
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp x hcm)).differentiableAt (by simp)
    have hEq_off : discOffsetCore4D C₁.disc (w_off k₁) (Φ k₁ u₁) = discOffsetCore4D C₁.disc (w_off k₂) (Φ k₂ u₂) := by
      rw [hΦ1_eq, hΦ2_eq]; exact (e_blk k₁ k₂ p).2.2
    rw [manifoldTransverseSign4D_comp_diffeo_left orient
      (hoff_diff _ (w_off k₁) (Φ k₁ u₁) (mem_chart_source Euc4 _)) hd1.1 hd1.2.1]
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (hoff_diff _ (w_off k₂) (Φ k₂ u₂) (hEq_off ▸ mem_chart_source Euc4 _)) hd2.1 hd2.2.1]
    rw [hd1.2.2, hd2.2.2, hΦ1_eq, hΦ2_eq, he_blk_sgn k₁ k₂ p]
    fin_cases k₁ <;> fin_cases k₂ <;> by_cases hεpos : 0 < ε <;> simp [hεpos]
  -- Assemble all 6 conclusions of `contractPuncturedTorusA_balanced`!
  have hfin_ord : (orderedDPSet4D (discCoreMap4D D.disc)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e_all)
  have hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite := by
    refine hfin_ord.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) ?_ |>.subset ?_
    · intro p _ q _ h; exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
    · rintro ⟨x, y⟩ ⟨hxy, hEq⟩
      refine ⟨x.2, y.2, fun h => hxy (Subtype.ext h), ?_⟩
      change D.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D.disc.extMap_eq, D.disc.extMap_eq]; exact hEq
  have hD_transv : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    have hmem : (x.1, y.1) ∈ orderedDPSet4D (discCoreMap4D D.disc) := by
      refine ⟨x.2, y.2, fun h => hxy (Subtype.ext h), ?_⟩
      change D.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D.disc.extMap_eq, D.disc.extMap_eq]; exact hEq
    obtain ⟨⟨⟨k₁, k₂⟩, p⟩, hpEq⟩ := e_all.surjective ⟨(x.1, y.1), hmem⟩
    have hxEq : (e_all ((k₁, k₂), p)).1.1 = x.1 := congrArg (fun z => z.1.1) hpEq
    have hyEq : (e_all ((k₁, k₂), p)).1.2 = y.1 := congrArg (fun z => z.1.2) hpEq
    rw [← hxEq, ← hyEq, hsign_blk k₁ k₂ p]
    refine mul_ne_zero (by split_ifs <;> norm_num) (hC1_transv p.1.1 p.1.2 p.2.1 p.2.2)
  have hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z := by
    intro x y z hxy hxz hyz hEq12 hEq13
    have h12_c : discCoreMap4D D.disc x.1 = discCoreMap4D D.disc y.1 := by
      change D.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D.disc.extMap_eq, D.disc.extMap_eq]; exact hEq12
    have h13_c : discCoreMap4D D.disc x.1 = discCoreMap4D D.disc z.1 := by
      change D.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D.disc.extMap (handleToEuc4 (z, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D.disc.extMap_eq, D.disc.extMap_eq]; exact hEq13
    obtain ⟨k₁, k₂, hk1, hk2, hΦ1, hΦ2, h12_ne, h12_off⟩ :=
      hDP_classify x.1 y.1 x.2 y.2 (fun h => hxy (Subtype.ext h)) h12_c
    obtain ⟨k₁', k₃, hk1', hk3, hΦ1', hΦ3, h13_ne, h13_off⟩ :=
      hDP_classify x.1 z.1 x.2 z.2 (fun h => hxz (Subtype.ext h)) h13_c
    have hk1_eq : k₁' = k₁ := hhole_uniq k₁' k₁ x.1 hk1' hk1
    subst k₁'
    let u₁ : ClosedD2 := ⟨Φ k₁ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let u₂ : ClosedD2 := ⟨Φ k₂ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let u₃ : ClosedD2 := ⟨Φ k₃ z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have h23_ne : u₂ ≠ u₃ ∨ w_off k₂ ≠ w_off k₃ := by
      by_cases hkk : k₂ = k₃
      · left; subst k₃; intro hu23
        have h1 := congrArg (fun q : ClosedD2 => Φ_inv k₂ q.1) hu23
        dsimp only [u₂, u₃] at h1
        rw [hΦ_leftInv k₂ y.1 (by linarith [hk2, hcr_pos k₂]), hΦ_leftInv k₂ z.1 (by linarith [hk3, hcr_pos k₂])] at h1
        exact hyz (Subtype.ext h1)
      · right; fin_cases k₂ <;> fin_cases k₃
        · exact absurd rfl hkk
        · exact hw_off_ne
        · exact hw_off_ne.symm
        · exact absurd rfl hkk
    exact hpar_nt u₁ u₂ u₃ (w_off k₁) (w_off k₂) (w_off k₃)
      (hw_off_norm k₁) (hw_off_norm k₂) (hw_off_norm k₃)
      (h12_ne.imp (fun h h' => h (congrArg Subtype.val h')) id)
      (h13_ne.imp (fun h h' => h (congrArg Subtype.val h')) id)
      h23_ne h12_off h13_off
  have hsum_zero : ∑ q ∈ hfin_ord.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) q.1 q.2 = 0 :=
    orderedDP_sum_zero_of_four_blocks orient hfin_ord e_all
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₁.disc) p.1.1.1 p.1.2.1)
      hsign_blk
  exact ⟨D, hD_rng_final, hD_disj_base, hD_transv, hD_fin, hD_nt, hfin_ord, hsum_zero⟩

end ContractPuncturedTorusBalanced

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.contractPuncturedTorusA_balanced
