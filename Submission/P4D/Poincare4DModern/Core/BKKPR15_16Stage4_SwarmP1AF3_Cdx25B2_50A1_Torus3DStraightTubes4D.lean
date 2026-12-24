import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Elementary 3D-to-4D regular meridian-tube annulus primitives in
`s31cMerTubeChart4D false` coordinates:
1. `cdx25B2_postcomp_regular`: pushes any `Cdx25B2RegularAnnulus Euc4` through an
   open regular injective chart `F : Euc4 → M`.
2. `cdx25B2_horiz_tube4D`: straight `-α` tube with smooth `ψ` shift.
3. `cdx25B2_vert_tube4D`: straight `+r` tube with `δ_1 → δ_2` normal rescaling and
   optional `s31cCircleIso` circle isotopy (`0 → 1`).
4. `cdx25B2_corner_tube4D`: smooth 90° corners (`-r → -α`, `-α → +r`, `+r → -α`)
   built from `s31c_quarter_turn_2d` with a `2 * δ_w` exit tail guaranteeing strict
   single-coordinate separation at BOTH endpoints. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Post-compose a regular 4D annulus in `Euc4` with an open regular injective chart `Euc4 → M`. -/
def cdx25B2_postcomp_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (A : Cdx25B2RegularAnnulus Euc4) {V : Set Euc4} (hV : IsOpen V)
    {F : Euc4 → M}
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V)
    (hF_bij : ∀ p ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p))
    (hF_inj : InjOn F V)
    (hSub : A.F '' cdx25B_annulus ⊆ V) :
    Cdx25B2RegularAnnulus M := by
  have hA_cd_euc : ContDiffOn ℝ ∞ A.F A.U := contMDiffOn_iff_contDiffOn.mp A.hcd
  have hA_bij_euc : ∀ z ∈ A.U, Bijective (fderiv ℝ A.F z) := fun z hz => by
    simpa [chartAt, Function.comp_def] using A.hbij z hz
  have hPre := cdx25B2_precomp_regular A.hU hV hF_cd hF_bij hA_cd_euc hA_bij_euc
  exact {
    U := A.U ∩ A.F ⁻¹' V
    F := F ∘ A.F
    hU := hPre.1
    hSub := fun z hz => ⟨A.hSub hz, hSub ⟨z, hz, rfl⟩⟩
    hcd := hPre.2.1
    hbij := hPre.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      A.hinj hz₁ hz₂ (hF_inj (hSub ⟨z₁, hz₁, rfl⟩) (hSub ⟨z₂, hz₂, rfl⟩) hEq) }

/-- Lift a smooth embedded 3D tube `G : Euc 3 → Euc 3` on an open box around
`[1, 3/2] × ClosedD2` to a `Cdx25B2RegularAnnulus Euc4` via `s31c_merTube4D_of_3D`. -/
theorem cdx25B2_lift_3D_to_regularAnnulus
    (s_star : ℝ) {U_3 : Set (Euc 3)} {G : Euc 3 → Euc 3}
    (hU3_open : IsOpen U_3)
    (hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3)
    (hG_cd : ContDiffOn ℝ ∞ G U_3)
    (hG_bij : ∀ p ∈ U_3, Bijective (fderiv ℝ G p))
    (hG_inj : InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1})
    (hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    {lam : ℝ → ℝ} (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_bd : ∀ t : ℝ, 0 ≤ lam t ∧ lam t ≤ 1) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      ∀ z : Euc4,
        let u := (euc4ToEuc2Prod z).1
        let w := (euc4ToEuc2Prod z).2
        let g := G (WithLp.toLp 2 ![‖u‖, w 0, w 1])
        A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
          (g 2) • s31cCircleIso false s_star (lam ‖u‖) (‖u‖⁻¹ • u))) := by
  have h := s31c_merTube4D_of_3D false s_star (a := 1) (b := 3 / 2) one_pos (by norm_num)
    hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box hlam_cd hlam_bd
  dsimp only at h
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ := h
  refine ⟨{
    U := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩
      (fun z => (WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1] : Euc 3)) ⁻¹' U_3
    F := fun z =>
      let u := (euc4ToEuc2Prod z).1
      let g := G (WithLp.toLp 2 ![‖u‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1])
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
        (g 2) • s31cCircleIso false s_star (lam ‖u‖) (‖u‖⁻¹ • u)))
    hU := hU4_open
    hSub := hU4_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hΦ_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hΦ_bij z hz
    hinj := hΦ_inj }, fun _ => rfl⟩

/-- Helper: extract the `Euc 3` vector components from `WithLp.toLp 2 ![a, b, c]`. -/
lemma cdx25B2_euc3_mk_contDiff {f₀ f₁ f₂ : Euc 3 → ℝ}
    (h0 : ContDiff ℝ ∞ f₀) (h1 : ContDiff ℝ ∞ f₁) (h2 : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun p : Euc 3 => (WithLp.toLp 2 ![f₀ p, f₁ p, f₂ p] : Euc 3)) := by
  have hEq : (fun p : Euc 3 => (WithLp.toLp 2 ![f₀ p, f₁ p, f₂ p] : Euc 3)) =
      fun p => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => match i with | ⟨0, _⟩ => f₀ p | ⟨1, _⟩ => f₁ p | ⟨2, _⟩ => f₂ p) := by
    funext p; ext i; fin_cases i <;> rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma cdx25B2_euc3_bij_of_inj {L : Euc 3 →L[ℝ] Euc 3} (hinj : Injective L) : Bijective L :=
  ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Primitive 1**: Straight `-α` tube with smooth `ψ` shift and constant normal radius `r₀ ± δ_w`. -/
theorem cdx25B2_horiz_tube4D
    {α_start α_end ψ_start ψ_end r₀ δ_w sgn_r : ℝ}
    (hα : α_end < α_start) (hδ : 0 < δ_w) (hsgn : |sgn_r| = 1)
    (hα_lo : -(1 / 2 : ℝ) < α_end) (hα_hi : α_start < Real.pi)
    (hψ_bd : max |ψ_start| |ψ_end| + δ_w < 1 / 2)
    (hr_lo : 1 / 2 < r₀ - δ_w) (hr_hi : r₀ + δ_w < 2) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_start, ψ_start + δ_w * q.1.2.1 0],
           (r₀ + sgn_r * δ_w * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_end, ψ_end + δ_w * q.1.2.1 0],
           (r₀ + sgn_r * δ_w * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        α_end ≤ α ∧ α ≤ α_start ∧
        (z ∈ cdx25B_openAnnulus → α_end < α) ∧
        min ψ_start ψ_end - δ_w ≤ ψ ∧ ψ ≤ max ψ_start ψ_end + δ_w ∧
        r₀ - δ_w ≤ ‖v‖ ∧ ‖v‖ ≤ r₀ + δ_w ∧
        A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![α_start - (α_start - α_end) * (2 * (p 0 - 1)),
      ψ_start + (ψ_end - ψ_start) * Real.smoothTransition (2 * (p 0 - 1)) + δ_w * p 1,
      r₀ + sgn_r * δ_w * p 2]
  let U_3 : Set (Euc 3) := {p : Euc 3 | -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hG_cd : ContDiff ℝ ∞ G :=
    cdx25B2_euc3_mk_contDiff
      (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul (hp0.sub contDiff_const))))
      ((contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (hp0.sub contDiff_const))))).add (contDiff_const.mul hp1))
      (contDiff_const.add (contDiff_const.mul hp2))
  have hU3_open : IsOpen U_3 := by
    have hg0 : Continuous (fun p => (G p) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cd.continuous
    have hg1 : Continuous (fun p => (G p) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cd.continuous
    have hg2 : Continuous (fun p => (G p) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cd.continuous
    exact (isOpen_lt continuous_const hg0).inter
      ((isOpen_lt hg0 continuous_const).inter
        ((isOpen_lt hg1.abs continuous_const).inter
          ((isOpen_lt continuous_const hg2).inter (isOpen_lt hg2 continuous_const))))
  have hG_box_eval : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      α_end ≤ (G p) 0 ∧ (G p) 0 ≤ α_start ∧
      min ψ_start ψ_end - δ_w ≤ (G p) 1 ∧ (G p) 1 ≤ max ψ_start ψ_end + δ_w ∧
      r₀ - δ_w ≤ (G p) 2 ∧ (G p) 2 ≤ r₀ + δ_w := fun p h0a h0b h12 => by
    have h1 : |p 1| ≤ 1 := by nlinarith [sq_abs (p 1), sq_nonneg (p 2), abs_nonneg (p 1)]
    have h2 : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2)]
    have hst0 := Real.smoothTransition.nonneg (2 * (p 0 - 1))
    have hst1 := Real.smoothTransition.le_one (2 * (p 0 - 1))
    have hψ_mid_lo : min ψ_start ψ_end ≤ ψ_start + (ψ_end - ψ_start) * Real.smoothTransition (2 * (p 0 - 1)) := by
      rcases le_total ψ_start ψ_end with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hψ_mid_hi : ψ_start + (ψ_end - ψ_start) * Real.smoothTransition (2 * (p 0 - 1)) ≤ max ψ_start ψ_end := by
      rcases le_total ψ_start ψ_end with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hsgn_p2 : |sgn_r * δ_w * p 2| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change α_end ≤ α_start - (α_start - α_end) * (2 * (p 0 - 1)); nlinarith
    · change α_start - (α_start - α_end) * (2 * (p 0 - 1)) ≤ α_start; nlinarith
    · change min ψ_start ψ_end - δ_w ≤ _ + δ_w * p 1; nlinarith [(abs_le.mp h1).1]
    · change _ + δ_w * p 1 ≤ max ψ_start ψ_end + δ_w; nlinarith [(abs_le.mp h1).2]
    · change r₀ - δ_w ≤ r₀ + sgn_r * δ_w * p 2; linarith [(abs_le.mp hsgn_p2).1]
    · change r₀ + sgn_r * δ_w * p 2 ≤ r₀ + δ_w; linarith [(abs_le.mp hsgn_p2).2]
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    rintro p ⟨h0a, h0b, h12⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG_box_eval p h0a h0b h12
    have hmin_ge : -max |ψ_start| |ψ_end| ≤ min ψ_start ψ_end :=
      le_min (by linarith [neg_abs_le ψ_start, le_max_left |ψ_start| |ψ_end|])
        (by linarith [neg_abs_le ψ_end, le_max_right |ψ_start| |ψ_end|])
    have hmax_le : max ψ_start ψ_end ≤ max |ψ_start| |ψ_end| :=
      max_le ((le_abs_self ψ_start).trans (le_max_left _ _))
        ((le_abs_self ψ_end).trans (le_max_right _ _))
    have hψabs : |(G p) 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith, hψabs, by linarith, by linarith⟩
  have hG_bij : ∀ p ∈ U_3, Bijective (fderiv ℝ G p) := fun p _ => by
    refine cdx25B2_euc3_bij_of_inj ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
    have hγ : HasDerivAt (fun t : ℝ => G (p + t • v)) 0 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
        simpa using (hG_cd.differentiable (by simp) p).hasFDerivAt
      have h2 := h1.comp_hasDerivAt 0 hline
      rwa [hv] at h2
    have hv0 : v 0 = 0 := by
      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => α_start - (α_start - α_end) * (2 * ((p 0 + t * v 0) - 1)))
          (-(2 * (α_start - α_end)) * v 0) 0 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (((((h0d.sub_const 1).const_mul 2).const_mul (α_start - α_end)).const_sub α_start).congr_deriv (by ring))
      have hb : HasDerivAt (fun t : ℝ => α_start - (α_start - α_end) * (2 * ((p 0 + t * v 0) - 1))) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G])
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left (by linarith)
    have hv1 : v 1 = 0 := by
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => ψ_start + (ψ_end - ψ_start) * Real.smoothTransition (2 * (p 0 - 1)) +
          δ_w * (p 1 + t * v 1)) (δ_w * v 1) 0 := (h1d.const_mul δ_w).const_add _
      have hb : HasDerivAt (fun t : ℝ => ψ_start + (ψ_end - ψ_start) * Real.smoothTransition (2 * (p 0 - 1)) +
          δ_w * (p 1 + t * v 1)) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G, hv0])
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left hδ.ne'
    have hv2 : v 2 = 0 := by
      have h2d : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => r₀ + sgn_r * δ_w * (p 2 + t * v 2)) (sgn_r * δ_w * v 2) 0 :=
        (h2d.const_mul (sgn_r * δ_w)).const_add r₀
      have hb : HasDerivAt (fun t : ℝ => r₀ + sgn_r * δ_w * (p 2 + t * v 2)) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G])
      have hne : sgn_r * δ_w ≠ 0 := mul_ne_zero (fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn) hδ.ne'
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left hne
    ext i; fin_cases i <;> assumption
  have hG_inj : InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p _ q _ hEq
    have h0 : (G p) 0 = (G q) 0 := congrArg (fun x : Euc 3 => x 0) hEq
    have h1 : (G p) 1 = (G q) 1 := congrArg (fun x : Euc 3 => x 1) hEq
    have h2 : (G p) 2 = (G q) 2 := congrArg (fun x : Euc 3 => x 2) hEq
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hp0_eq : p 0 = q 0 := by nlinarith
    rw [hp0_eq] at h1
    have hp1_eq : p 1 = q 1 := by nlinarith
    have hsgn_ne : sgn_r ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn
    have hp2_eq : p 2 = q 2 := mul_left_cancel₀ (mul_ne_zero hsgn_ne hδ.ne') (by linarith)
    ext i; fin_cases i <;> assumption
  obtain ⟨A, hAF⟩ := cdx25B2_lift_3D_to_regularAnnulus 0 hU3_open hU3_sub hG_cd.contDiffOn
    hG_bij hG_inj (fun _ hp => hp) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 q.1)).2 = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    simp only [h1, h2, hnq, inv_one, one_smul, s31cCircleIso_zero, G, sub_self, mul_zero,
      Real.smoothTransition.zero_of_nonpos le_rfl, add_zero, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1 = (3 / 2 : ℝ) • q.1.1.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 = q.1.2.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hun : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [smul_smul]; norm_num
    simp only [h1, h2, hnq, hun, s31cCircleIso_zero, G,
      show (2 : ℝ) * (3 / 2 - 1) = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl,
      mul_one, sub_sub_cancel, add_sub_cancel,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · intro z hz
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let p : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hp12 : (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hle : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hz.2.2, norm_nonneg w]
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; linarith
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hG_box_eval p hz.1 hz.2.1 hp12
    have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])), inv_mul_cancel₀ (by linarith [hz.1])]
    let v := (G p) 2 • (‖u‖⁻¹ • u)
    have hvn : ‖v‖ = (G p) 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_lo, hb5]), hθ, mul_one]
    refine ⟨(G p) 0, (G p) 1, v, hb1, hb2, fun ho => ?_, hb3, hb4, hvn ▸ hb5, hvn ▸ hb6, ?_⟩
    · have hlt2 : ‖u‖ < 3 / 2 := ho.2.1
      change α_end < α_start - (α_start - α_end) * (2 * (‖u‖ - 1))
      nlinarith
    · rw [hAF]; simp only [s31cCircleIso_zero, v, p, u, w]

/-- **Primitive 2**: Straight `+r` vertical tube with width transition `δ_1 → δ_2` and optional
`s31cCircleIso` circle isotopy (`lam : 0 → 1` when `doIso = true`). -/
theorem cdx25B2_vert_tube4D
    (s_star : ℝ) (doIso : Bool)
    {α₀ ψ₀ r_start r_end δ_1 δ_2 sgn_α : ℝ}
    (hr : r_start < r_end) (hδ1 : 0 < δ_1) (hδ2 : 0 < δ_2) (hsgn : |sgn_α| = 1)
    (hα_lo : -(1 / 2 : ℝ) < α₀ - max δ_1 δ_2) (hα_hi : α₀ + max δ_1 δ_2 < Real.pi)
    (hψ_bd : |ψ₀| + max δ_1 δ_2 < 1 / 2)
    (hr_lo : 1 / 2 < r_start) (hr_hi : r_end < 2) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀ + sgn_α * δ_1 * q.1.2.1 1, ψ₀ + δ_1 * q.1.2.1 0],
           r_start • q.1.1.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α₀ + sgn_α * δ_2 * q.1.2.1 1, ψ₀ + δ_2 * q.1.2.1 0],
           r_end • (if doIso then rotAngle2D s_star (s2bPinch2D q.1.1.1) else q.1.1.1)))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        |α - α₀| ≤ max δ_1 δ_2 ∧ |ψ - ψ₀| ≤ max δ_1 δ_2 ∧
        r_start ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
        (z ∈ cdx25B_openAnnulus → ‖v‖ < r_end) ∧
        A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
  let δt : ℝ → ℝ := fun t => δ_1 + (δ_2 - δ_1) * Real.smoothTransition (2 * (t - 1))
  have hδt_pos (t : ℝ) : 0 < δt t := by
    dsimp [δt]
    have h0 := Real.smoothTransition.nonneg (2 * (t - 1))
    have h1 := Real.smoothTransition.le_one (2 * (t - 1))
    rcases le_total δ_1 δ_2 with h | h <;> nlinarith
  have hδt_le (t : ℝ) : δt t ≤ max δ_1 δ_2 := by
    dsimp [δt]
    have h0 := Real.smoothTransition.nonneg (2 * (t - 1))
    have h1 := Real.smoothTransition.le_one (2 * (t - 1))
    rcases le_total δ_1 δ_2 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![α₀ + sgn_α * δt (p 0) * p 2, ψ₀ + δt (p 0) * p 1,
      r_start + (r_end - r_start) * (2 * (p 0 - 1))]
  let U_3 : Set (Euc 3) := {p : Euc 3 | -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hδt_cd : ContDiff ℝ ∞ (fun p : Euc 3 => δt (p 0)) :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (hp0.sub contDiff_const))))
  have hG_cd : ContDiff ℝ ∞ G :=
    cdx25B2_euc3_mk_contDiff
      (contDiff_const.add ((contDiff_const.mul hδt_cd).mul hp2))
      (contDiff_const.add (hδt_cd.mul hp1))
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul (hp0.sub contDiff_const))))
  have hU3_open : IsOpen U_3 := by
    have hg0 : Continuous (fun p => (G p) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cd.continuous
    have hg1 : Continuous (fun p => (G p) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cd.continuous
    have hg2 : Continuous (fun p => (G p) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cd.continuous
    exact (isOpen_lt continuous_const hg0).inter
      ((isOpen_lt hg0 continuous_const).inter
        ((isOpen_lt hg1.abs continuous_const).inter
          ((isOpen_lt continuous_const hg2).inter (isOpen_lt hg2 continuous_const))))
  have hG_box_eval : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      |(G p) 0 - α₀| ≤ max δ_1 δ_2 ∧ |(G p) 1 - ψ₀| ≤ max δ_1 δ_2 ∧
      r_start ≤ (G p) 2 ∧ (G p) 2 ≤ r_end := fun p h0a h0b h12 => by
    have h1 : |p 1| ≤ 1 := by nlinarith [sq_abs (p 1), sq_nonneg (p 2), abs_nonneg (p 1)]
    have h2 : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |α₀ + sgn_α * δt (p 0) * p 2 - α₀| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (hδt_pos _)]
      exact (mul_le_of_le_one_right (hδt_pos _).le h2).trans (hδt_le _)
    · change |ψ₀ + δt (p 0) * p 1 - ψ₀| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (hδt_pos _)]
      exact (mul_le_of_le_one_right (hδt_pos _).le h1).trans (hδt_le _)
    · change r_start ≤ r_start + (r_end - r_start) * (2 * (p 0 - 1)); nlinarith
    · change r_start + (r_end - r_start) * (2 * (p 0 - 1)) ≤ r_end; nlinarith
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    rintro p ⟨h0a, h0b, h12⟩
    obtain ⟨h1, h2, h3, h4⟩ := hG_box_eval p h0a h0b h12
    have hψabs : |(G p) 1| < 1 / 2 := by
      have ht := abs_add_le ((G p) 1 - ψ₀) ψ₀; rw [sub_add_cancel] at ht; linarith
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2], hψabs, by linarith, by linarith⟩
  have hG_bij : ∀ p ∈ U_3, Bijective (fderiv ℝ G p) := fun p _ => by
    refine cdx25B2_euc3_bij_of_inj ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
    have hγ : HasDerivAt (fun t : ℝ => G (p + t • v)) 0 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
        simpa using (hG_cd.differentiable (by simp) p).hasFDerivAt
      have h2 := h1.comp_hasDerivAt 0 hline; rwa [hv] at h2
    have hv0 : v 0 = 0 := by
      have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => r_start + (r_end - r_start) * (2 * ((p 0 + t * v 0) - 1)))
          ((2 * (r_end - r_start)) * v 0) 0 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (((((h0d.sub_const 1).const_mul 2).const_mul (r_end - r_start)).const_add r_start).congr_deriv (by ring))
      have hb : HasDerivAt (fun t : ℝ => r_start + (r_end - r_start) * (2 * ((p 0 + t * v 0) - 1))) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G])
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left (by linarith)
    have hv1 : v 1 = 0 := by
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => ψ₀ + δt (p 0) * (p 1 + t * v 1)) (δt (p 0) * v 1) 0 :=
        (h1d.const_mul (δt (p 0))).const_add ψ₀
      have hb : HasDerivAt (fun t : ℝ => ψ₀ + δt (p 0) * (p 1 + t * v 1)) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G, hv0])
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left (hδt_pos _).ne'
    have hv2 : v 2 = 0 := by
      have h2d : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).congr_deriv (one_mul _)
      have ha : HasDerivAt (fun t : ℝ => α₀ + sgn_α * δt (p 0) * (p 2 + t * v 2)) (sgn_α * δt (p 0) * v 2) 0 :=
        (h2d.const_mul (sgn_α * δt (p 0))).const_add α₀
      have hb : HasDerivAt (fun t : ℝ => α₀ + sgn_α * δt (p 0) * (p 2 + t * v 2)) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G, hv0])
      have hne : sgn_α * δt (p 0) ≠ 0 :=
        mul_ne_zero (fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn) (hδt_pos _).ne'
      exact (mul_eq_zero.mp (ha.unique hb)).resolve_left hne
    ext i; fin_cases i <;> assumption
  have hG_inj : InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p _ q _ hEq
    have h0 : (G p) 0 = (G q) 0 := congrArg (fun x : Euc 3 => x 0) hEq
    have h1 : (G p) 1 = (G q) 1 := congrArg (fun x : Euc 3 => x 1) hEq
    have h2 : (G p) 2 = (G q) 2 := congrArg (fun x : Euc 3 => x 2) hEq
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hp0_eq : p 0 = q 0 := by nlinarith
    rw [hp0_eq] at h0 h1
    have hp1_eq : p 1 = q 1 := mul_left_cancel₀ (hδt_pos _).ne' (by linarith)
    have hsgn_ne : sgn_α ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn
    have hp2_eq : p 2 = q 2 := mul_left_cancel₀ (mul_ne_zero hsgn_ne (hδt_pos _).ne') (by linarith)
    ext i; fin_cases i <;> assumption
  let lam : ℝ → ℝ := if doIso then fun t => Real.smoothTransition (4 * (t - 1) - 1) else fun _ => 0
  have hlam_cd : ContDiff ℝ ∞ lam := by
    dsimp [lam]; split_ifs
    · exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)
    · exact contDiff_const
  have hlam_bd (t : ℝ) : 0 ≤ lam t ∧ lam t ≤ 1 := by
    dsimp [lam]; split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hlam1 : lam 1 = 0 := by
    dsimp [lam]; split_ifs
    · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    · rfl
  have hlam32 : lam (3 / 2) = if doIso then 1 else 0 := by
    dsimp [lam]; split_ifs
    · exact Real.smoothTransition.one_of_one_le (by norm_num)
    · rfl
  obtain ⟨A, hAF⟩ := cdx25B2_lift_3D_to_regularAnnulus s_star hU3_open hU3_sub hG_cd.contDiffOn
    hG_bij hG_inj (fun _ hp => hp) hlam_cd hlam_bd
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 q.1)).2 = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    simp only [h1, h2, hnq, inv_one, one_smul, hlam1, s31cCircleIso_zero, G, δt, sub_self, mul_zero,
      Real.smoothTransition.zero_of_nonpos le_rfl, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1 = (3 / 2 : ℝ) • q.1.1.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 = q.1.2.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hun : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [smul_smul]; norm_num
    simp only [h1, h2, hnq, hun, hlam32, G, δt,
      show (2 : ℝ) * (3 / 2 - 1) = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl,
      mul_one, add_sub_cancel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases doIso
    · simp [s31cCircleIso_zero]
    · simp [s31cCircleIso_one]
  · intro z hz
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let p : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hp12 : (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hle : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hz.2.2, norm_nonneg w]
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; linarith
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hG_box_eval p hz.1 hz.2.1 hp12
    have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])), inv_mul_cancel₀ (by linarith [hz.1])]
    let v := (G p) 2 • s31cCircleIso false s_star (lam ‖u‖) (‖u‖⁻¹ • u)
    have hvn : ‖v‖ = (G p) 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_lo, hb3]), s31cCircleIso_norm, hθ, mul_one]
    refine ⟨(G p) 0, (G p) 1, v, hb1, hb2, hvn ▸ hb3, hvn ▸ hb4, fun ho => ?_, ?_⟩
    · rw [hvn]
      have hlt2 : ‖u‖ < 3 / 2 := ho.2.1
      change r_start + (r_end - r_start) * (2 * (‖u‖ - 1)) < r_end
      nlinarith
    · rw [hAF]


#print axioms cdx25B2_postcomp_regular
#print axioms cdx25B2_lift_3D_to_regularAnnulus
#print axioms cdx25B2_horiz_tube4D
#print axioms cdx25B2_vert_tube4D

end Poincare4DModern.Core
