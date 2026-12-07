import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_03_CaseB4DLoopObstruction4D
import Poincare4DModern.DiffTop.InvarianceOfDomain4D

/-!
Three-variable crossing principle for an arbitrary continuously lifted
two-angle sweep and a radial-profile barrier. The longitude need not
be a graph or monotone in either parameter. The whole-plane lifting
and winding bounds are explicit hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def global35Clamp (x : ℝ) : ℝ := max (-(1/2 : ℝ)) (min (1/2) x)

private lemma global35Clamp_lo (x : ℝ) : -(1/2 : ℝ) ≤ global35Clamp x :=
  le_max_left _ _

private lemma global35Clamp_hi (x : ℝ) : global35Clamp x ≤ 1/2 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma global35Clamp_eq {x : ℝ} (h₁ : -(1/2 : ℝ) ≤ x) (h₂ : x ≤ 1/2) :
    global35Clamp x = x := by
  unfold global35Clamp
  rw [min_eq_right h₂, max_eq_right h₁]

private lemma global35Clamp_cont : Continuous global35Clamp :=
  continuous_const.max (continuous_const.min continuous_id)

def cdxUltra25Global35Box : Set (Euc 3) :=
  {x | ∀ i : Fin 3, -(1/2 : ℝ) ≤ x i ∧ x i ≤ 1/2}

private def global35Proj (x : Euc 3) : Euc 3 :=
  WithLp.toLp 2 (fun i => global35Clamp (x i))

private lemma global35Proj_mem (x : Euc 3) : global35Proj x ∈ cdxUltra25Global35Box :=
  fun i => ⟨global35Clamp_lo _, global35Clamp_hi _⟩

private lemma global35Proj_eq {x : Euc 3} (hx : x ∈ cdxUltra25Global35Box) :
    global35Proj x = x := by
  ext i
  exact global35Clamp_eq (hx i).1 (hx i).2

private lemma global35Proj_cont : Continuous global35Proj :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => global35Clamp_cont.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

private lemma global35Box_subset_ball : cdxUltra25Global35Box ⊆ closedBall (0 : Euc 3) 1 := by
  intro x hx
  have hsq (i : Fin 3) : (x i)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x i), abs_le.mpr (hx i)]
  rw [mem_closedBall_zero_iff]
  have hn : ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  nlinarith [norm_nonneg x, hsq 0, hsq 1, hsq 2]

private lemma global35Clamp_fixed_zero {x a : ℝ}
    (hx : global35Clamp (x-a) = x)
    (hlo : x = -(1/2 : ℝ) → a ≤ 0)
    (hhi : x = 1/2 → 0 ≤ a) : a = 0 := by
  have hx0 := global35Clamp_lo (x-a)
  have hx1 := global35Clamp_hi (x-a)
  rw [hx] at hx0 hx1
  by_cases hlow : x = -(1/2 : ℝ)
  · have ha := hlo hlow
    by_contra! hn
    have hapos : a < 0 := lt_of_le_of_ne ha hn
    have h1 : -(1/2 : ℝ) < min (1/2) (x-a) := lt_min (by norm_num) (by linarith)
    have h2 : -(1/2 : ℝ) < global35Clamp (x-a) := h1.trans_le (le_max_right _ _)
    linarith
  · by_cases hhigh : x = 1/2
    · have ha := hhi hhigh
      by_contra! hn
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
      have h1 : min (1/2) (x-a) < (1/2 : ℝ) :=
        (min_le_right _ _).trans_lt (by linarith)
      have h2 : global35Clamp (x-a) < 1/2 := max_lt_iff.mpr ⟨by norm_num,h1⟩
      linarith
    · have hxlo : -(1/2 : ℝ) < x := lt_of_le_of_ne hx0 (Ne.symm hlow)
      have hxhi : x < 1/2 := lt_of_le_of_ne hx1 hhigh
      have hrawlo : -(1/2 : ℝ) < x-a := by
        by_contra! h
        unfold global35Clamp at hx
        rw [min_eq_right (by linarith), max_eq_left h] at hx
        linarith
      have hrawhi : x-a < 1/2 := by
        by_contra! h
        unfold global35Clamp at hx
        rw [min_eq_left h, max_eq_right (by norm_num)] at hx
        linarith
      rw [global35Clamp_eq hrawlo.le hrawhi.le] at hx
      linarith

/-- Three-dimensional Poincare--Miranda with all six face signs. -/
theorem cdxUltra25_global35_box_simultaneous_zero
    (f : Euc 3 → Euc 3)
    (hf : ContinuousOn f cdxUltra25Global35Box)
    (hlo : ∀ x ∈ cdxUltra25Global35Box, ∀ i : Fin 3, x i = -(1/2 : ℝ) → f x i ≤ 0)
    (hhi : ∀ x ∈ cdxUltra25Global35Box, ∀ i : Fin 3, x i = 1/2 → 0 ≤ f x i) :
    ∃ x ∈ cdxUltra25Global35Box, f x = 0 := by
  let D : Set (Euc 3) := closedBall 0 1
  let F : Euc 3 → Euc 3 := fun x => global35Proj (global35Proj x - f (global35Proj x))
  have hF_box : ∀ x, F x ∈ cdxUltra25Global35Box := fun _ => global35Proj_mem _
  have hF_maps : MapsTo F D D := fun x _ => global35Box_subset_ball (hF_box x)
  have hfc : ContinuousOn (fun x => f (global35Proj x)) D :=
    hf.comp global35Proj_cont.continuousOn (fun _ _ => global35Proj_mem _)
  have hFc : ContinuousOn F D :=
    global35Proj_cont.comp_continuousOn (global35Proj_cont.continuousOn.sub hfc)
  obtain ⟨x,hx⟩ := brouwer_fixed_point_closedBall
    (hF_maps.restrict F D D) (ContinuousOn.mapsToRestrict hFc hF_maps)
  have hxval : F x.1 = x.1 := congrArg Subtype.val hx
  have hxbox : x.1 ∈ cdxUltra25Global35Box := hxval ▸ hF_box x.1
  have hP := global35Proj_eq hxbox
  have heq : global35Proj (x.1 - f x.1) = x.1 := by simpa only [F,hP] using hxval
  refine ⟨x.1,hxbox,?_⟩
  ext i
  exact global35Clamp_fixed_zero (congrArg (fun y : Euc 3 => y i) heq)
    (hlo _ hxbox i) (hhi _ hxbox i)

/-- Barrier intersection for general two-parameter lifted sweeps.
The radial profile is arbitrary; the two lifted angles have bounded
deviations from the two respective parameter coordinates. A continuous
curve beginning at the profile center and ending beyond the profile
norm bound must be reached at the prescribed first angle. -/
theorem cdxUltra25_global35_sweep_hits_barrier
    (a b : Euc 2 → ℝ) (p : Euc 2 → Euc 2)
    (c : Euc 2) (θ E R S : ℝ)
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (_hE : 0 ≤ E) (hS : 0 < S)
    (ha_err : ∀ x, |a x - x 0| ≤ E)
    (hb_err : ∀ x, |b x - x 1| ≤ E)
    (hp_rad : ∀ x, p x-c = ‖p x-c‖ • outCorUnitVec (b x))
    (hp_bound : ∀ x, ‖p x-c‖ ≤ R)
    (C : ℝ → Euc 2) (β : ℝ → ℝ)
    (hC : ContinuousOn C (Icc 0 S)) (hβ : ContinuousOn β (Icc 0 S))
    (hC0 : C 0 = c) (hCS : R ≤ ‖C S-c‖)
    (hC_rad : ∀ s ∈ Icc 0 S, C s-c = ‖C s-c‖ • outCorUnitVec (β s))
    (B : ℝ) (hB : ∀ s ∈ Icc 0 S, |β s| ≤ B) :
    ∃ x : Euc 2, ∃ s ∈ Icc 0 S, a x = θ ∧ p x = C s := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl,hS.le⟩)
  let L := 2 * (E + |θ| + B + 1)
  let T : Euc 3 → Euc 2 := fun x => WithLp.toLp 2 ![L*x 0,L*x 1]
  let par : Euc 3 → ℝ := fun x => S*(x 2+1/2)
  have hT : Continuous T := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hpar : Continuous par := continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)
  have hpar_mem : MapsTo par cdxUltra25Global35Box (Icc 0 S) := by
    intro x hx
    have hx2 := hx (2 : Fin 3)
    refine ⟨mul_nonneg hS.le (by linarith [hx2.1]),?_⟩
    exact mul_le_of_le_one_right hS.le (by linarith [hx2.2])
  let f : Euc 3 → Euc 3 := fun x =>
    WithLp.toLp 2 ![a (T x)-θ, b (T x)-β (par x), ‖C (par x)-c‖-‖p (T x)-c‖]
  have hf : ContinuousOn f cdxUltra25Global35Box := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((ha.comp hT).sub continuous_const).continuousOn
    · exact (hb.comp hT).continuousOn.sub (hβ.comp hpar.continuousOn hpar_mem)
    · exact (((hC.comp hpar.continuousOn hpar_mem).sub continuousOn_const).norm).sub
        (((hp.comp hT).sub continuous_const).norm.continuousOn)
  have hlo : ∀ x ∈ cdxUltra25Global35Box, ∀ i : Fin 3, x i = -(1/2:ℝ) → f x i ≤ 0 := by
    intro x hx i hi
    fin_cases i
    · change a (T x)-θ ≤ 0
      have ha' := (abs_le.mp (ha_err (T x))).2
      change a (T x)-L*x 0 ≤ E at ha'
      change x 0 = -(1/2:ℝ) at hi
      rw [hi] at ha'
      dsimp only [L] at ha'
      linarith [neg_abs_le θ]
    · change b (T x)-β (par x) ≤ 0
      have hb' := (abs_le.mp (hb_err (T x))).2
      change b (T x)-L*x 1 ≤ E at hb'
      change x 1 = -(1/2:ℝ) at hi
      rw [hi] at hb'
      dsimp only [L] at hb'
      linarith [(abs_le.mp (hB _ (hpar_mem hx))).1, abs_nonneg θ]
    · change ‖C (par x)-c‖-‖p (T x)-c‖ ≤ 0
      change x 2 = -(1/2:ℝ) at hi
      have h0 : par x = 0 := by unfold par; rw [hi]; ring
      rw [h0,hC0,sub_self,norm_zero]
      linarith [norm_nonneg (p (T x)-c)]
  have hhi : ∀ x ∈ cdxUltra25Global35Box, ∀ i : Fin 3, x i = 1/2 → 0 ≤ f x i := by
    intro x hx i hi
    fin_cases i
    · change 0 ≤ a (T x)-θ
      have ha' := (abs_le.mp (ha_err (T x))).1
      change -E ≤ a (T x)-L*x 0 at ha'
      change x 0 = (1/2:ℝ) at hi
      rw [hi] at ha'
      dsimp only [L] at ha'
      linarith [le_abs_self θ]
    · change 0 ≤ b (T x)-β (par x)
      have hb' := (abs_le.mp (hb_err (T x))).1
      change -E ≤ b (T x)-L*x 1 at hb'
      change x 1 = (1/2:ℝ) at hi
      rw [hi] at hb'
      dsimp only [L] at hb'
      linarith [(abs_le.mp (hB _ (hpar_mem hx))).2,abs_nonneg θ]
    · change 0 ≤ ‖C (par x)-c‖-‖p (T x)-c‖
      change x 2 = (1/2:ℝ) at hi
      have h1 : par x = S := by unfold par; rw [hi]; ring
      rw [h1]
      linarith [hp_bound (T x)]
  obtain ⟨x,hx,hfx⟩ := cdxUltra25_global35_box_simultaneous_zero f hf hlo hhi
  have ha₀ : a (T x)-θ = 0 := congrArg (fun v : Euc 3 => v 0) hfx
  have hb₀ : b (T x)-β (par x) = 0 := congrArg (fun v : Euc 3 => v 1) hfx
  have hr₀ : ‖C (par x)-c‖-‖p (T x)-c‖ = 0 := congrArg (fun v : Euc 3 => v 2) hfx
  refine ⟨T x,par x,hpar_mem hx,sub_eq_zero.mp ha₀,?_⟩
  have heq : p (T x)-c = C (par x)-c := by
    rw [hp_rad, hC_rad _ (hpar_mem hx), sub_eq_zero.mp hb₀, sub_eq_zero.mp hr₀]
  exact sub_left_inj.mp heq


private lemma global35_barrier_cont (α : ℝ) {S : ℝ} (hS : 4 ≤ S) :
    ContinuousOn (outCorBarrierCurve α) (Icc 0 S) := by
  have h4 : ContinuousOn (outCorBarrierCurve α) (Icc 4 S) := by
    have hv : Continuous (fun s : ℝ => (WithLp.toLp 2 ![63 / 64, -(s - 3)] : Euc 2)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact (continuous_id.sub continuous_const).neg)
    refine hv.continuousOn.congr fun s hs => ?_
    unfold outCorBarrierCurve
    split_ifs <;> first | rfl | linarith [hs.1]
  have hcov : Icc (0 : ℝ) S = Icc 0 4 ∪ Icc 4 S := by
    ext s
    constructor
    · intro h
      rcases le_total s 4 with h' | h'
      · exact Or.inl ⟨h.1,h'⟩
      · exact Or.inr ⟨h',h.2⟩
    · rintro (h | h)
      · exact ⟨h.1,h.2.trans hS⟩
      · exact ⟨by linarith [h.1],h.2⟩
  rw [hcov]
  exact outCor_continuousOn_union_closed isClosed_Icc isClosed_Icc
    (outCor_continuousOn_barrierCurve α) h4

private lemma global35_barrier_diff_first_neg {α s : ℝ} (hα0 : 0 < α)
    (hα8 : α ≤ 1/8) (hs : 0 < s) :
    (outCorBarrierCurve α s - outCorT1Center α) 0 < 0 := by
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hsinα : 0 ≤ Real.sin α := (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])).le
  unfold outCorBarrierCurve
  split_ifs with h1 h2 h3
  · change (1 + (-s * Real.cos α + Real.sin α)/64) - (1+Real.sin α/64) < 0
    nlinarith [mul_pos hs hcosα]
  · let β := (2-s)*α
    have hβ0 : 0 ≤ β := mul_nonneg (by linarith) hα0.le
    have hβα : β ≤ α := by dsimp only [β]; nlinarith [le_of_not_ge h1]
    have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hsine : Real.sin β ≤ Real.sin α :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hβα
    change (1 + (-Real.cos β + Real.sin β)/64) - (1+Real.sin α/64) < 0
    linarith
  · change (63/64 : ℝ) - (1+Real.sin α/64) < 0
    linarith
  · change (63/64 : ℝ) - (1+Real.sin α/64) < 0
    linarith

private lemma global35_barrier_zero (α : ℝ) :
    outCorBarrierCurve α 0 = outCorT1Center α := by
  unfold outCorBarrierCurve outCorT1Center
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  ext i; fin_cases i <;> simp; ring

private lemma global35_barrier_early (α s : ℝ) (hs : s ≤ 1) :
    outCorBarrierCurve α s - outCorT1Center α =
      s • (outCorBarrierCurve α 1 - outCorT1Center α) := by
  unfold outCorBarrierCurve outCorT1Center
  rw [ite_eq_left hs, ite_eq_left (le_rfl : (1 : ℝ) ≤ 1)]
  ext i
  fin_cases i
  · change (1+(-s*Real.cos α+Real.sin α)/64)-(1+Real.sin α/64) =
      s*((1+(-1*Real.cos α+Real.sin α)/64)-(1+Real.sin α/64))
    ring
  · change (1+(-s*Real.cos α-Real.sin α)/64)-(1-Real.sin α/64) =
      s*((1+(-1*Real.cos α-Real.sin α)/64)-(1-Real.sin α/64))
    ring

private lemma global35_barrier_lift {α S : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 1/8)
    (hS : 4 ≤ S) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Icc 0 S) ∧
      ∀ s ∈ Icc 0 S, outCorBarrierCurve α s-outCorT1Center α =
        ‖outCorBarrierCurve α s-outCorT1Center α‖ • outCorUnitVec (β s) := by
  let D : ℝ → Euc 2 := fun s => outCorBarrierCurve α (max 1 s) - outCorT1Center α
  have hmax : Continuous (fun s : ℝ => max 1 s) := continuous_const.max continuous_id
  have hmax_mem : MapsTo (fun s : ℝ => max 1 s) (Icc 0 S) (Icc 0 S) := by
    intro s hs
    exact ⟨by linarith [le_max_left (1 : ℝ) s], max_le (by linarith) hs.2⟩
  have hDc : ContinuousOn D (Icc 0 S) :=
    ((global35_barrier_cont α hS).comp hmax.continuousOn hmax_mem).sub continuousOn_const
  have hD_ne (s : ℝ) (_hs : s ∈ Icc 0 S) : D s ≠ 0 := by
    have hn := global35_barrier_diff_first_neg hα0 hα8
      (show 0 < max (1 : ℝ) s from lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    intro he
    change D s 0 < 0 at hn
    rw [he] at hn
    simp at hn
  obtain ⟨β,hβ,hβeq⟩ := outCor_exists_angle_lift (by linarith : 0 ≤ S) hDc hD_ne
  refine ⟨β,hβ,?_⟩
  intro s hs
  by_cases hsl : s ≤ 1
  · have hde : D s = outCorBarrierCurve α 1 - outCorT1Center α := by unfold D; rw [max_eq_left hsl]
    have heq := global35_barrier_early α s hsl
    rw [← hde] at heq
    rw [heq, norm_smul, Real.norm_of_nonneg hs.1, hβeq s hs, smul_smul,
      norm_smul, Real.norm_of_nonneg (norm_nonneg _), outCorUnitVec_norm, mul_one]
  · have he : D s = outCorBarrierCurve α s - outCorT1Center α := by unfold D; rw [max_eq_right (le_of_not_ge hsl)]
    rw [← he]
    exact hβeq s hs

/-- Whole-plane two-angle winding forces a model barrier hit at the
fixed first-factor direction. Unlike the graph restriction, both angle
lifts may depend arbitrarily on both variables, subject to the winding
bounds. No torus-chart collar bound is required. -/
theorem cdxUltra25_global35_general_caseB_profile_hit
    {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 1/8)
    (F : Euc 2 → Euc4) (hF : Continuous F)
    (a b : Euc 2 → ℝ) (ha : Continuous a) (hb : Continuous b)
    (E R : ℝ) (hE : 0 ≤ E)
    (ha_err : ∀ x, |a x-x 0| ≤ E) (hb_err : ∀ x, |b x-x 1| ≤ E)
    (hfirst_pos : ∀ x, 0 < ‖euc4FstCLM (F x)‖)
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R) :
    ∃ x : Euc 2, ∃ s ∈ Icc 0 3,
      F x ∈ outCorHalfHyperplaneB ∧ outCorRadialProfile (F x) = outCorBarrierCurve α s := by
  let S := 4+R
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hS : 4 ≤ S := by unfold S; linarith
  have hS0 : 0 < S := by linarith
  obtain ⟨β,hβ,hβeq⟩ := global35_barrier_lift hα0 hα8 hS
  have hne : (Icc (0 : ℝ) S).Nonempty := ⟨0,le_rfl,hS0.le⟩
  obtain ⟨s_max,hmax,hmax_on⟩ := isCompact_Icc.exists_isMaxOn hne hβ.abs
  have hB : ∀ s ∈ Icc 0 S, |β s| ≤ |β s_max| := fun s hs => hmax_on hs
  have hend : R ≤ ‖outCorBarrierCurve α S-outCorT1Center α‖ := by
    have hn := PiLp.norm_apply_le (outCorBarrierCurve α S-outCorT1Center α) (1 : Fin 2)
    have hq : (outCorBarrierCurve α S-outCorT1Center α) 1 =
        -(S-3) - (1-Real.sin α/64) := by
      unfold outCorBarrierCurve outCorT1Center
      rw [ite_eq_right (by linarith : ¬ S ≤ 1),
        ite_eq_right (by linarith : ¬ S ≤ 2), ite_eq_right (by linarith : ¬ S ≤ 3)]
      rfl
    rw [Real.norm_eq_abs,hq] at hn
    have hn' := (neg_abs_le (-(S-3) - (1-Real.sin α/64)))
    dsimp only [S] at hn'
    linarith [Real.sin_le_one α]
  obtain ⟨x,s,hs,ha0,hp⟩ :=
    cdxUltra25_global35_sweep_hits_barrier a b (outCorRadialProfile ∘ F)
      (outCorT1Center α) (1/16) E R S ha hb
      (continuous_outCorRadialProfile.comp hF) hE hS0 ha_err hb_err hb_eq hR
      (outCorBarrierCurve α) β (global35_barrier_cont α hS) hβ
      (global35_barrier_zero α) hend hβeq (|β s_max|) hB
  have hs3 : s ≤ 3 := by
    by_contra! hh
    have h1 : (outCorBarrierCurve α s) 1 = -(s-3) := by
      unfold outCorBarrierCurve
      rw [ite_eq_right (by linarith : ¬ s ≤ 1),
        ite_eq_right (by linarith : ¬ s ≤ 2), ite_eq_right (not_le.mpr hh)]
      rfl
    have heq := congrArg (fun u : Euc 2 => u 1) hp
    change ‖euc4SndCLM (F x)‖ = (outCorBarrierCurve α s) 1 at heq
    rw [h1] at heq
    linarith [norm_nonneg (euc4SndCLM (F x))]
  refine ⟨x,s,⟨hs.1,hs3⟩,?_,hp⟩
  refine ⟨‖euc4FstCLM (F x)‖, hfirst_pos x, ?_⟩
  exact (ha_eq x).trans (by rw [ha0])

section FrozenSweep
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- A winding-preserving Case-B sweep with arbitrary two-angle mixing
and an arbitrary 4D radial profile must meet one of the literal fixed
obstacles if its second-factor radius stays above the slab threshold. -/
theorem cdxUltra25_global35_general_caseB_hits_fixedObstacles
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (F : Euc 2 → Euc4) (hF : Continuous F)
    (a b : Euc 2 → ℝ) (ha : Continuous a) (hb : Continuous b)
    (E R : ℝ) (hE : 0 ≤ E)
    (ha_err : ∀ x, |a x-x 0| ≤ E) (hb_err : ∀ x, |b x-x 1| ≤ E)
    (hfirst_pos : ∀ x, 0 < ‖euc4FstCLM (F x)‖)
    (hsecond : ∀ x, (63/128 : ℝ) < ‖euc4SndCLM (F x)‖)
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R) :
    ∃ x : Euc 2, (Qv.Q.cornerChart m).chart.scaledEmbed (F x) ∈
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hα200,_,_,_⟩ := hKd
  obtain ⟨x,s,hs,hH,hp⟩ := cdxUltra25_global35_general_caseB_profile_hit
    hα0 (by linarith) F hF a b ha hb E R hE ha_err hb_err hfirst_pos ha_eq hb_eq hR
  have hs25 : s ≤ 5/2 := by
    by_contra! hh
    have h1 : (outCorBarrierCurve α s) 1 = (3-s)*(63/64) := by
      unfold outCorBarrierCurve
      rw [ite_eq_right (by linarith : ¬ s ≤ 1),
        ite_eq_right (by linarith : ¬ s ≤ 2), ite_eq_left hs.2]
      rfl
    have heq := congrArg (fun u : Euc 2 => u 1) hp
    change ‖euc4SndCLM (F x)‖ = (outCorBarrierCurve α s) 1 at heq
    rw [h1] at heq
    linarith [hsecond x]
  refine ⟨x,?_⟩
  by_cases h1 : s ≤ 1
  · exact Or.inl (Or.inl (outCor_Hplus_T1_mem Qv hLift S1 hExt hk hH ⟨hs.1,h1⟩ hp))
  · by_cases h2 : s ≤ 2
    · exact Or.inl (Or.inr (outCor_Hplus_fullBB_mem Qv hLift m hα0 (by linarith) hH ⟨le_of_not_ge h1,h2⟩ hp))
    · exact Or.inr (outCor_Hplus_outerSlab_mem Qv m α hH ⟨le_of_not_ge h2,hs25⟩ hp)

end FrozenSweep

#print axioms cdxUltra25_global35_box_simultaneous_zero
#print axioms cdxUltra25_global35_sweep_hits_barrier
#print axioms cdxUltra25_global35_general_caseB_profile_hit
#print axioms cdxUltra25_global35_general_caseB_hits_fixedObstacles

end Poincare4DModern.Core
