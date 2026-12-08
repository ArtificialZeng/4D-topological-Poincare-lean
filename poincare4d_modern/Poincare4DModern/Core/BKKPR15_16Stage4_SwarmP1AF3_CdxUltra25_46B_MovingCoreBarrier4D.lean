import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_GlobalSweepBarrier4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalShapeFreeProjection4D

/-!
Case-B obstruction for a barrier moving with the swept second-factor direction.
Unlike a fixed radial barrier, its first-factor angular coordinate may vary on
the low-radius pushed-core part of the barrier.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_moving_core_sweep_hits_barrier
    (a b : Euc 2 → ℝ) (p : Euc 2 → Euc 2)
    (c : Euc 2) (E R S : ℝ)
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (_hE : 0 ≤ E) (hS : 0 < S)
    (ha_err : ∀ x, |a x - x 0| ≤ E)
    (hb_err : ∀ x, |b x - x 1| ≤ E)
    (hp_rad : ∀ x, p x-c = ‖p x-c‖ • outCorUnitVec (b x))
    (hp_bound : ∀ x, ‖p x-c‖ ≤ R)
    (C : Euc 2 × ℝ → Euc 2) (β θ : Euc 2 × ℝ → ℝ)
    (hC : ContinuousOn C (Set.univ ×ˢ Icc 0 S))
    (hβ : ContinuousOn β (Set.univ ×ˢ Icc 0 S))
    (hθ : ContinuousOn θ (Set.univ ×ˢ Icc 0 S))
    (hC0 : ∀ x, C (x,0) = c) (hCS : ∀ x, R ≤ ‖C (x,S)-c‖)
    (hC_rad : ∀ x s, s ∈ Icc 0 S → C (x,s)-c = ‖C (x,s)-c‖ • outCorUnitVec (β (x,s)))
    (B Tθ : ℝ) (hB : ∀ x s, s ∈ Icc 0 S → |β (x,s)| ≤ B)
    (hTθ : ∀ x s, s ∈ Icc 0 S → |θ (x,s)| ≤ Tθ) :
    ∃ x : Euc 2, ∃ s ∈ Icc 0 S, a x = θ (x,s) ∧ p x = C (x,s) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl,hS.le⟩)
  have hTθ0 : 0 ≤ Tθ := (abs_nonneg _).trans (hTθ 0 0 ⟨le_rfl,hS.le⟩)
  let L := 2 * (E + Tθ + B + 1)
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
  let W : Euc 3 → Euc 2 × ℝ := fun x => (T x, par x)
  have hW : Continuous W := hT.prodMk hpar
  have hW_mem : MapsTo W cdxUltra25Global35Box (Set.univ ×ˢ Icc 0 S) :=
    fun x hx => ⟨mem_univ _, hpar_mem hx⟩
  let f : Euc 3 → Euc 3 := fun x =>
    WithLp.toLp 2 ![a (T x)-θ (W x), b (T x)-β (W x), ‖C (W x)-c‖-‖p (T x)-c‖]
  have hf : ContinuousOn f cdxUltra25Global35Box := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact (ha.comp hT).continuousOn.sub (hθ.comp hW.continuousOn hW_mem)
    · exact (hb.comp hT).continuousOn.sub (hβ.comp hW.continuousOn hW_mem)
    · exact (((hC.comp hW.continuousOn hW_mem).sub continuousOn_const).norm).sub
        (((hp.comp hT).sub continuous_const).norm.continuousOn)
  have hlo : ∀ x ∈ cdxUltra25Global35Box, ∀ i : Fin 3, x i = -(1/2:ℝ) → f x i ≤ 0 := by
    intro x hx i hi
    fin_cases i
    · change a (T x)-θ (T x,par x) ≤ 0
      have ha' := (abs_le.mp (ha_err (T x))).2
      change a (T x)-L*x 0 ≤ E at ha'
      change x 0 = -(1/2:ℝ) at hi
      rw [hi] at ha'
      dsimp only [L] at ha'
      linarith [(abs_le.mp (hTθ (T x) (par x) (hpar_mem hx))).1]
    · change b (T x)-β (T x,par x) ≤ 0
      have hb' := (abs_le.mp (hb_err (T x))).2
      change b (T x)-L*x 1 ≤ E at hb'
      change x 1 = -(1/2:ℝ) at hi
      rw [hi] at hb'
      dsimp only [L] at hb'
      linarith [(abs_le.mp (hB (T x) (par x) (hpar_mem hx))).1, hTθ0]
    · change ‖C (W x)-c‖-‖p (T x)-c‖ ≤ 0
      change x 2 = -(1/2:ℝ) at hi
      have h0 : par x = 0 := by unfold par; rw [hi]; ring
      simp only [W,h0,hC0,sub_self,norm_zero]
      linarith [norm_nonneg (p (T x)-c)]
  have hhi : ∀ x ∈ cdxUltra25Global35Box, ∀ i : Fin 3, x i = 1/2 → 0 ≤ f x i := by
    intro x hx i hi
    fin_cases i
    · change 0 ≤ a (T x)-θ (T x,par x)
      have ha' := (abs_le.mp (ha_err (T x))).1
      change -E ≤ a (T x)-L*x 0 at ha'
      change x 0 = (1/2:ℝ) at hi
      rw [hi] at ha'
      dsimp only [L] at ha'
      linarith [(abs_le.mp (hTθ (T x) (par x) (hpar_mem hx))).2]
    · change 0 ≤ b (T x)-β (T x,par x)
      have hb' := (abs_le.mp (hb_err (T x))).1
      change -E ≤ b (T x)-L*x 1 at hb'
      change x 1 = (1/2:ℝ) at hi
      rw [hi] at hb'
      dsimp only [L] at hb'
      linarith [(abs_le.mp (hB (T x) (par x) (hpar_mem hx))).2,hTθ0]
    · change 0 ≤ ‖C (W x)-c‖-‖p (T x)-c‖
      change x 2 = (1/2:ℝ) at hi
      have h1 : par x = S := by unfold par; rw [hi]; ring
      simp only [W,h1]
      linarith [hp_bound (T x),hCS (T x)]
  obtain ⟨x,hx,hfx⟩ := cdxUltra25_global35_box_simultaneous_zero f hf hlo hhi
  have ha₀ : a (T x)-θ (W x) = 0 := congrArg (fun v : Euc 3 => v 0) hfx
  have hb₀ : b (T x)-β (W x) = 0 := congrArg (fun v : Euc 3 => v 1) hfx
  have hr₀ : ‖C (W x)-c‖-‖p (T x)-c‖ = 0 := congrArg (fun v : Euc 3 => v 2) hfx
  refine ⟨T x,par x,hpar_mem hx,sub_eq_zero.mp ha₀,?_⟩
  have heq : p (T x)-c = C (W x)-c := by
    rw [hp_rad, hC_rad (T x) (par x) (hpar_mem hx), sub_eq_zero.mp hb₀, sub_eq_zero.mp hr₀]
  exact sub_left_inj.mp heq


#print axioms cdxUltra25_moving_core_sweep_hits_barrier
end Poincare4DModern.Core
