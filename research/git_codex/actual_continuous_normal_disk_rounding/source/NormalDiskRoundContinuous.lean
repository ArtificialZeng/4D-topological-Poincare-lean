import NormalDiskRoundAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualContinuousNormalDiskRounding
open Set Function Filter Metric Topology
open scoped ContDiff

variable {B : Type} [TopologicalSpace B] {A : B → ℂ →L[ℝ] ℂ}

/-- The operator inverse family is actually continuous, derived from real
native inversion on invertible operators, not chosen as an extra frame input. -/
theorem continuous_inverse_family (hA : Continuous A) (hInv : ∀ b,(A b).IsInvertible) :
    Continuous (fun b => (A b).inverse) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  exact ((hInv b).contDiffAt_map_inverse (n:=∞)).continuousAt.comp hA.continuousAt

/-- Joint continuity includes w=0. Norm preservation supplies the zero-fibre
estimate without differentiating the directional normalization there. -/
theorem joint_radialized (hA : Continuous A) (hInv : ∀ b,(A b).IsInvertible) :
    Continuous (fun p : B × ℂ => radialized A p.1 p.2) := by
  have heval : Continuous (fun p : B × ℂ => A p.1 p.2) :=
    (hA.comp continuous_fst).clm_apply continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hw : p.2=0
  · have hz : radialized A p.1 p.2=0 := by rw [hw]; exact radialRound_zero _
    change Tendsto (fun q : B × ℂ => radialized A q.1 q.2) (𝓝 p) (𝓝 (radialized A p.1 p.2))
    rw [hz]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq : (fun q : B × ℂ => ‖radialized A q.1 q.2‖)=fun q => ‖q.2‖ := by
      funext q
      exact radialRound_norm (hInv q.1) q.2
    rw [heq]
    have hn : Tendsto (fun q : B × ℂ => ‖q.2‖) (𝓝 p) (𝓝 ‖p.2‖) :=
      (continuous_norm.comp continuous_snd).continuousAt
    simpa only [hw,norm_zero] using hn
  · have hn : A p.1 p.2≠0 := by
      obtain ⟨E,hE⟩ := hInv p.1
      rw [←hE]
      exact fun h => hw (E.injective (h.trans (map_zero E).symm))
    exact ((continuous_norm.comp continuous_snd).continuousAt.div heval.norm.continuousAt
      (norm_ne_zero_iff.mpr hn)).smul heval.continuousAt

def planeRounding (L : ℂ →L[ℝ] ℂ) (hL : L.IsInvertible) : ℂ ≃ₜ ℂ where
  toFun := radialRound L
  invFun := radialRound L.inverse
  left_inv := radialRound_inverse hL
  right_inv := radialRound_inverse_right hL
  continuous_toFun := by
    have h := joint_radialized (B:=Unit) (A:=fun _ => L) continuous_const (fun _ => hL)
    have hunit : Continuous (fun w : ℂ => ((),w)) := continuous_const.prodMk continuous_id
    exact h.comp hunit
  continuous_invFun := by
    have h := joint_radialized (B:=Unit) (A:=fun _ => L.inverse) continuous_const
      (fun _ => inverse_invertible hL)
    have hunit : Continuous (fun w : ℂ => ((),w)) := continuous_const.prodMk continuous_id
    exact h.comp hunit

def diskRounding (L : ℂ →L[ℝ] ℂ) (hL : L.IsInvertible) (r : ℝ) :
    closedBall (0:ℂ) r ≃ₜ closedBall (0:ℂ) r :=
  (planeRounding L hL).subtype (by
    intro w
    change w∈closedBall (0:ℂ) r ↔ radialRound L w∈closedBall (0:ℂ) r
    simp only [mem_closedBall_zero_iff,radialRound_norm hL])

end Poincare4D.ActualContinuousNormalDiskRounding
