-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05G_LocalBirthTransits.lean (sha256 45a568410d3ca07fd5712c6c383d2c5807b52c962e67e1dd4c770a9cae4714f2), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05G_BirthStripAvoidance

/-! Parameter-preserving finite passages inside an adapted birth box.
The forward path is truncated strictly before its critical limit;
the upper path is the actual outgoing sphere passage. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private morseQuad_2_5 from Poincare4DModern.Outer.BKKPR20_Step1_Close6_02A_BirthAdapted5D

variable {M ι : Type} [MetricSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)

theorem w2_swarm_birth_inner_lower_transit_5d
    (i : ι) (θ r : ℝ) (hr : 0 < r) (hsmall : 4*r < B.r_m2 i) :
    W2SwarmTransit5D B.X_born {x | x ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born x}
      ((B.e_box i).symm (mkEuc5 (-B.r_bot i*Real.sin θ) (B.r_bot i*Real.cos θ) (-(B.ρ i^2+7*B.δ i)) 0 0))
      ((B.φ₂ i).symm (mkEuc5 (-r*Real.sin θ) (r*Real.cos θ) 0 0 0)) := by
  let q₂ := (B.e_box i).symm (localBirth23_p2 (B.δ i))
  let q₃ := (B.e_box i).symm (localBirth23_p3 (B.δ i))
  have hrm : 0 < B.r_m2 i := by linarith
  have hrsq : r^2 ∈ Set.Ioo (0:ℝ) (B.r_m2 i^2/4) := by
    refine ⟨sq_pos_of_pos hr,?_⟩
    have hh := mul_pos (show 0 < B.r_m2 i-2*r by linarith) (show 0 < B.r_m2 i+2*r by positivity)
    nlinarith
  obtain ⟨γ,h0,hγ,hc,hbox,_,hhit⟩ := B.hcirc2_fwd i (θ+Real.pi/2)
  obtain ⟨T,hT,he⟩ := hhit _ hrsq
  rw [Real.sqrt_sq hr.le,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] at he
  have he' : γ T = (B.φ₂ i).symm (mkEuc5 (-r*Real.sin θ) (r*Real.cos θ) 0 0 0) := by
    rw [he]; congr 1; apply euc5_ext <;> simp
  have h0' : γ 0 = (B.e_box i).symm (mkEuc5 (-B.r_bot i*Real.sin θ) (B.r_bot i*Real.cos θ) (-(B.ρ i^2+7*B.δ i)) 0 0) := by
    rw [h0,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]; congr 1
    apply euc5_ext <;> simp
  let z := mkEuc5 (-r*Real.sin θ) (r*Real.cos θ) 0 0 0
  have hzsq : ‖z‖^2 = r^2 := by
    rw [norm_sq_euc5]
    simp only [z,mkEuc5_zero,mkEuc5_one,mkEuc5_two,mkEuc5_three,mkEuc5_four]
    nlinarith [congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq θ)]
  have hzn : ‖z‖ = r := by nlinarith [norm_nonneg z]
  have hz : z ∈ Metric.closedBall 0 (B.r_m2 i) := by rw [Metric.mem_closedBall,dist_zero_right,hzn]; linarith
  have hq : morseQuad 2 5 z = -r^2 := by
    rw [morseQuad_2_5]
    simp only [z,mkEuc5_zero,mkEuc5_one,mkEuc5_two,mkEuc5_three,mkEuc5_four]
    nlinarith [congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq θ)]
  have hbelow : B.F_born (γ T) < B.F_born q₂ := by
    rw [he',B.hφ2_F i z hz,hq]
    change B.F_born q₂ + -r^2 < B.F_born q₂
    nlinarith [sq_pos_of_pos hr]
  have hc' := hc.mono (show Set.Icc (0:ℝ) T ⊆ Set.Ici 0 from fun _ ht => ht.1)
  have hγ' : B.X_born.IsIntegralCurve γ (Set.Ioo 0 T) :=
    ⟨hγ.1.mono (fun _ ht => ht.1),fun t ht => hγ.2 t ht.1⟩
  have hm := isPosCollinearCurve_monotoneOn (isPosCollinearCurve_of_isIntegralCurve hc' hγ') B.hF_sm B.hX_nn
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) T, γ t ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born (γ t) := by
    intro t ht
    obtain ⟨y,hy,hey⟩ := hbox t ht.1
    have hyR : y ∈ Metric.ball 0 (B.R i) :=
      Metric.ball_subset_ball (by linarith [(B.hparams i).1]) hy
    have hW := B.hW_R i ⟨y,Metric.ball_subset_closedBall hyR,hey⟩
    refine ⟨hW,fun hh => ?_⟩
    have hh' : IsCriticalPt 5 B.F_born ((B.e_box i).symm y) := hey.symm ▸ hh
    have hle := hm ht ⟨hT.le,le_rfl⟩ ht.2
    change B.F_born (γ t) ≤ B.F_born (γ T) at hle
    rcases (B.hcrit_ball i y hyR).mp hh' with heq | heq
    · rw [← hey,heq] at hle
      exact not_lt.mpr hle hbelow
    · rw [← hey,heq] at hle
      have hlt := (B.hvals i).2.1
      change B.F_born q₃ ≤ B.F_born (γ T) at hle
      change B.F_born q₂ < B.F_born q₃ at hlt
      linarith
  have ht := w2_swarm_transit_of_segment_5d (K := {x | x ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born x}) hT γ hc' hγ' hmem
  rwa [h0',he'] at ht

theorem w2_swarm_birth_inner_upper_transit_5d
    (i : ι) (θ r : ℝ) (hr : 0 < r) (hsmall : 4*r < B.r_m3 i) :
    W2SwarmTransit5D B.X_born {x | x ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born x}
      ((B.φ₃ i).symm (mkEuc5 0 0 0 (-r*Real.sin θ) (r*Real.cos θ)))
      ((B.e_box i).symm (mkEuc5 0 0 (B.ρ i^2+7*B.δ i) (-B.r_top i*Real.sin θ) (B.r_top i*Real.cos θ))) := by
  have hrsq : r^2 ∈ Set.Ioo (0:ℝ) (B.r_m3 i^2/4) := by
    refine ⟨sq_pos_of_pos hr,?_⟩
    have hh := mul_pos (show 0 < B.r_m3 i-2*r by linarith) (show 0 < B.r_m3 i+2*r by linarith)
    nlinarith
  obtain ⟨γ,T,hT,h0,hend,hγ,hc,hbox⟩ := B.hcirc3_top i (θ+Real.pi/2) (r^2) hrsq
  rw [Real.sqrt_sq hr.le,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] at h0
  rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] at hend
  have h0' : γ 0 = (B.φ₃ i).symm (mkEuc5 0 0 0 (-r*Real.sin θ) (r*Real.cos θ)) := by
    rw [h0]; congr 1; apply euc5_ext <;> simp
  have hend' : γ T = (B.e_box i).symm (mkEuc5 0 0 (B.ρ i^2+7*B.δ i) (-B.r_top i*Real.sin θ) (B.r_top i*Real.cos θ)) := by
    rw [hend]; congr 1; apply euc5_ext <;> simp
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) T, γ t ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born (γ t) := by
    intro t ht
    obtain ⟨y,hy,hey⟩ := (hbox t ht).1
    have hyR : y ∈ Metric.ball 0 (B.R i) := Metric.ball_subset_ball (by linarith [(B.hparams i).1]) hy
    exact ⟨B.hW_R i ⟨y,Metric.ball_subset_closedBall hyR,hey⟩,(B.hX_pos _).mp (hbox t ht).2⟩
  have ht := w2_swarm_transit_of_segment_5d (K := {x | x ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born x}) hT γ hc hγ hmem
  rwa [h0',hend'] at ht

#print axioms w2_swarm_birth_inner_lower_transit_5d
#print axioms w2_swarm_birth_inner_upper_transit_5d
end Poincare4DModern.Outer.Close6
