import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_LocalBirthTransits

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact integral-curve passages through the full outer birth annuli,
and through the untouched strip fibers immediately before/after them. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W)) (hWlf : LocallyFinite W)
    (hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo l u)

omit [SecondCountableTopology M] in
include hWpw hWlf hWstrip hband in
/-- The two rotated outer annulus rays are genuine integral transits,
with no critical point on either closed passage. -/
theorem w2_swarm_birth_outer_integral_5d
    (i : ι) (top : Bool) (θ : ℝ) :
    let r := if top then B.r_top i else B.r_bot i
    let h := Real.sqrt (B.R i^2-r^2)
    let k := B.ρ i^2+7*B.δ i
    let z := fun t => if top then mkEuc5 0 0 t (-r*Real.sin θ) (r*Real.cos θ)
      else mkEuc5 (-r*Real.sin θ) (r*Real.cos θ) t 0 0
    let a := if top then k else -h
    let b := if top then h else -k
    let γ := fun t => (B.e_box i).symm (z t)
    W2SwarmTransit5D B.X_born {x | x ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born x}
      (γ a) (γ b) := by
  intro r h k z a b γ
  obtain ⟨hr,hk,hkh,hball,hcurv,hmem,hout⟩ := w2_swarm_birth_circular_outer_transits_5d B hWpw i top
  let z' := fun t => if top then mkEuc5 0 0 t (r*Real.cos (θ+Real.pi/2)) (r*Real.sin (θ+Real.pi/2))
      else mkEuc5 (r*Real.cos (θ+Real.pi/2)) (r*Real.sin (θ+Real.pi/2)) t 0 0
  have hz : z' = z := by
    funext t; cases top <;> dsimp [z',z] <;>
      rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] <;> congr 1 <;> ring
  have hab : a < b := by cases top <;> dsimp [a,b] <;> linarith
  have hzr : ∀ t ∈ Set.Icc a b, z t ∈ Metric.closedBall 0 (B.R i) := by
    intro t ht
    simpa only [← hz] using hball (θ+Real.pi/2) t ht
  have hγ : IsPosCollinearCurve B.X_born γ a b := by
    have hh := (hcurv (θ+Real.pi/2)).2
    change IsPosCollinearCurve B.X_born (fun t => (B.e_box i).symm (z' t)) a b at hh
    rwa [hz] at hh
  have hγm : ∀ t ∈ Set.Icc a b, γ t ∈ W i ∧ F (γ t) = F (p₀ i)+t ∧ B.F_born (γ t) = F (p₀ i)+t := by
    intro t ht
    have hh := hmem (θ+Real.pi/2) t ht
    change (B.e_box i).symm (z' t) ∈ W i ∧ F ((B.e_box i).symm (z' t)) = F (p₀ i)+t ∧
      B.F_born ((B.e_box i).symm (z' t)) = F (p₀ i)+t at hh
    rwa [hz] at hh
  have hWreg : ∀ i x, x ∈ W i → ¬ IsCriticalPt 5 F x := fun j x hx => by
    intro hc
    have hp := hband x (hWstrip j x hx).1 (hWstrip j x hx).2
    unfold SmoothVectorField.lieDeriv at hp
    rw [(mfderivReal_eq_zero_iff 5 F x).mpr hc,zero_apply] at hp
    exact lt_irrefl _ hp
  obtain ⟨hcrit,_,hborn⟩ := w2_swarm_birth_family_critical_germs_5d B.toW2SwarmBirthData5D hWlf hWreg
  have hregular : ∀ t ∈ Set.Icc a b, ¬ IsCriticalPt 5 B.F_born (γ t) := by
    intro t ht hc
    rcases (hcrit _).mp hc with hold | ⟨j,hj⟩ | ⟨j,hj⟩
    · exact hWreg i _ (hγm t ht).1 hold
    all_goals
      have hjW : γ t ∈ W j := by
        rw [hj]
        first | exact (B.hK_cpt j).2 (hborn j).1 | exact (B.hK_cpt j).2 (hborn j).2
      have hji : j = i := by
        by_contra hn
        exact Set.disjoint_left.mp (hWpw hn) hjW (hγm t ht).1
      subst j
      have hpt : (z t) ∈ (B.e_box i).target := B.hcb_R i (hzr t ht)
      have hp := B.hparams i
      have hcritTarget : localBirth23_p2 (B.δ i) ∈ (B.e_box i).target ∧ localBirth23_p3 (B.δ i) ∈ (B.e_box i).target := by
        constructor <;> apply B.hcb_R i
        all_goals
          rw [Metric.mem_closedBall,dist_zero_right]
          have hs : ‖localBirth23_p2 (B.δ i)‖ ^ 2 = (3 * B.δ i / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p2]
          have hs' : ‖localBirth23_p3 (B.δ i)‖ ^ 2 = (3 * B.δ i / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p3]
          nlinarith [norm_nonneg (localBirth23_p2 (B.δ i)),norm_nonneg (localBirth23_p3 (B.δ i)),hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.2.2.2.2.2.2,sq_nonneg (B.ρ i)]
      have hcoord : t = 3*B.δ i/4 ∨ t = -(3*B.δ i/4) := by
        change (B.e_box i).symm (z t) = _ at hj
        first
        | have he := (B.e_box i).symm.injOn hpt hcritTarget.1 hj
          left
          have he' := congrArg (fun y : Euc5 => y 2) he
          cases top <;> simpa [z,localBirth23_p2] using he'
        | have he := (B.e_box i).symm.injOn hpt hcritTarget.2 hj
          right
          have he' := congrArg (fun y : Euc5 => y 2) he
          cases top <;> simpa [z,localBirth23_p3] using he'
      have hbig : k ≤ |t| := by
        cases top
        · have ht2 : t ≤ -k := ht.2
          rw [abs_of_nonpos (by linarith : t ≤ 0)]
          linarith [ht2]
        · have ht1 : k ≤ t := ht.1
          rw [abs_of_nonneg (by linarith : 0 ≤ t)]
          exact ht1
      rcases hcoord with h | h
      · rw [h,abs_of_pos (by linarith [hp.2.2.1] : 0 < 3*B.δ i/4)] at hbig
        dsimp [k] at hbig
        nlinarith [hp.2.2.1,sq_nonneg (B.ρ i)]
      · rw [h,abs_neg,abs_of_pos (by linarith [hp.2.2.1] : 0 < 3*B.δ i/4)] at hbig
        dsimp [k] at hbig
        nlinarith [hp.2.2.1,sq_nonneg (B.ρ i)]
  exact w2_swarm_transit_of_height_path_mem_5d B.hF_sm hab γ hγ
    (fun t ht => (hγm t ht).2.2) (fun t ht => (B.hX_pos _).mpr (hregular t ht))
    (K := {x | x ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born x})
    (fun t ht => ⟨(hγm t ht).1,hregular t ht⟩)

include hnn hband hWstrip hWlf in
/-- An original strip segment below entry or above exit of an outer
sphere point is an exact regular transit for the entire born field. -/
theorem w2_swarm_birth_untouched_strip_transit_5d
    (O : ι → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hO : ∀ i x, x ∈ W i → S.π_M4 x ∈ O i)
    (i : ι) (z : Euc5) (hz : ‖z‖ = B.R i)
    {a b : ℝ} (ha : l < a) (hb : b < u) (hab : a < b)
    (hside : b ≤ F (p₀ i)-|z 2| ∨ F (p₀ i)+|z 2| ≤ a) :
    let y := S.π_M4 ((B.e_box i).symm z)
    W2SwarmTransit5D B.X_born {x | B.F_born x ∈ Set.Icc a b ∧ ¬ IsCriticalPt 5 B.F_born x}
      (S.Ψ (y,a)) (S.Ψ (y,b)) := by
  intro y
  let K := {x | F x ∈ Set.Icc a b ∧ S.π_M4 x = y}
  have ht : W2SwarmTransit5D X K (S.Ψ (y,a)) (S.Ψ (y,b)) :=
    w2_swarm_strip_integral_transit_5d S hband y ha hb hab
  have havoid : ∀ x ∈ K, ∀ j, x ∉ B.K_box j := by
    intro x hx
    apply w2_swarm_birth_outer_fiber_avoids_supports_5d S hnn hband B hWstrip O hOpw hO i z hz x hx.2
    rcases hside with h | h
    · exact Or.inl (hx.1.2.trans h)
    · exact Or.inr (h.trans hx.1.1)
  have ht' := w2_swarm_transit_transfer_5d ht (fun x hx => (B.hX_out x (havoid x hx)).symm)
  have hKcl : IsClosed (⋃ j, B.K_box j) := (hWlf.subset (fun j => (B.hK_cpt j).2)).isClosed_iUnion
    (fun j => (B.hK_cpt j).1.isClosed)
  refine w2_swarm_transit_mono_5d ht' ?_
  intro x hx
  have he := B.hF_out x (havoid x hx)
  refine ⟨by rw [he]; exact hx.1,?_⟩
  have hnot : x ∉ ⋃ j,B.K_box j := by simpa using havoid x hx
  have hev : B.F_born =ᶠ[𝓝 x] F :=
    Filter.eventually_of_mem (hKcl.isOpen_compl.mem_nhds hnot) fun w hw => B.hF_out w (by simpa using hw)
  rw [isCriticalPt_congr_of_eventuallyEq hev]
  intro hc
  have hp := hband x (ha.trans_le hx.1.1) (hx.1.2.trans_lt hb)
  unfold SmoothVectorField.lieDeriv at hp
  rw [(mfderivReal_eq_zero_iff 5 F x).mpr hc,zero_apply] at hp
  exact lt_irrefl _ hp

#print axioms w2_swarm_birth_outer_integral_5d
#print axioms w2_swarm_birth_untouched_strip_transit_5d
end Poincare4DModern.Outer
