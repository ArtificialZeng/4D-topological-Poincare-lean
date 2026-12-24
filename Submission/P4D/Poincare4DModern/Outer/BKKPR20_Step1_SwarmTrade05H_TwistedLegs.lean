import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_EscapeTransits

set_option maxSynthPendingDepth 3

noncomputable section


/-! The scheduled twists and the two born attaching legs, with
the exact final field and their original angle parameters. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

section
variable {M ι : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
  {F : M → ℝ} {X : SmoothVectorField 5 M}
  {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}

/-- The outer circular sections really are in the prescribed birth
neighborhood, including their rephased points. -/
theorem w2_swarm_birth_outer_circle_in_W_5d
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W)) (i : ι) (top : Bool) (θ : ℝ) :
    w2SwarmBirthOuterCircle B i top θ ∈ W i := by
  obtain ⟨_,_,hkh,_,_,hmem,_⟩ := w2_swarm_birth_circular_outer_transits_5d B hWpw i top
  let r := if top then B.r_top i else B.r_bot i
  let h := Real.sqrt (B.R i^2-r^2)
  let c := B.ρ i^2+7*B.δ i
  let a := if top then c else -h
  let b := if top then h else -c
  have hab : a ≤ b := by
    unfold a b
    split_ifs <;> linarith
  have ht : (if top then h else -h) ∈ Set.Icc a b := by
    cases top with
    | false =>
      have ha : a = -h := by simp [a]
      rw [← ha]
      exact ⟨le_rfl,hab⟩
    | true =>
      have hb : b = h := by simp [b]
      rw [← hb]
      exact ⟨hab,le_rfl⟩
  have hm := (hmem (θ+Real.pi/2) _ ht).1
  cases top <;> simpa [w2SwarmBirthOuterCircle,h,r,Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two,mul_neg,neg_mul] using hm

/-- The two closed support-window certificates imply that the
entire open birth neighborhoods have the same edited height bounds. -/
theorem w2_swarm_birth_window_on_W_5d
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W))
    (J : ι → Set ℝ)
    (hW : ∀ i x, x ∈ W i → F x ∈ J i)
    (hK : ∀ i x, x ∈ B.K_box i → B.F_born x ∈ J i) :
    ∀ i x, x ∈ W i → B.F_born x ∈ J i := by
  intro i x hx
  by_cases hk : x ∈ B.K_box i
  · exact hK i x hk
  · rw [B.hF_out x (fun j hj => by
      by_cases he : i = j
      · subst j; exact hk hj
      · exact Set.disjoint_left.mp (hWpw he) hx ((B.hK_cpt j).2 hj))]
    exact hW i x hx
end

section
variable {M ι κ : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
  {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
  {X : SmoothVectorField 5 M}
  {c : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
  (S : W2SwarmStripProduct5D F hF X (9/4) c (11/4) hreg)
  (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
  (hband : ∀ x, (9/4:ℝ) < F x → F x < 11/4 → 0 < X.lieDeriv F x)
  {p₀ : ι ⊕ κ → M} {W : ι ⊕ κ → Set M} {η : ι ⊕ κ → ℝ}
  (B : W2SwarmTransitBirthData5D F X p₀ W η)
  (hWpw : Pairwise (Disjoint on W)) (hWlf : LocallyFinite W)
  (O : ι ⊕ κ → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
  (hO : ∀ i x, x ∈ W i → S.π_M4 x ∈ O i)
  (hWlo : ∀ i x, x ∈ W (.inl i) → F x ∈ Set.Ioo (2.41:ℝ) 2.43)
  (hWhi : ∀ i x, x ∈ W (.inr i) → F x ∈ Set.Ioo (2.57:ℝ) 2.59)
  (hKlo : ∀ i x, x ∈ B.K_box (.inl i) → B.F_born x ∈ Set.Ioo (2.41:ℝ) 2.43)
  (hKhi : ∀ i x, x ∈ B.K_box (.inr i) → B.F_born x ∈ Set.Ioo (2.57:ℝ) 2.59)
  {r : M → ℝ}
  (γL : ι → ℝ → {x : M // F x = c})
  (γR : κ → ℝ → {x : M // F x = c})

include hnn hband hWpw hWlf hOpw hO hWlo hWhi hKlo hKhi in
/-- The exact two terminal attaching-leg families in the same twice
twisted field. The upper leg has forward orientation here; its reversal
is the required approach to the reverse-directed cancelling partner. -/
theorem w2_swarm_twisted_birth_legs_5d :
    let _ := regularLevelChartedSpace hF hreg
    let _ := (regular_level_is_smooth_4manifold hF hreg).1
    let smallL := fun i θ => S.π_M4 (w2SwarmBirthOuterCircle B (.inl i) false θ)
    let smallR := fun i θ => S.π_M4 (w2SwarmBirthOuterCircle B (.inr i) true θ)
    ∀ (L : W2SwarmScheduledTwistsData5D B.F_born r B.X_born 2.28 2.39 0.01 S.Ψ S.π_M4
        γL smallL (Sum.elim smallR γR))
      (R : W2SwarmScheduledTwistsData5D B.F_born r L.X_tw 2.61 2.72 0.01 S.Ψ S.π_M4
        smallR γR (Sum.elim γL smallL)),
      (∀ i θ ρ, 0 < ρ → 4*ρ < B.r_m2 (.inl i) →
        W2SwarmTransit5D R.X_tw {x | B.F_born x ∈ Set.Icc (2.28:ℝ) 2.43 ∧ ¬ IsCriticalPt 5 B.F_born x}
          (S.Ψ (γL i θ,2.28)) ((B.φ₂ (.inl i)).symm (mkEuc5 (-ρ*Real.sin θ) (ρ*Real.cos θ) 0 0 0))) ∧
      (∀ i θ ρ, 0 < ρ → 4*ρ < B.r_m3 (.inr i) →
        W2SwarmTransit5D R.X_tw {x | B.F_born x ∈ Set.Icc (2.57:ℝ) 2.72 ∧ ¬ IsCriticalPt 5 B.F_born x}
          ((B.φ₃ (.inr i)).symm (mkEuc5 0 0 0 (-ρ*Real.sin θ) (ρ*Real.cos θ))) (S.Ψ (γR i θ,2.72))) := by
  intro inst instM smallL smallR L R
  have hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo (9/4:ℝ) (11/4) := by
    intro i x hx
    cases i with
    | inl i => exact ⟨by linarith [(hWlo i x hx).1],by linarith [(hWlo i x hx).2]⟩
    | inr i => exact ⟨by linarith [(hWhi i x hx).1],by linarith [(hWhi i x hx).2]⟩
  let J : ι ⊕ κ → Set ℝ := Sum.elim (fun _ => Set.Ioo (2.41:ℝ) 2.43) (fun _ => Set.Ioo (2.57:ℝ) 2.59)
  have hWg := w2_swarm_birth_window_on_W_5d B hWpw J
    (fun i x hx => by cases i with | inl i => exact hWlo i x hx | inr i => exact hWhi i x hx)
    (fun i x hx => by cases i with | inl i => exact hKlo i x hx | inr i => exact hKhi i x hx)
  have hKa : ∀ i x, x ∈ B.K_box i →
      (F x ∈ Set.Ioo (2.41:ℝ) 2.43 ∧ B.F_born x ∈ Set.Ioo (2.41:ℝ) 2.43) ∨
      (F x ∈ Set.Ioo (2.57:ℝ) 2.59 ∧ B.F_born x ∈ Set.Ioo (2.57:ℝ) 2.59) := by
    intro i x hx
    cases i with
    | inl i => exact Or.inl ⟨hWlo i x ((B.hK_cpt _).2 hx),hKlo i x hx⟩
    | inr i => exact Or.inr ⟨hWhi i x ((B.hK_cpt _).2 hx),hKhi i x hx⟩
  have hLo := w2_swarm_birth_agreement_off_height_windows_5d B (Set.Ioo (2.27:ℝ) 2.40) (fun i x hx => by
    rcases hKa i x hx with h | h <;> exact ⟨fun hn => by linarith [h.1.1,hn.2],fun hn => by linarith [h.2.1,hn.2]⟩)
  have hHi := w2_swarm_birth_agreement_off_height_windows_5d B (Set.Ioo (2.60:ℝ) 2.73) (fun i x hx => by
    rcases hKa i x hx with h | h <;> exact ⟨fun hn => by linarith [h.1.2,hn.1],fun hn => by linarith [h.2.2,hn.1]⟩)
  have hpLo := (w2_swarm_transfer_regular_strip_5d S hband (by norm_num : (9/4:ℝ) ≤ 2.27)
    (by norm_num : (2.40:ℝ) ≤ 11/4) hLo).2.2.2.2.1
  have hpHi := (w2_swarm_transfer_regular_strip_5d S hband (by norm_num : (9/4:ℝ) ≤ 2.60)
    (by norm_num : (2.73:ℝ) ≤ 11/4) hHi).2.2.2.2.1
  have hLout : ∀ x, B.F_born x ∉ Set.Ioo (2.28:ℝ) 2.39 → L.X_tw.toFun x = B.X_born.toFun x := by
    intro x hx
    exact L.hX_out x (fun h => by obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h; exact hx (L.hK_sub i hi))
  have hRout : ∀ x, B.F_born x ∉ Set.Ioo (2.61:ℝ) 2.72 → R.X_tw.toFun x = L.X_tw.toFun x := by
    intro x hx
    exact R.hX_out x (fun h => by obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h; exact hx (R.hK_sub i hi))
  constructor
  · intro i θ ρ hρ hρm
    have ht := w2_swarm_twist_integral_transit_5d B.hF_sm L (by norm_num) (by norm_num)
      (fun x hx => hpLo x ⟨by linarith [hx.1],by linarith [hx.2]⟩) i θ
    have ht' := w2_swarm_transit_transfer_5d ht (fun x hx => (hRout x (fun hz => by linarith [hx.2,hz.1])).symm)
    have h₁ : W2SwarmTransit5D R.X_tw {x | B.F_born x ∈ Set.Icc (2.28:ℝ) 2.43 ∧ ¬ IsCriticalPt 5 B.F_born x}
        (S.Ψ (γL i θ,2.28)) (S.Ψ (smallL i θ,2.39)) :=
      w2_swarm_transit_mono_5d ht' (fun x hx => ⟨⟨hx.1,by linarith [hx.2]⟩,
        (B.hX_pos x).mp (hpLo x ⟨by linarith [hx.1],by linarith [hx.2]⟩)⟩)
    have hw := w2_swarm_birth_outer_circle_in_W_5d B hWpw (.inl i) false θ
    have hh := hWlo i _ hw
    have hl := w2_swarm_birth_lower_leg_5d S hnn hband B hWpw hWlf hWstrip O hOpw hO
      (.inl i) θ ρ 2.39 hρ hρm (by norm_num) (by linarith [hh.1])
    let K := {x : M | B.F_born x ∈ Set.Icc (2.39:ℝ) 2.43 ∧ ¬ IsCriticalPt 5 B.F_born x}
    have hl' : W2SwarmTransit5D B.X_born K _ _ := w2_swarm_transit_mono_5d hl (fun x hx => by
      refine ⟨?_,hx.1⟩
      rcases hx.2 with hx | hx
      · have h := hWg (.inl i) x hx
        change (2.41:ℝ) < B.F_born x ∧ B.F_born x < 2.43 at h
        exact ⟨by linarith [h.1],h.2.le⟩
      · exact ⟨hx.1, hx.2.trans hh.2.le⟩)
    have hl'' := w2_swarm_transit_transfer_5d hl' (fun x hx => by
      rw [hRout x (fun hz => by linarith [hx.1.2,hz.1]), hLout x (fun hz => by linarith [hx.1.1,hz.2])])
    exact w2_swarm_transit_trans_5d h₁ (w2_swarm_transit_mono_5d hl'' (fun x hx => ⟨⟨by linarith [hx.1.1],hx.1.2⟩,hx.2⟩))
  · intro i θ ρ hρ hρm
    have hhL : ∀ x, B.F_born x ∈ Set.Icc (2.61:ℝ) 2.72 → 0 < L.X_tw.lieDeriv B.F_born x := by
      intro x hx
      rw [L.hX_lie]
      exact hpHi x ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have ht := w2_swarm_twist_integral_transit_5d B.hF_sm R (by norm_num) (by norm_num) hhL i θ
    have h₂ : W2SwarmTransit5D R.X_tw {x | B.F_born x ∈ Set.Icc (2.57:ℝ) 2.72 ∧ ¬ IsCriticalPt 5 B.F_born x}
        (S.Ψ (smallR i θ,2.61)) (S.Ψ (γR i θ,2.72)) :=
      w2_swarm_transit_mono_5d ht (fun x hx => ⟨⟨by linarith [hx.1],hx.2⟩,
        (B.hX_pos x).mp (hpHi x ⟨by linarith [hx.1],by linarith [hx.2]⟩)⟩)
    have hw := w2_swarm_birth_outer_circle_in_W_5d B hWpw (.inr i) true θ
    have hh := hWhi i _ hw
    have hl := w2_swarm_birth_upper_leg_5d S hnn hband B hWpw hWlf hWstrip O hOpw hO
      (.inr i) θ ρ 2.61 hρ hρm (by norm_num) (by linarith [hh.2])
    let K := {x : M | B.F_born x ∈ Set.Icc (2.57:ℝ) 2.61 ∧ ¬ IsCriticalPt 5 B.F_born x}
    have hl' : W2SwarmTransit5D B.X_born K _ _ := w2_swarm_transit_mono_5d hl (fun x hx => by
      refine ⟨?_,hx.1⟩
      rcases hx.2 with hx | hx
      · have h := hWg (.inr i) x hx
        change (2.57:ℝ) < B.F_born x ∧ B.F_born x < 2.59 at h
        exact ⟨h.1.le,by linarith [h.2]⟩
      · exact ⟨hh.1.le.trans hx.1,hx.2⟩)
    have hl'' := w2_swarm_transit_transfer_5d hl' (fun x hx => by
      rw [hRout x (fun hz => by linarith [hx.1.2,hz.1]), hLout x (fun hz => by linarith [hx.1.1,hz.2])])
    exact w2_swarm_transit_trans_5d (w2_swarm_transit_mono_5d hl'' (fun x hx => ⟨⟨hx.1.1,by linarith [hx.1.2]⟩,hx.2⟩)) h₂

end
#print axioms w2_swarm_birth_outer_circle_in_W_5d
#print axioms w2_swarm_birth_window_on_W_5d
#print axioms w2_swarm_twisted_birth_legs_5d
end Poincare4DModern.Outer
