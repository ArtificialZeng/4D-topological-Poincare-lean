import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_BeltCancelInputs

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pairwise directed cancellations on the common edited function.
The second input is transported without changing any of its curves. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M ι κ : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

theorem w2_swarm_cancel_both_directed_5d
    {F r : M → ℝ} {X : SmoothVectorField 5 M} {p q : ι → M} {p' q' : κ → M}
    (A : W2SwarmDirectedCancelInput5D F r X p q)
    (B : W2SwarmDirectedCancelInput5D (fun z => 5-F z) r X.neg p' q')
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F) (hMorse : IsMorse 5 F)
    (hr : Continuous r)
    (hbd : ∀ x, -(1/2:ℝ) < F x ∧ F x < 11/2)
    (hK : ∀ s : ℝ, IsCompact {x | (0.25:ℝ) ≤ F x ∧ F x ≤ 4.75 ∧ r x ≤ s})
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (hother : ∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) → 1.5 ≤ F x)
    (hother' : ∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p' i) → (∀ i, x ≠ q' i) → 1.5 ≤ 5-F x) :
    ∃ (g : M → ℝ) (Y : SmoothVectorField 5 M) (L : ℝ),
      0 ≤ L ∧ ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2) ∧
      (∀ x, 0 ≤ Y.lieDeriv g x) ∧
      (∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) ∧
      (∀ x, IsCriticalPt 5 g x ↔ IsCriticalPt 5 F x ∧
        (∀ i, x ≠ p i) ∧ (∀ i, x ≠ q i) ∧ (∀ i, x ≠ p' i) ∧ (∀ i, x ≠ q' i)) ∧
      (∀ x, IsCriticalPt 5 g x → g =ᶠ[𝓝 x] F ∧ Y.toFun =ᶠ[𝓝 x] X.toFun) ∧
      (∀ x, F x ≤ 0.45 ∨ 4.55 ≤ F x → g x = F x ∧ Y.toFun x = X.toFun x) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
        |r (γ b)-r (γ a)| ≤ L) := by
  have hKL := w2_swarm_compact_radial_slabs_of_band_edit hF.continuous hr hK
    (fun x _ => rfl)
  obtain ⟨f,Z,R₁,hR₁,hf,hm,hb,hzn,hzp,hcrit,hev,hlo,hhi,hsp⟩ :=
    w2_swarm_cancel_prepared_directed_5d A hF hMorse hr hbd
      (fun a b s ha hb => hKL a b s ha (by linarith)) hnn hpos hR hspread hother
  let fr : M → ℝ := fun z => 5-f z
  let Fr : M → ℝ := fun z => 5-F z
  have hfr : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ fr := contMDiff_const.sub hf
  have hB : ∀ x, Fr x < 2.50 → fr x = Fr x ∧ Z.neg.toFun x = X.neg.toFun x ∧
      (IsCriticalPt 5 fr x ↔ IsCriticalPt 5 Fr x) := by
    intro x hx
    have hx' : 2.50 < F x := by dsimp [Fr] at hx; linarith
    have he := hhi x hx'.le
    refine ⟨by dsimp [Fr,fr]; rw [he.1],?_,?_⟩
    · change (-1:ℝ) • Z.toFun x = (-1:ℝ) • X.toFun x; rw [he.2]
    · rw [w2_swarm_reflect_crit_5d hf,w2_swarm_reflect_crit_5d hF,hcrit]
      refine ⟨fun h => h.1,fun hc => ⟨hc,?_,?_⟩⟩
      · intro i e
        have h := A.hp_F i
        rw [← e] at h
        linarith
      · intro i e
        have h := (A.hq_F i).2
        rw [← e] at h
        linarith
  let B' := w2_swarm_cancel_input_of_agreement_5d B hB
  have hKf := w2_swarm_compact_radial_slabs_of_band_edit hf.continuous hr hK
    (fun x hx => hx.elim (fun h => (hlo x (by linarith)).1) (fun h => (hhi x (by linarith)).1))
  have hKr : ∀ a b s : ℝ, (0.25:ℝ) ≤ a → b ≤ 2.75 →
      IsCompact {x | a ≤ fr x ∧ fr x ≤ b ∧ r x ≤ s} := by
    intro a b s ha hb
    have hh := hKf (5-b) (5-a) s (by linarith) (by linarith)
    convert hh using 1
    ext x
    simp only [Set.mem_ofPred_eq,fr]
    constructor <;> intro h <;> exact ⟨by linarith [h.2.1],by linarith [h.1],h.2.2⟩
  have hother_r : ∀ x, IsCriticalPt 5 fr x → (∀ i, x ≠ p' i) → (∀ i, x ≠ q' i) → 1.5 ≤ fr x := by
    intro x hx hp' hq'
    have hc := (hcrit x).mp ((w2_swarm_reflect_crit_5d hf 5 x).mp hx)
    have he := (hev x hc.1 hc.2.1 hc.2.2).1.eq_of_nhds
    dsimp [fr]
    rw [he]
    exact hother' x hc.1 hp' hq'
  obtain ⟨g,W,R₂,hR₂,hg,hm₂,hb₂,hwn,hwp,hc₂,he₂,hlo₂,hhi₂,hsp₂⟩ :=
    w2_swarm_cancel_prepared_directed_5d B' hfr (w2_swarm_reflect_morse_5d hf hm) hr
      (fun x => ⟨by dsimp [fr]; linarith [(hb x).2],by dsimp [fr]; linarith [(hb x).1]⟩)
      hKr (fun x => by rw [w2_swarm_reflect_lie_5d hf]; exact hzn x)
      (fun x => by rw [w2_swarm_reflect_lie_5d hf,w2_swarm_reflect_crit_5d hf]; exact hzp x)
      hR₁ (w2_swarm_neg_spread_5d hsp) hother_r
  let G := fun x => 5-g x
  have hG : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ G := contMDiff_const.sub hg
  have hcG : ∀ x, IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x ∧
        (∀ i, x ≠ p i) ∧ (∀ i, x ≠ q i) ∧ (∀ i, x ≠ p' i) ∧ (∀ i, x ≠ q' i) := by
    intro x
    change IsCriticalPt 5 (fun y => 5-g y) x ↔ _
    rw [w2_swarm_reflect_crit_5d hg,hc₂]
    change (IsCriticalPt 5 (fun y => 5-f y) x ∧ _ ∧ _) ↔ _
    rw [w2_swarm_reflect_crit_5d hf,hcrit]
    tauto
  refine ⟨G,W.neg,R₂,hR₂,hG,w2_swarm_reflect_morse_5d hg hm₂,
    fun x => ⟨by dsimp [G]; linarith [(hb₂ x).2],by dsimp [G]; linarith [(hb₂ x).1]⟩,
    fun x => by dsimp [G]; rw [w2_swarm_reflect_lie_5d hg]; exact hwn x,
    fun x => by dsimp [G]; rw [w2_swarm_reflect_lie_5d hg,w2_swarm_reflect_crit_5d hg]; exact hwp x,
    hcG,?_,?_,w2_swarm_neg_spread_5d hsp₂⟩
  · intro x hx
    have hh := (hcG x).mp hx
    have hf' := (hcrit x).mpr ⟨hh.1,hh.2.1,hh.2.2.1⟩
    have he₁ := hev x hh.1 hh.2.1 hh.2.2.1
    have he₂' := he₂ x ((w2_swarm_reflect_crit_5d hf 5 x).mpr hf') hh.2.2.2.1 hh.2.2.2.2
    constructor
    · filter_upwards [he₁.1,he₂'.1] with y h₁ h₂
      dsimp [G,fr] at h₂ ⊢
      rw [h₂,h₁]
      ring
    · filter_upwards [he₁.2,he₂'.2] with y h₁ h₂
      change W.toFun y = (-1:ℝ) • Z.toFun y at h₂
      change (-1:ℝ) • W.toFun y = X.toFun y
      rw [h₂,h₁,smul_smul]
      norm_num
  · intro x hx
    have he := hx.elim (fun h => hlo x h) (fun h => hhi x (by linarith))
    have he' : g x = fr x ∧ W.toFun x = Z.neg.toFun x := by
      rcases hx with h | h
      · apply hhi₂ x
        dsimp [fr]; rw [he.1]; linarith
      · apply hlo₂ x
        dsimp [fr]; rw [he.1]; linarith
    constructor
    · dsimp [G]; rw [he'.1]; dsimp [fr]; rw [he.1]; ring
    · have hw : W.toFun x = (-1:ℝ) • Z.toFun x := he'.2
      change (-1:ℝ) • W.toFun x = X.toFun x
      rw [hw,he.2,smul_smul]
      norm_num

#print axioms w2_swarm_cancel_both_directed_5d
end Poincare4DModern.Outer
