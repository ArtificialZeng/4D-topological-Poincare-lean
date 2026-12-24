import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_SurvivorGerms

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual simultaneous belt-birth-twist data supplied to both 04B calls. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- The actual cancelled pair.  Its critical heights and exact local models
are recorded without assuming that the remaining global escape problem is solved. -/
structure W2SwarmUnleveledSurvivors5D (T : WallTrappedSelfIndexedStructure hU D eU δ) where
  g : CappedInterior U → ℝ
  Y : SmoothVectorField 5 (CappedInterior U)
  R : ℝ
  hR : 0 ≤ R
  hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g
  hm : IsMorse 5 g
  hb : ∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2
  hnn : ∀ x, 0 ≤ Y.lieDeriv g x
  hpos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x
  hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
    IsPosCollinearCurve Y γ a b → |T.r_sm (γ b).1-T.r_sm (γ a).1| ≤ R
  hends : ∀ x, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 →
    g x = T.F_self x.1 ∧ Y.toFun x = T.X_self.toFun x
  hcharts : ∀ x, IsCriticalPt 5 g x →
    ((g x = 2 ∨ g x ∈ Set.Ioo (2.57:ℝ) 2.59) ∧ W2SwarmAdaptedGerm5D g Y x 2) ∨
    ((g x = 3 ∨ g x ∈ Set.Ioo (2.41:ℝ) 2.43) ∧ W2SwarmAdaptedGerm5D g Y x 3)

set_option maxHeartbeats 2000000 in
theorem w2_swarm_actual_cancel_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel T.toBoundedSpread) (hNo : W2No05 T.toBoundedSpread)
    (hcharts : ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
      W2SwarmAdaptedGerm5D (T.F_self ∘ Subtype.val) T.X_self x (T.critIdx x).1)
    (hzero : ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.toFun (e x) = 0)
    (hzeroR : ∀ x : CappedInterior U, IsCriticalPt 5 ((W2DirectedMorseData5D.reverse T).F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.neg.toFun (e x) = 0)
    (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int T.X_self
      (9/4) (((2 : Fin 5).1 : ℝ)+1/2) (11/4) (T.toBoundedSpread.regular_five_levels 2)) :
    let I₁ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 1}
    let I₄ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 4}
    ∀ (dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) i.1)
      (dataHi : ∀ i : I₄, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) i.1),
      W2SwarmBeltBirthTwistOutput5D T strip I₁ I₄ Subtype.val Subtype.val dataLo dataHi →
      Nonempty (W2SwarmUnleveledSurvivors5D T) := by
  intro I₁ I₄ dataLo dataHi hout
  let _ := T.toBoundedSpread.intermediateLevelChartedSpace 2
  let _ := T.toBoundedSpread.intermediateLevel_isManifold 2
  unfold W2SwarmBeltBirthTwistOutput5D at hout
  dsimp only at hout
  obtain ⟨W,B,L,R,hWo,hWp,hWpw,hWlf,hW,hK,hcrit,hgerm,hborn,hLie,hOut,_,hSpread,O,hOo,hOpw,_,hO,_⟩ := hout
  let F : CappedInterior U → ℝ := T.F_self ∘ Subtype.val
  let X := R.X_tw
  let G := B.F_born
  let q₂ := fun i => (B.e_box i).symm (localBirth23_p2 (B.δ i))
  let q₃ := fun i => (B.e_box i).symm (localBirth23_p3 (B.δ i))
  have hJlo : ∀ i : I₁, ∀ x ∈ W (.inl i), F x ∈ Set.Ioo (2.41:ℝ) 2.43 := by
    intro i x hx
    have h := abs_lt.mp (hW (.inl i) x hx).1
    dsimp at h
    change _ < _ ∧ _ < _
    dsimp [F,G]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hJhi : ∀ i : I₄, ∀ x ∈ W (.inr i), F x ∈ Set.Ioo (2.57:ℝ) 2.59 := by
    intro i x hx
    have h := abs_lt.mp (hW (.inr i) x hx).1
    dsimp at h
    change _ < _ ∧ _ < _
    dsimp [F,G]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hKlo : ∀ i : I₁, ∀ x ∈ B.K_box (.inl i), G x ∈ Set.Ioo (2.41:ℝ) 2.43 := by
    intro i x hx
    have h := abs_lt.mp (hK (.inl i) x hx)
    dsimp at h
    change _ < _ ∧ _ < _
    dsimp [F,G]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hKhi : ∀ i : I₄, ∀ x ∈ B.K_box (.inr i), G x ∈ Set.Ioo (2.57:ℝ) 2.59 := by
    intro i x hx
    have h := abs_lt.mp (hK (.inr i) x hx)
    dsimp at h
    change _ < _ ∧ _ < _
    dsimp [F,G]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  let J : I₁ ⊕ I₄ → Set ℝ := Sum.elim (fun _ => Set.Ioo (2.41:ℝ) 2.43) (fun _ => Set.Ioo (2.57:ℝ) 2.59)
  have hWG := w2_swarm_birth_window_on_W_5d B hWpw J
    (fun i x hx => by cases i with | inl i => exact hJlo i x hx | inr i => exact hJhi i x hx)
    (fun i x hx => by cases i with | inl i => exact hKlo i x hx | inr i => exact hKhi i x hx)
  have hWX : ∀ i x, x ∈ W i → X.toFun x = B.X_born.toFun x := by
    intro i x hx
    have h := hWG i x hx
    cases i with
    | inl i =>
      change G x ∈ Set.Ioo (2.41:ℝ) 2.43 at h
      exact hOut x (fun hn => by linarith [h.1,hn.2]) (fun hn => by linarith [h.2,hn.1])
    | inr i =>
      change G x ∈ Set.Ioo (2.57:ℝ) 2.59 at h
      exact hOut x (fun hn => by linarith [h.1,hn.2]) (fun hn => by linarith [h.2,hn.1])
  have hAg : ∀ x, F x ≤ 2.28 ∨ 2.72 ≤ F x → G x = F x ∧ X.toFun x = T.X_self.toFun x := by
    intro x hx
    have hnot : ∀ i, x ∉ B.K_box i := by
      intro i hi
      have hw := (B.hK_cpt i).2 hi
      cases i with
      | inl i => have hh := hJlo i x hw; rcases hx with h|h <;> linarith [hh.1,hh.2]
      | inr i => have hh := hJhi i x hw; rcases hx with h|h <;> linarith [hh.1,hh.2]
    have he : G x = F x := B.hF_out x hnot
    refine ⟨he,?_⟩
    have h := hOut x
    change G x ∉ Set.Ioo (2.28:ℝ) 2.39 → G x ∉ Set.Ioo (2.61:ℝ) 2.72 → _ at h
    rw [h (fun hn => by rw [he] at hn; rcases hx with hl|hu <;> linarith [hn.1,hn.2])
      (fun hn => by rw [he] at hn; rcases hx with hl|hu <;> linarith [hn.1,hn.2])]
    exact B.hX_out x hnot
  have hAgCrit : ∀ x, F x ≤ 2.28 ∨ 2.72 ≤ F x → (IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x) := by
    intro x hx
    rw [hcrit]
    refine ⟨?_,Or.inl⟩
    rintro (h|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact h
    · have h := (B.hK_cpt i).2 (hborn i).1
      cases i with
      | inl i => have hh := hJlo i _ h; rcases hx with hl|hu <;> linarith [hh.1,hh.2]
      | inr i => have hh := hJhi i _ h; rcases hx with hl|hu <;> linarith [hh.1,hh.2]
    · have h := (B.hK_cpt i).2 (hborn i).2
      cases i with
      | inl i => have hh := hJlo i _ h; rcases hx with hl|hu <;> linarith [hh.1,hh.2]
      | inr i => have hh := hJhi i _ h; rcases hx with hl|hu <;> linarith [hh.1,hh.2]
  have hAL : ∀ x, F x ≤ 2.28 → G x = F x ∧ X.toFun x = T.X_self.toFun x ∧
      (IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x) :=
    fun x hx => ⟨(hAg x (.inl hx)).1,(hAg x (.inl hx)).2,hAgCrit x (.inl hx)⟩
  have hAR : ∀ x, 2.72 ≤ F x → G x = F x ∧ X.toFun x = T.X_self.toFun x ∧
      (IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x) :=
    fun x hx => ⟨(hAg x (.inr hx)).1,(hAg x (.inr hx)).2,hAgCrit x (.inr hx)⟩
  have hnn : ∀ x, 0 ≤ X.lieDeriv G x := fun x => by rw [hLie]; exact B.hX_nn x
  have hpos : ∀ x, 0 < X.lieDeriv G x ↔ ¬ IsCriticalPt 5 G x := fun x => by rw [hLie]; exact B.hX_pos x
  have hband : ∀ x, (9/4:ℝ) < F x → F x < 11/4 → 0 < T.X_self.lieDeriv F x := by
    intro x hx hy
    apply (T.X_self_pos x).mpr
    intro hc
    have he := hSame x hc
    change F x = ((T.critIdx x).1:ℝ) at he
    have hi : (T.critIdx x).1 ≤ 2 ∨ 3 ≤ (T.critIdx x).1 := by omega
    rcases hi with hi|hi
    · have h' : ((T.critIdx x).1:ℝ) ≤ 2 := by exact_mod_cast hi
      linarith
    · have h' : (3:ℝ) ≤ ((T.critIdx x).1:ℝ) := by exact_mod_cast hi
      linarith
  have hγmid : (((2 : Fin 5).1 : ℝ)+1/2) = 5/2 := by norm_num
  obtain ⟨hlegsL,hlegsR⟩ := w2_swarm_twisted_birth_legs_5d strip T.X_self_nn hband B hWpw hWlf O hOpw hO hJlo hJhi hKlo hKhi
    (fun i => (dataLo i).γ) (fun i => (dataHi i).γ) L R
  have hq₂crit : ∀ i, IsCriticalPt 5 G (q₂ i) := fun i => (hcrit _).mpr (Or.inr (Or.inl ⟨i,rfl⟩))
  have hq₃crit : ∀ i, IsCriticalPt 5 G (q₃ i) := fun i => (hcrit _).mpr (Or.inr (Or.inr ⟨i,rfl⟩))
  obtain ⟨hqi₂,hqi₃,hcross⟩ := w2_swarm_born_partner_window_injective_5d B hWpw hborn
  have hbox₂ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m2 i) → (B.φ₂ i).symm z ∈ W i := by
    intro i z hz
    exact B.hW_R i ((Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [(B.hparams i).1])))) ((B.hφ2_cb i).2 ⟨z,hz,rfl⟩))
  have hbox₃ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m3 i) → (B.φ₃ i).symm z ∈ W i := by
    intro i z hz
    exact B.hW_R i ((Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [(B.hparams i).1])))) ((B.hφ3_cb i).2 ⟨z,hz,rfl⟩))
  have hModel₂ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m2 i) → chartVec (B.φ₂ i) X.toFun z = morseGrad2 2 z := by
    intro i z hz
    unfold chartVec
    rw [hWX i _ (hbox₂ i z hz)]
    exact B.hφ2_X i z hz
  have hModel₃ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m3 i) → chartVec (B.φ₃ i) X.toFun z = morseGrad2 3 z := by
    intro i z hz
    unfold chartVec
    rw [hWX i _ (hbox₃ i z hz)]
    exact B.hφ3_X i z hz
  have hOldHeight : ∀ x, IsCriticalPt 5 F x → F x = ((T.critIdx x).1:ℝ) := hSame
  have hOldQ : ∀ x, IsCriticalPt 5 F x → G x = F x := fun x hx => (hgerm x hx).1.eq_of_nhds
  have hq₂src : ∀ i, q₂ i ∈ (B.φ₂ i).source ∧ B.φ₂ i (q₂ i) = 0 := B.hφ2_src
  have hq₃src : ∀ i, q₃ i ∈ (B.φ₃ i).source ∧ B.φ₃ i (q₃ i) = 0 := B.hφ3_src
  let GR := fun x => 5-G x
  have hGR : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ GR := contMDiff_const.sub B.hF_sm
  have hReverseChart : ∀ i : I₄, ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      q₃ (.inr i) ∈ φ.source ∧ φ (q₃ (.inr i)) = 0 ∧
      Metric.closedBall 0 (B.r_m3 (.inr i)) ⊆ φ.target ∧
      φ.symm '' Metric.closedBall 0 (B.r_m3 (.inr i)) =
        (B.φ₃ (.inr i)).symm '' Metric.closedBall 0 (B.r_m3 (.inr i)) ∧
      (∀ z ∈ Metric.closedBall 0 (B.r_m3 (.inr i)), GR (φ.symm z) = GR (q₃ (.inr i)) + morseQuad 2 5 z) ∧
      (∀ z ∈ Metric.closedBall 0 (B.r_m3 (.inr i)), chartVec φ X.neg.toFun z = morseGrad2 2 z) ∧
      (∀ a b : ℝ, φ.symm (mkEuc5 a b 0 0 0) = (B.φ₃ (.inr i)).symm (mkEuc5 0 0 0 a b)) := by
    intro i
    exact w2_swarm_reverse_morseGrad2_3_to_2_5d (c₀ := 5) ((B.hparams (.inr i)).2.2.2.2.2.2.2.2.1)
      (B.hφ3_ma _) (hq₃src _).1 (hq₃src _).2 (B.hφ3_cb _).1 (B.hφ3_F _) (hModel₃ _)
  choose φR hφR hφRsrc hφRzero hφRcb hφRimage hφRF hφRX hφRcoord using hReverseChart
  obtain ⟨hKoldL,hKoldR,hRegL,hRegR⟩ := w2_swarm_original_directed_escape_inputs_5d T hSame hNo
  have hpdL : ∀ i : I₁, T.F_self i.1.1 = 1 := by
    intro i
    have h := hOldHeight i.1 i.2.1
    rw [i.2.2] at h
    simpa [F] using h
  have hpdR : ∀ i : I₄, (W2DirectedMorseData5D.reverse T).F_self i.1.1 = 1 := by
    intro i
    have h := hOldHeight i.1 i.2.1
    rw [i.2.2] at h
    change 5-F i.1 = 1
    norm_num at h
    linarith
  have hmidL : ∀ i : I₁, ∀ θ, T.F_self ((dataLo i).γ θ).1.1 = 5/2 := fun i θ => ((dataLo i).γ θ).2.trans hγmid
  have hmidR : ∀ i : I₄, ∀ θ, (W2DirectedMorseData5D.reverse T).F_self ((dataHi i).γ θ).1.1 = 5/2 := by
    intro i θ
    change 5-F ((dataHi i).γ θ).1 = 5/2
    have h := ((dataHi i).γ θ).2.trans hγmid
    change F ((dataHi i).γ θ).1 = 5/2 at h
    linarith
  have hnr : ∀ x, 0 ≤ X.neg.lieDeriv GR x := fun x => by rw [w2_swarm_reflect_lie_5d B.hF_sm]; exact hnn x
  have hAgreeR : ∀ x, (W2DirectedMorseData5D.reverse T).F_self x.1 ≤ 2.28 →
    GR x = (W2DirectedMorseData5D.reverse T).F_self x.1 ∧ X.neg.toFun x = T.X_self.neg.toFun x ∧
    (IsCriticalPt 5 GR x ↔ IsCriticalPt 5 ((W2DirectedMorseData5D.reverse T).F_self ∘ Subtype.val) x) := by
    intro x hx
    change 5-F x ≤ 2.28 at hx
    have he := hAR x (by linarith)
    refine ⟨by change 5-G x = 5-F x; rw [he.1],?_,?_⟩
    · change (-1:ℝ) • X.toFun x = (-1:ℝ) • T.X_self.toFun x
      rw [he.2.1]
    · rw [w2_swarm_reflect_crit_5d B.hF_sm,w2_reverse_crit_iff]
      exact he.2.2
  obtain ⟨A⟩ := w2_swarm_belt_cancel_inputs_5d T (W2DirectedMorseData5D.forward T)
    (fun i : I₁ => i.1) (fun i => q₂ (.inl i)) dataLo Subtype.val_injective
    (fun _ _ h => Sum.inl.inj (hqi₂ h)) (fun i => i.2.1) hpdL (fun i => i.2.1)
    hzero hmidL T.X_self_nn (w2_directed_forward_spread T) hKoldL hRegL B.hF_sm hnn
    (fun x hx => hAL x hx) (fun i => hq₂crit (.inl i))
    (fun i => let h := hKlo i _ (hborn (.inl i)).1; ⟨by linarith [h.1],by linarith [h.2]⟩)
    (fun i => B.φ₂ (.inl i)) (fun i => B.r_m2 (.inl i))
    (fun i => (B.hparams (.inl i)).2.2.2.2.2.2.2.1) (fun i => B.hφ2_ma _)
    (fun i => (B.hφ2_cb _).1) (fun i => by rw [← (hq₂src (.inl i)).2,(B.φ₂ _).left_inv (hq₂src _).1])
    (fun i => B.hφ2_F _) (fun i => hModel₂ _) (fun i z hz => by
      have hw := hbox₂ (.inl i) z hz
      have hh := hWG (.inl i) _ hw
      change G ((B.φ₂ (.inl i)).symm z) ∈ Set.Ioo (2.41:ℝ) 2.43 at hh
      exact ⟨by linarith [hh.1],by linarith [hh.2],(hW (.inl i) _ hw).2.le⟩)
    (fun i θ x hx ht => by
      apply w2_swarm_connect_prepared_lower_5d strip T.X_self_nn hband hγmid hAL ((dataLo i).γ θ) hx ht
      exact hlegsL i θ (B.r_m2 (.inl i)/8) (by positivity [(B.hparams (.inl i)).2.2.2.2.2.2.2.1]) (by linarith [(B.hparams (.inl i)).2.2.2.2.2.2.2.1]))
  obtain ⟨A'⟩ := w2_swarm_belt_cancel_inputs_5d T (W2DirectedMorseData5D.reverse T)
    (fun i : I₄ => i.1) (fun i => q₃ (.inr i)) dataHi Subtype.val_injective
    (fun _ _ h => Sum.inr.inj (hqi₃ h)) (fun i => i.2.1) hpdR
    (fun i => (w2_reverse_crit_iff T i.1).mpr i.2.1)
    hzeroR hmidR (fun x => by change T.X_self.neg.lieDeriv (fun z => 5-F z) x ≥ 0; rw [w2_swarm_reflect_lie_5d T.F_self_smooth_int]; exact T.X_self_nn x)
    (w2_directed_reverse_spread T) hKoldR hRegR hGR hnr hAgreeR
    (fun i => (w2_swarm_reflect_crit_5d B.hF_sm 5 _).mpr (hq₃crit (.inr i)))
    (fun i => let h := hKhi i _ (hborn (.inr i)).2; ⟨by dsimp [GR]; linarith [h.2],by dsimp [GR]; linarith [h.1]⟩)
    φR (fun i => B.r_m3 (.inr i)) (fun i => (B.hparams (.inr i)).2.2.2.2.2.2.2.2.1)
    hφR hφRcb (fun i => by rw [← hφRzero i,(φR i).left_inv (hφRsrc i)]) hφRF hφRX
    (fun i z hz => by
      have hw : (φR i).symm z ∈ W (.inr i) := by
        have he : (φR i).symm z ∈ (φR i).symm '' Metric.closedBall 0 (B.r_m3 (.inr i)) := ⟨z,hz,rfl⟩
        rw [hφRimage i] at he
        obtain ⟨w,hw,hew⟩ := he
        rw [← hew]
        exact hbox₃ _ _ hw
      have hh := hWG (.inr i) _ hw
      change G ((φR i).symm z) ∈ Set.Ioo (2.57:ℝ) 2.59 at hh
      exact ⟨by dsimp [GR]; linarith [hh.2],by dsimp [GR]; linarith [hh.1],(hW (.inr i) _ hw).2.le⟩)
    (fun i θ x hx ht => by
      rw [hφRcoord]
      apply w2_swarm_connect_prepared_upper_5d strip T.X_self_nn hband hγmid B.hF_sm hAR ((dataHi i).γ θ)
      · change 5-F x < 2.28 at hx
        linarith
      · exact ht
      · exact hlegsR i θ (B.r_m3 (.inr i)/8) (by positivity [(B.hparams (.inr i)).2.2.2.2.2.2.2.2.1]) (by linarith [(B.hparams (.inr i)).2.2.2.2.2.2.2.2.1]))
  -- The remaining accounting and cancellation calls follow below.
  have hBornHeight : ∀ i : I₁ ⊕ I₄, ∀ x ∈ B.K_box i, (2.41:ℝ) < G x ∧ G x < 2.59 := by
    intro i x hx
    cases i with
    | inl i => exact ⟨(hKlo i x hx).1,by linarith [(hKlo i x hx).2]⟩
    | inr i => exact ⟨by linarith [(hKhi i x hx).1],(hKhi i x hx).2⟩
  have hother : ∀ x, IsCriticalPt 5 G x → (∀ i : I₁, x ≠ i.1) → (∀ i : I₁, x ≠ q₂ (.inl i)) → 1.5 ≤ G x := by
    intro x hx hp _
    rcases (hcrit x).mp hx with hc|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [hOldQ x hc]
      have hi : (T.critIdx x).1 ≠ 1 := fun hi => hp ⟨x,hc,hi⟩ rfl
      have hh := (w2_swarm_old_other_directed_critical_height_5d T hSame hNo x hc).1 hi
      dsimp [F]; linarith
    · linarith [(hBornHeight i _ (hborn i).1).1]
    · linarith [(hBornHeight i _ (hborn i).2).1]
  have hotherR : ∀ x, IsCriticalPt 5 G x → (∀ i : I₄, x ≠ i.1) → (∀ i : I₄, x ≠ q₃ (.inr i)) → 1.5 ≤ 5-G x := by
    intro x hx hp _
    rcases (hcrit x).mp hx with hc|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [hOldQ x hc]
      have hi : (T.critIdx x).1 ≠ 4 := fun hi => hp ⟨x,hc,hi⟩ rfl
      have hh := (w2_swarm_old_other_directed_critical_height_5d T hSame hNo x hc).2 hi
      dsimp [F]; linarith
    · linarith [(hBornHeight i _ (hborn i).1).2]
    · linarith [(hBornHeight i _ (hborn i).2).2]
  have hGb : ∀ x, -(1/2:ℝ) < G x ∧ G x < 11/2 := by
    intro x
    by_cases hx : ∃ i, x ∈ B.K_box i
    · obtain ⟨i,hi⟩ := hx
      have h := hBornHeight i x hi
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · push Not at hx
      change -(1/2:ℝ) < B.F_born x ∧ B.F_born x < 11/2
      rw [B.hF_out x hx]
      exact T.F_self_int_bounds x
  have hKG : ∀ s : ℝ, IsCompact {x : CappedInterior U | (0.25:ℝ) ≤ G x ∧ G x ≤ 4.75 ∧ T.r_sm x.1 ≤ s} := by
    intro s
    have hh := w2_swarm_compact_radial_slabs_of_band_edit B.hF_sm.continuous
      (T.r_sm_continuous.comp continuous_subtype_val)
      (fun s => by
        convert T.toBoundedSpread.compact_int_band_sublevel s 0.25 4.75 (by norm_num) (by norm_num) using 1
        ext x
        simp only [Set.mem_ofPred_eq,F,Function.comp_apply]
        tauto)
      (fun x hx => (hAg x (hx.imp (fun h => by linarith) (fun h => by linarith))).1)
      0.25 4.75 s le_rfl le_rfl
    exact hh
  obtain ⟨g,Y,L',hL',hg,hm,hb,hy,hypos,hc,he,heends,hsp⟩ :=
    w2_swarm_cancel_both_directed_5d A A' B.hF_sm (B.hMorse T.F_self_isMorse)
      (T.r_sm_continuous.comp continuous_subtype_val) hGb hKG hnn hpos R.hR_nn hSpread hother hotherR
  refine ⟨⟨g,Y,L',hL',hg,hm,hb,hy,hypos,hsp,?_,?_⟩⟩
  · intro x hx
    change F x ≤ 0.45 ∨ 4.55 ≤ F x at hx
    have h := hAg x (hx.imp (fun h => by linarith) (fun h => by linarith))
    have hh : G x ≤ 0.45 ∨ 4.55 ≤ G x := by rw [h.1]; exact hx
    have h' := heends x hh
    exact ⟨h'.1.trans h.1,h'.2.trans h.2⟩
  · intro x hx
    have hh := (hc x).mp hx
    have hEq := he x hx
    rcases (hcrit x).mp hh.1 with hOld|⟨i,rfl⟩|⟨i,rfl⟩
    · have hi₁ : (T.critIdx x).1 ≠ 1 := fun hi => hh.2.1 ⟨x,hOld,hi⟩ rfl
      have hi₄ : (T.critIdx x).1 ≠ 4 := fun hi => hh.2.2.2.1 ⟨x,hOld,hi⟩ rfl
      have hno := hNo x hOld
      change (T.critIdx x).1 ≠ 0 ∧ (T.critIdx x).1 ≠ 5 at hno
      have hidx : (T.critIdx x).1 = 2 ∨ (T.critIdx x).1 = 3 := by omega
      have hF' := hEq.1.trans (hgerm x hOld).1
      have hX' : Y.toFun =ᶠ[𝓝 x] T.X_self.toFun := by
        have hh' : F x < 2.28 ∨ 2.72 < F x := by
          rw [hOldHeight x hOld]
          rcases hidx with h|h <;> rw [h] <;> norm_num
        have ho : IsOpen {z : CappedInterior U | F z < 2.28 ∨ 2.72 < F z} :=
          (isOpen_lt T.F_self_smooth_int.continuous continuous_const).union (isOpen_lt continuous_const T.F_self_smooth_int.continuous)
        have hXg : X.toFun =ᶠ[𝓝 x] T.X_self.toFun :=
          Filter.eventually_of_mem (ho.mem_nhds hh') (fun z hz => (hAg z (hz.imp le_of_lt le_of_lt)).2)
        exact hEq.2.trans hXg
      have hGerm := w2_swarm_adapted_germ_congr_5d (hcharts x hOld) hF' hX'
      have hval := hEq.1.eq_of_nhds.trans (hOldQ x hOld)
      rw [hOldHeight x hOld] at hval
      rcases hidx with hi|hi
      · left
        rw [hi] at hval hGerm
        exact ⟨Or.inl hval,hGerm⟩
      · right
        rw [hi] at hval hGerm
        exact ⟨Or.inl hval,hGerm⟩
    · cases i with
      | inl i => exact False.elim (hh.2.2.1 i rfl)
      | inr i =>
        left
        have hmodel : W2SwarmAdaptedGerm5D G X (q₂ (.inr i)) 2 :=
          ⟨B.φ₂ _,B.r_m2 _,B.hφ2_ma _,(hq₂src _).1,(hq₂src _).2,
            (B.hparams _).2.2.2.2.2.2.2.1,(B.hφ2_cb _).1,B.hφ2_F _,hModel₂ _⟩
        exact ⟨Or.inr (by rw [hEq.1.eq_of_nhds]; exact hKhi i _ (hborn _).1),
          w2_swarm_adapted_germ_congr_5d hmodel hEq.1 hEq.2⟩
    · cases i with
      | inr i => exact False.elim (hh.2.2.2.2 i rfl)
      | inl i =>
        right
        have hmodel : W2SwarmAdaptedGerm5D G X (q₃ (.inl i)) 3 :=
          ⟨B.φ₃ _,B.r_m3 _,B.hφ3_ma _,(hq₃src _).1,(hq₃src _).2,
            (B.hparams _).2.2.2.2.2.2.2.2.1,(B.hφ3_cb _).1,B.hφ3_F _,hModel₃ _⟩
        exact ⟨Or.inr (by rw [hEq.1.eq_of_nhds]; exact hKlo i _ (hborn _).2),
          w2_swarm_adapted_germ_congr_5d hmodel hEq.1 hEq.2⟩

#print axioms w2_swarm_actual_cancel_5d
end Poincare4DModern.Outer
