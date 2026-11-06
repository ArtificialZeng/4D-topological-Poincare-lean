import NativeWhitneyCompleteEdgeJetLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCompleteEdgeJet
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)
open ActualMatchedWhitneyCollar (glue_open_immersions)
open ActualNativeWhitneyPhysicalSeam (nativeWhitneyPhysicalSeamTarget_holds)
open ActualNativeWhitneyNormalGermBridge (nativeWhitneyNormalGermBridgeTarget_holds)
open ActualNativeWhitneyMiddleRibbon (nativeWhitneyMiddleRibbonTarget_holds)

private theorem band_mono {a b r c d R : ℝ}
    (ha : c ≤ a) (hb : b ≤ d) (hr : r ≤ R) :
    edgeBand a b r ⊆ edgeBand c d R := fun _ hp =>
  ⟨⟨ha.trans_lt hp.1.1,hp.1.2.trans_le hb⟩,
    ⟨(neg_le_neg hr).trans_lt hp.2.1,hp.2.2.trans_le hr⟩⟩

private theorem regular_mono {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {P : ℝ × ℝ → X} {A : ℝ → X}
    {a b r c d R : ℝ} (ha : c ≤ a) (hb : b ≤ d) (hr : r ≤ R)
    (hP : EdgeRegularOn P A c d R) : EdgeRegularOn P A a b r :=
  ⟨hP.smooth.mono (band_mono ha hb hr), fun p hp => hP.regular p (band_mono ha hb hr hp),
    fun t ht => hP.axis t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩⟩

private theorem band_union {a b c d r : ℝ} (hac : a < c) (hcb : c < b)
    (hbd : b < d) : edgeBand a b r ∪ edgeBand c d r = edgeBand a d r := by
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp
    · exact band_mono le_rfl hbd.le le_rfl hp
    · exact band_mono hac.le le_rfl le_rfl hp
  · intro hp
    by_cases h : p.1 < b
    · exact Or.inl ⟨⟨hp.1.1,h⟩,hp.2⟩
    · exact Or.inr ⟨⟨hcb.trans_le (le_of_not_gt h),hp.1.2⟩,hp.2⟩

private theorem glue_adjacent {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {P Q : ℝ × ℝ → X} {A : ℝ → X} {a b c d r : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hr : 0 < r)
    (hP : EdgeRegularOn P A a b r) (hQ : EdgeRegularOn Q A c d r)
    (hPQ : EqOn P Q (edgeBand a b r ∩ edgeBand c d r)) :
    ∃ F : ℝ × ℝ → X, EdgeRegularOn F A a d r ∧
      EqOn F P (edgeBand a b r) ∧ EqOn F Q (edgeBand c d r) := by
  obtain ⟨F,hFP,hFQ,hFs,hFr⟩ :=
    glue_open_immersions (edgeBand a b r) (edgeBand c d r)
      (isOpen_Ioo.prod isOpen_Ioo) (isOpen_Ioo.prod isOpen_Ioo)
      P Q hP.smooth hQ.smooth (fun p hp => (hP.regular p hp).1)
      (fun p hp => (hQ.regular p hp).1) hPQ
  have hu := band_union (r:=r) hac hcb hbd
  refine ⟨F,⟨hu ▸ hFs,?_,?_⟩,hFP,hFQ⟩
  · intro p hp
    have hp' : p ∈ edgeBand a b r ∪ edgeBand c d r := hu.symm ▸ hp
    refine ⟨hFr p hp',?_⟩
    rcases hp' with hp' | hp'
    · exact (hFP hp').symm ▸ (hP.regular p hp').2
    · exact (hFQ hp').symm ▸ (hQ.regular p hp').2
  · intro v hv
    have hp : (v,0) ∈ edgeBand a d r := ⟨hv,neg_lt_zero.mpr hr,hr⟩
    have hp' : (v,0) ∈ edgeBand a b r ∪ edgeBand c d r := hu.symm ▸ hp
    rcases hp' with hp' | hp'
    · exact (hFP hp').trans (hP.axis v hp'.1)
    · exact (hFQ hp').trans (hQ.axis v hp'.1)

private def middleCoord (γ N : ℝ → ℂ) (p : ℝ × ℝ) : ℂ × ℂ :=
  (γ p.1,p.2 • N p.1)

private theorem middle_jet (γ N : ℝ → ℂ) (v : ℝ)
    (hγ : DifferentiableAt ℝ γ v) (hN : DifferentiableAt ℝ N v) :
    (fderiv ℝ (middleCoord γ N) (v,0) (0,1)).2 = N v := by
  let K := (fderiv ℝ N v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let J := (0 : ℝ) • K + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (N v)
  have hK : HasFDerivAt (fun p : ℝ × ℝ => N p.1) K (v,0) :=
    hN.hasFDerivAt.comp (v,0) hasFDerivAt_fst
  have hJ : HasFDerivAt (fun p : ℝ × ℝ => p.2 • N p.1) J (v,0) :=
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=(v,(0:ℝ)))).smul hK
  have hγ' : HasFDerivAt (fun p : ℝ × ℝ => γ p.1)
      ((fderiv ℝ γ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (v,0) :=
    hγ.hasFDerivAt.comp (v,0) hasFDerivAt_fst
  unfold middleCoord
  rw [(hγ'.prodMk hJ).fderiv]
  change J (0,1) = N v
  simp [J]

private def transition (c e : ℝ) (v : ℝ) : ℝ :=
  Real.smoothTransition ((v-(c-e/8))/(e/4))

private theorem transition_smooth (c e : ℝ) : ContDiff ℝ ∞ (transition c e) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem transition_zero {c e v : ℝ} (he : 0 < e) (hv : v ≤ c-e/8) :
    transition c e v = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (by positivity))

private theorem transition_one {c e v : ℝ} (he : 0 < e) (hv : c+e/8 ≤ v) :
    transition c e v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (show 0 < e/4 by positivity)).2
  linarith

private theorem tube_interior {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞)
    {p : ℂ × ℂ} (hp : p ∈ Φ.source) : JFour.IsInteriorPoint (Φ p) :=
  let h := PartialDiffeomorph.isLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ Φ hp
  (h.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint

private theorem seam_piece {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞)
    (sheet : Set X) (γ N : ℝ → ℂ) (A : ℝ → X) (C : ℝ × ℝ → ℂ × ℂ)
    (θ : ℝ → ℝ) (c e r : ℝ)
    (he : 0 < e) (hr : 0 < r)
    (hSheet : ∀ z ∈ Φ.source, Φ z ∈ sheet ↔ z.2 = 0)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo (c-e/2) (c+e/2)))
    (hγi : InjOn γ (Ioo (c-e/2) (c+e/2)))
    (hγr : ∀ v ∈ Ioo (c-e/2) (c+e/2),
      (γ v,0) ∈ Φ.source ∧ fderiv ℝ γ v (1 : ℝ) ≠ 0 ∧ Φ (γ v,0) = A v)
    (hN : ContDiff ℝ ∞ N) (hNnz : ∀ t, N t ≠ 0)
    (hθ : ContDiff ℝ ∞ θ)
    (hC : ContDiffOn ℝ ∞ C (edgeBand (c-e/2) (c+e/2) r))
    (hCJ : ∀ v ∈ Ioo (c-e/2) (c+e/2),
      C (v,0) = (γ v,0) ∧ (fderiv ℝ C (v,0) (0,1)).2 = N v) :
    ∃ δ, 0 < δ ∧ δ < r ∧ ∃ B : ℝ × ℝ → X,
      EdgeRegularOn B A (c-e/4) (c+e/4) δ ∧
      (∀ p, θ p.1 = 0 → B p = Φ (C p)) ∧
      (∀ p, θ p.1 = 1 → B p = Φ (middleCoord γ N p)) ∧
      (∀ p ∈ edgeBand (c-e/4) (c+e/4) δ, B p ∈ Φ.target ∧ (B p ∈ sheet ↔ p.2 = 0)) ∧
      (∀ v ∈ Ioo (c-e/4) (c+e/4),
        (fderiv ℝ (fun p : ℝ × ℝ => Φ.symm (B p)) (v,0) (0,1)).2 = N v) := by
  let J := Ioo (c-e/2) (c+e/2)
  have hKJ : Icc (c-e/4) (c+e/4) ⊆ J := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hM : ContDiffOn ℝ ∞ (middleCoord γ N) (J ×ˢ Ioo (-r) r) :=
    (hγ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk
      (contDiff_snd.contDiffOn.smul (hN.comp contDiff_fst).contDiffOn)
  have hJt : ∀ v ∈ J, (fderiv ℝ (middleCoord γ N) (v,0) (0,1)).2 = N v := by
    intro v hv
    exact middle_jet γ N v
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp))
      ((hN.contDiffAt).differentiableAt (by simp))
  obtain ⟨x,y,δ,hx,hy,hδ,hδr,_,_,hS,_,hRank,hRead,hSheetRead,hAxis,hCut₀,hCut₁⟩ :=
    nativeWhitneyPhysicalSeamTarget_holds X Φ sheet (c-e/4) (c+e/4) r J
      γ N θ C (middleCoord γ N) (by linarith) isOpen_Ioo hKJ hr hSheet
      (fun v hv => (hγr v (hKJ hv)).1) (hγi.mono hKJ) hγ hN.continuous.continuousOn
      (fun v hv => ⟨(hγr v hv).2.1,hNnz v⟩) hθ.contDiffOn hC hM
      (fun v hv => ⟨(hCJ v hv).1,by simp [middleCoord]⟩)
      (fun v hv => ⟨(hCJ v hv).2,hJt v hv⟩)
  have hsub := band_mono (r:=δ) hx.le hy.le le_rfl
  refine ⟨δ,hδ,hδr,_,⟨hS.mono hsub,?_,?_⟩,hCut₀,hCut₁,?_,?_⟩
  · intro p hp
    exact ⟨hRank p (hsub hp),tube_interior Φ (hRead p (hsub hp)).1⟩
  · intro v hv
    exact (hAxis v ⟨hx.trans hv.1,hv.2.trans hy⟩).1.trans (hγr v (hKJ (Ioo_subset_Icc_self hv))).2.2
  · intro p hp
    exact ⟨(hRead p (hsub hp)).2.1,hSheetRead p (hsub hp)⟩
  · intro v hv
    exact (hAxis v ⟨hx.trans hv.1,hv.2.trans hy⟩).2

theorem nativeWhitneyCompleteEdgeJetTarget_holds : nativeWhitneyCompleteEdgeJetTarget := by
  intro X _ _ _ _ Φ W ρ sheet A γ N₀ N₁ C₀ C₁ L R s t l u a b e r
    hρ he hr hs hab ht hl hu hSource hSheet hγ hγi hγr hN₀ hN₁ hn₀ hn₁
    hC₀ hC₁ hCJ₀ hCJ₁ hCL hCR hL hR
  have hball (c d : ℝ) : ball c d = Ioo (c-d) (c+d) := by
    ext v
    rw [mem_ball,Real.dist_eq,abs_lt,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  obtain ⟨N,hN,hNz,hNleft,hNright⟩ :=
    nativeWhitneyNormalGermBridgeTarget_holds a b e N₀ N₁ he (by linarith) hN₀ hN₁ hn₀ hn₁
  have hjleft : Ioo (a-e/2) (a+e/2) ⊆ Ioo l u := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hjright : Ioo (b-e/2) (b+e/2) ⊆ Ioo l u := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have haSource (v : ℝ) (hv : v ∈ Ioo l u) : (γ v,0) ∈ Φ.source := by
    rw [hSource]
    exact ⟨(hγr v hv).1,mem_ball_self hρ⟩
  have hlwide : Ioo (a-e/2) (a+e/2) ⊆ Ioo (a-e) (a+e) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hrwide : Ioo (b-e/2) (b+e/2) ⊆ Ioo (b-e) (b+e) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hlCJ (v : ℝ) (hv : v ∈ Ioo (a-e/2) (a+e/2)) :
      C₀ (v,0) = (γ v,0) ∧ (fderiv ℝ C₀ (v,0) (0,1)).2 = N v := by
    have hm : v ∈ ball a (e/2) := by rw [hball _ _]; exact hv
    exact ⟨(hCJ₀ v (hlwide hv)).1,(hCJ₀ v (hlwide hv)).2.trans (hNleft hm).symm⟩
  have hrCJ (v : ℝ) (hv : v ∈ Ioo (b-e/2) (b+e/2)) :
      C₁ (v,0) = (γ v,0) ∧ (fderiv ℝ C₁ (v,0) (0,1)).2 = N v := by
    have hm : v ∈ ball b (e/2) := by rw [hball _ _]; exact hv
    exact ⟨(hCJ₁ v (hrwide hv)).1,(hCJ₁ v (hrwide hv)).2.trans (hNright hm).symm⟩
  obtain ⟨d₀,hd₀,hd₀r,B₀,hB₀,hB₀C,hB₀M,hB₀Room,hB₀Jet⟩ :=
    seam_piece Φ sheet γ N A C₀ (transition a e) a e r he hr hSheet
      (hγ.mono hjleft) (hγi.mono hjleft)
      (fun v hv => ⟨haSource v (hjleft hv),(hγr v (hjleft hv)).2⟩)
      hN hNz (transition_smooth a e) (hC₀.mono fun _ hp => ⟨hlwide hp.1,hp.2⟩) hlCJ
  let θ₁ : ℝ → ℝ := fun v => 1-transition b e v
  have hθ₁ : ContDiff ℝ ∞ θ₁ := contDiff_const.sub (transition_smooth b e)
  obtain ⟨d₁,hd₁,hd₁r,B₁,hB₁,hB₁C,hB₁M,hB₁Room,hB₁Jet⟩ :=
    seam_piece Φ sheet γ N A C₁ θ₁ b e r he hr hSheet
      (hγ.mono hjright) (hγi.mono hjright)
      (fun v hv => ⟨haSource v (hjright hv),(hγr v (hjright hv)).2⟩)
      hN hNz hθ₁ (hC₁.mono fun _ hp => ⟨hrwide hp.1,hp.2⟩) hrCJ
  obtain ⟨x,y,dm,hx,hy,hMroom,hdm,_,hMs,_,hMread,hMaxis,hMSheet,hMr,hMJet⟩ :=
    nativeWhitneyMiddleRibbonTarget_holds X Φ W ρ sheet γ N l a b u hρ hSource hSheet
      (by linarith) (by linarith) (by linarith) hγ hγi
      (fun v hv => (hγr v hv).2.1) (fun v hv => (hγr v hv).1) hN.contDiffOn (fun v _ => hNz v)
  let M : ℝ × ℝ → X := Φ ∘ middleCoord γ N
  have hM : EdgeRegularOn M A x y dm := by
    refine ⟨hMs,fun p hp => ⟨hMr p hp,tube_interior Φ (hMread p hp).1⟩,?_⟩
    intro v hv
    exact (hMaxis v hv).trans (hγr v (hMroom (Ioo_subset_Icc_self hv))).2.2
  let δ := min (min d₀ d₁) (min dm (r/2))
  have hδ : 0 < δ := lt_min (lt_min hd₀ hd₁) (lt_min hdm (by positivity))
  have hδ₀ : δ ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁ : δ ≤ d₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδm : δ ≤ dm := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ < r := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hL' := regular_mono le_rfl le_rfl hδr.le hL
  have hR' := regular_mono le_rfl le_rfl hδr.le hR
  have hB₀' := regular_mono le_rfl le_rfl hδ₀ hB₀
  have hB₁' := regular_mono le_rfl le_rfl hδ₁ hB₁
  have hM' : EdgeRegularOn M A (a+e/8) (b-e/8) δ :=
    regular_mono (by linarith) (by linarith) hδm hM
  obtain ⟨F₀,hF₀,hF₀L,hF₀B⟩ :=
    glue_adjacent (by linarith) (by linarith) (by linarith) hδ hL' hB₀' (by
      intro p hp
      have hcut : transition a e p.1 = 0 := transition_zero he hp.1.1.2.le
      have hpw : p ∈ edgeBand (a-e) (a+e) r :=
        band_mono (by linarith) (by linarith) hδr.le hp.2
      exact ((hB₀C p hcut).trans (hCL hpw)).symm)
  obtain ⟨F₁,hF₁,hF₁F₀,hF₁M⟩ :=
    glue_adjacent (by linarith) (by linarith) (by linarith) hδ hF₀ hM' (by
      intro p hp
      have hpB : p ∈ edgeBand (a-e/4) (a+e/4) δ :=
        ⟨⟨by linarith [hp.2.1.1],hp.1.1.2⟩,hp.1.2⟩
      exact (hF₀B hpB).trans (hB₀M p (transition_one he hp.2.1.1.le)))
  obtain ⟨F₂,hF₂,hF₂F₁,hF₂B⟩ :=
    glue_adjacent (by linarith) (by linarith) (by linarith) hδ hF₁ hB₁' (by
      intro p hp
      have hpM : p ∈ edgeBand (a+e/8) (b-e/8) δ :=
        ⟨⟨by linarith [hp.2.1.1],hp.1.1.2⟩,hp.1.2⟩
      have hcut : θ₁ p.1 = 1 := by
        simp [θ₁,transition_zero he hp.1.1.2.le]
      exact (hF₁M hpM).trans (hB₁M p hcut).symm)
  obtain ⟨P,hP,hPF₂,hPR⟩ :=
    glue_adjacent (by linarith) (by linarith) (by linarith) hδ hF₂ hR' (by
      intro p hp
      have hpB : p ∈ edgeBand (b-e/4) (b+e/4) δ :=
        ⟨⟨by linarith [hp.2.1.1],hp.1.1.2⟩,hp.1.2⟩
      have hpw : p ∈ edgeBand (b-e) (b+e) r :=
        band_mono (by linarith) (by linarith) hδr.le hpB
      have hcut : θ₁ p.1 = 0 := by
        simp [θ₁,transition_one he hp.2.1.1.le]
      exact (hF₂B hpB).trans ((hB₁C p hcut).trans (hCR hpw)))
  have hPL : EqOn P L (edgeBand s (a-e/8) δ) := by
    intro p hp
    have hp₀ := band_mono le_rfl (show a-e/8 ≤ a+e/4 by linarith) le_rfl hp
    have hp₁ := band_mono le_rfl (show a-e/8 ≤ b-e/8 by linarith) le_rfl hp
    have hp₂ := band_mono le_rfl (show a-e/8 ≤ b+e/4 by linarith) le_rfl hp
    exact (hPF₂ hp₂).trans ((hF₂F₁ hp₁).trans ((hF₁F₀ hp₀).trans (hF₀L hp)))
  have hPB₀ : EqOn P B₀ (edgeBand (a-e/4) (a+e/4) δ) := by
    intro p hp
    have h₀ : p ∈ edgeBand s (a+e/4) δ :=
      band_mono (by linarith) le_rfl le_rfl hp
    have h₁ : p ∈ edgeBand s (b-e/8) δ :=
      band_mono (by linarith) (by linarith) le_rfl hp
    have h₂ : p ∈ edgeBand s (b+e/4) δ :=
      band_mono (by linarith) (by linarith) le_rfl hp
    exact (hPF₂ h₂).trans ((hF₂F₁ h₁).trans ((hF₁F₀ h₀).trans (hF₀B hp)))
  have hPM : EqOn P M (edgeBand (a+e/8) (b-e/8) δ) := by
    intro p hp
    have h₁ : p ∈ edgeBand s (b-e/8) δ :=
      band_mono (by linarith) le_rfl le_rfl hp
    have h₂ : p ∈ edgeBand s (b+e/4) δ :=
      band_mono (by linarith) (by linarith) le_rfl hp
    exact (hPF₂ h₂).trans ((hF₂F₁ h₁).trans (hF₁M hp))
  have hPB₁ : EqOn P B₁ (edgeBand (b-e/4) (b+e/4) δ) := by
    intro p hp
    have h₂ : p ∈ edgeBand s (b+e/4) δ :=
      band_mono (by linarith) le_rfl le_rfl hp
    exact (hPF₂ h₂).trans (hF₂B hp)
  have hCentral (v : ℝ) (hv : v ∈ Ioo (a-e/4) (b+e/4)) :
      v ∈ Ioo (a-e/4) (a+e/4) ∨ v ∈ Ioo (a+e/8) (b-e/8) ∨
      v ∈ Ioo (b-e/4) (b+e/4) := by
    by_cases ha' : v < a+e/4
    · exact Or.inl ⟨hv.1,ha'⟩
    by_cases hb' : b-e/4 < v
    · exact Or.inr (Or.inr ⟨hb',hv.2⟩)
    exact Or.inr (Or.inl ⟨by linarith [le_of_not_gt ha'],by linarith [le_of_not_gt hb']⟩)
  have hGerm (F : ℝ × ℝ → X) {l' u' v : ℝ} (hv : v ∈ Ioo l' u')
      (hEq : EqOn P F (edgeBand l' u' δ)) :
      (fun p : ℝ × ℝ => Φ.symm (P p)) =ᶠ[𝓝 (v,0)] (fun p => Φ.symm (F p)) := by
    have hp : (v,0) ∈ edgeBand l' u' δ := ⟨hv,neg_lt_zero.mpr hδ,hδ⟩
    have hOpen : IsOpen (edgeBand l' u' δ) := isOpen_Ioo.prod isOpen_Ioo
    exact Filter.eventually_of_mem (hOpen.mem_nhds hp) (fun p hp' => congrArg Φ.symm (hEq hp'))
  refine ⟨δ,P,hδ,hδr,hP,hPL,hPR,N,hN,hNz,hNleft,hNright,?_,?_⟩
  · intro p hp
    rcases hCentral p.1 hp.1 with h₀ | hM' | h₁
    · have hpb : p ∈ edgeBand (a-e/4) (a+e/4) δ := ⟨h₀,hp.2⟩
      rw [hPB₀ hpb]
      exact hB₀Room p (band_mono le_rfl le_rfl hδ₀ hpb)
    · have hpm : p ∈ edgeBand (a+e/8) (b-e/8) δ := ⟨hM',hp.2⟩
      have hpM : p ∈ edgeBand x y dm := band_mono (by linarith) (by linarith) hδm hpm
      rw [hPM hpm]
      exact ⟨(hMread p hpM).2.1,hMSheet p hpM⟩
    · have hpb : p ∈ edgeBand (b-e/4) (b+e/4) δ := ⟨h₁,hp.2⟩
      rw [hPB₁ hpb]
      exact hB₁Room p (band_mono le_rfl le_rfl hδ₁ hpb)
  · intro v hv
    have hst : v ∈ Ioo s t := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hlu : v ∈ Ioo l u := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    refine ⟨?_,?_⟩
    · rw [hP.axis v hst,←(hγr v hlu).2.2]
      exact Φ.left_inv (haSource v hlu)
    · rcases hCentral v hv with h₀ | hM' | h₁
      · rw [(hGerm B₀ h₀ hPB₀).fderiv_eq]
        exact hB₀Jet v h₀
      · rw [(hGerm M hM' hPM).fderiv_eq]
        have hMtime : v ∈ Ioo x y := ⟨by linarith [hM'.1],by linarith [hM'.2]⟩
        exact congrArg Prod.snd (hMJet v hMtime)
      · rw [(hGerm B₁ h₁ hPB₁).fderiv_eq]
        exact hB₁Jet v h₁

end Poincare4D.ActualNativeWhitneyCompleteEdgeJet
#print axioms Poincare4D.ActualNativeWhitneyCompleteEdgeJet.nativeWhitneyCompleteEdgeJetTarget_holds
