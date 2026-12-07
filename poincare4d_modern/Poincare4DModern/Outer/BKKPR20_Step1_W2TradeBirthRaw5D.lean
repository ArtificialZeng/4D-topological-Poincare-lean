import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthAssembly5D
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D

/-! Local 2/3 births in a prescribed regular wall-free region of the
actual strict source. The intermediate raw edit is not forced to be
self-indexed; its wall signs, new critical set, and surviving germs are
controlled exactly. -/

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

/-- The birth produces both Morse critical points, with no other new
critical points, and retains the original strict alternating wall signs.
The bottom attaching circle consists of actual integral curves converging
to the born index-two critical point. -/
theorem w2_exists_wallSafe_raw_birth23
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hW_reg : ∀ x ∈ W, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (hW_wall : ∀ x ∈ W, ∀ k, S.δ_wall k < |S.r_sm x.1-S.slabCut k|)
    {p₀ : CappedInterior U} (hp₀W : p₀∈W)
    {η : ℝ} (hη : 0<η)
    (hηlo : -(1/2:ℝ) ≤ S.F_self p₀.1-η)
    (hηhi : S.F_self p₀.1+η ≤ 11/2) :
    ∃ (e : OpenPartialHomeomorph (CappedInterior U) Euc5) (R ρ d rbot : ℝ)
      (K : Set (CappedInterior U)) (g : CappedInterior U → ℝ)
      (Y : SmoothVectorField 5 (CappedInterior U))
      (p₂ p₃ : CappedInterior U),
      0<R ∧ 0<ρ ∧ 0<d ∧ 0<rbot ∧ rbot<ρ ∧ ρ+ρ^2+12*d<R/2 ∧
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      Metric.closedBall (0:Euc5) R ⊆ e.target ∧
      e.symm '' Metric.closedBall (0:Euc5) R ⊆ W ∧
      K=e.symm '' Metric.closedBall (0:Euc5) (3*R/4) ∧ IsCompact K ∧ K⊆W ∧
      p₂=e.symm (localBirth23_p2 d) ∧ p₃=e.symm (localBirth23_p3 d) ∧
      p₂∈K ∧ p₃∈K ∧ p₂≠p₃ ∧
      ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ x, -(1/2:ℝ)<g x ∧ g x<11/2) ∧
      (∀ x∉K, g x=S.F_self x.1 ∧ Y.toFun x=S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 g x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∨ x=p₂ ∨ x=p₃) ∧
      (∀ x, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
        g =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val)) ∧
      (∀ y∈Metric.closedBall (0:Euc5) R, g (e.symm y)=S.F_self p₀.1+localBirth23Fun ρ d y) ∧
      (∀ y∈Metric.closedBall (0:Euc5) (R/2), chartVec e Y.toFun y=birthGradVF ρ d y) ∧
      (S.F_self p₀.1-η<g p₂ ∧ g p₂<g p₃ ∧ g p₃<S.F_self p₀.1+η) ∧
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        p₂∈φ.source ∧ φ p₂=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y∈φ.target, g (φ.symm y)=g p₂+morseQuad 2 5 y) ∧
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        p₃∈φ.source ∧ φ p₃=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y∈φ.target, g (φ.symm y)=g p₃+morseQuad 3 5 y) ∧
      (∀ x, 0≤Y.lieDeriv g x) ∧
      (∀ x, 0<Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) ∧
      HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y ∧
      (∀ θ : ℝ, ∃ γ : ℝ → CappedInterior U,
        γ 0=e.symm (mkEuc5 (rbot*Real.cos θ) (rbot*Real.sin θ) (-(ρ^2+7*d)) 0 0) ∧
        Y.IsIntegralCurve γ (Set.Ioi 0) ∧ ContinuousOn γ (Set.Ici 0) ∧
        (∀ t, 0≤t → γ t∈e.symm '' Metric.closedBall (0:Euc5) (R/2)) ∧
        Tendsto γ atTop (𝓝 p₂)) := by
  classical
  obtain ⟨e,R,ρ,d,rbot,K,g,Y,hR,hρ,hd,hrbot,hrρ,hbox,he,hcb,heW,hKeq,hK,hKW,
    hg,hgout,hYout,hmodel,hYmodel,hcritBall,hvals,hchart2,hchart3,hMorse,hnn,hpos,hatt⟩ :=
    exists_local_23_birth_in_regular_open_5d S.F_self_smooth_int S.X_self_nn S.X_self_pos
      ((S.X_self_pos p₀).mpr (hW_reg p₀ hp₀W)) hW_open hp₀W hη
  let p₂ := e.symm (localBirth23_p2 d)
  let p₃ := e.symm (localBirth23_p3 d)
  have hp₂ball : localBirth23_p2 d ∈ Metric.ball (0:Euc5) (R/2) := by
    rw [Metric.mem_ball,dist_zero_right]
    have hsq : ‖localBirth23_p2 d‖^2=(3*d/4)^2 := by rw [norm_sq_euc5];simp [localBirth23_p2]
    nlinarith [norm_nonneg (localBirth23_p2 d)]
  have hp₃ball : localBirth23_p3 d ∈ Metric.ball (0:Euc5) (R/2) := by
    rw [Metric.mem_ball,dist_zero_right]
    have hsq : ‖localBirth23_p3 d‖^2=(3*d/4)^2 := by rw [norm_sq_euc5];simp [localBirth23_p3]
    nlinarith [norm_nonneg (localBirth23_p3 d)]
  have hp₂K : p₂∈K := by rw [hKeq];exact ⟨_, Metric.closedBall_subset_closedBall (by linarith : R/2 ≤ 3*R/4) (Metric.ball_subset_closedBall hp₂ball),rfl⟩
  have hp₃K : p₃∈K := by rw [hKeq];exact ⟨_, Metric.closedBall_subset_closedBall (by linarith : R/2 ≤ 3*R/4) (Metric.ball_subset_closedBall hp₃ball),rfl⟩
  have hp₂c : IsCriticalPt 5 g p₂ := (hcritBall _ (Metric.ball_subset_ball (by linarith : R/2≤R) hp₂ball)).mpr (Or.inl rfl)
  have hp₃c : IsCriticalPt 5 g p₃ := (hcritBall _ (Metric.ball_subset_ball (by linarith : R/2≤R) hp₃ball)).mpr (Or.inr rfl)
  have hpneq : p₂≠p₃ := fun hh => hvals.2.1.ne (congrArg g hh)
  have hover (x : CappedInterior U) (hx : x∉K) : g =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val) :=
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) (fun z hz => hgout z hz)
  have hcrit (x : CappedInterior U) : IsCriticalPt 5 g x ↔
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∨ x=p₂ ∨ x=p₃ := by
    constructor
    · intro hx
      by_cases hxK : x∈K
      · rw [hKeq] at hxK
        obtain ⟨y,hy,rfl⟩ := hxK
        exact Or.inr (((hcritBall y (Metric.closedBall_subset_ball (by linarith : 3*R/4<R) hy)).mp hx).imp
          (congrArg e.symm) (congrArg e.symm))
      · exact Or.inl ((isCriticalPt_congr_of_eventuallyEq (hover x hxK)).mp hx)
    · rintro (hx|rfl|rfl)
      · have hxK : x∉K := fun hh => hW_reg x (hKW hh) hx
        exact (isCriticalPt_congr_of_eventuallyEq (hover x hxK)).mpr hx
      · exact hp₂c
      · exact hp₃c
  have hOld (x : CappedInterior U) (hx : IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) :
      g =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val) := hover x (fun hh => hW_reg x (hKW hh) hx)
  have hbounds := w2_raw_trade_height_bounds S K hK g hg hgout (fun x hx => by
    rcases (hcrit x).mp hx with hc|rfl|rfl
    · rw [(hOld x hc).eq_of_nhds]
      exact S.F_self_int_bounds x
    · exact ⟨hηlo.trans_lt hvals.1, hvals.2.1.trans (hvals.2.2.trans_le hηhi)⟩
    · exact ⟨hηlo.trans_lt (hvals.1.trans hvals.2.1),hvals.2.2.trans_le hηhi⟩)
  have hwalls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y := by
    refine ⟨fun n w hw => ?_,fun n w hw => ?_⟩
    · have hnot : w∉K := fun h => (not_lt_of_ge hw) (hW_wall w (hKW h) (2*n))
      change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (Y.toFun w)
      rw [hYout w hnot]
      exact S.X_self_walls.1 n w hw
    · have hnot : w∉K := fun h => (not_lt_of_ge hw) (hW_wall w (hKW h) (2*n+1))
      change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (Y.toFun w)<0
      rw [hYout w hnot]
      exact S.X_self_walls.2 n w hw
  exact ⟨e,R,ρ,d,rbot,K,g,Y,p₂,p₃,hR,hρ,hd,hrbot,hrρ,hbox,he,hcb,heW,hKeq,hK,hKW,
    rfl,rfl,hp₂K,hp₃K,hpneq,hg,hMorse S.F_self_isMorse,hbounds,fun x hx => ⟨hgout x hx,hYout x hx⟩,
    hcrit,hOld,hmodel,hYmodel,hvals,hchart2,hchart3,hnn,hpos,hwalls,hatt⟩

#print axioms w2_exists_wallSafe_raw_birth23
end Poincare4DModern.Outer
