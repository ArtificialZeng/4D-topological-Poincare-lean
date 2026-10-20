import NativeGradientFlowLaws

/-! Actual native flow transport on regular sub-bands. Proof calculations
reuse reference StripFlow with the genuinely constructed RelativeGradientFlow,
not its Boundaryless-only hardcoded flow. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
omit [T2Space P] in
theorem f_flow_le (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (x : CappedCylinder (U:Set P)) {t : ℝ} (ht : 0 ≤ t) :
    g (F.flow t x) ≤ g x := by
  have h := F.f_flow_antitone hf x ht
  simpa only [F.flow_zero] using h


omit [T2Space P] in
theorem sub_le_f_flow (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (x : CappedCylinder (U:Set P)) {t : ℝ} (ht : 0 ≤ t) :
    g x - t ≤ g (F.flow t x) := by
  have hd (s:ℝ) : HasDerivAt (fun u=>g (F.flow u x)+u)
      (dfV fiveModel g D.V (F.flow s x)+1) s :=
    (F.hasDerivAt_f_flow hf x s).add (hasDerivAt_id s)
  have hm : Monotone (fun s=>g (F.flow s x)+s) :=
    monotone_of_deriv_nonneg (fun s=>(hd s).differentiableAt) (fun s=>by
      rw [(hd s).deriv]
      have hlow : -1≤dfV fiveModel g D.V (F.flow s x) := (D.rate (F.flow s x)).1
      linarith)
  have h := hm ht
  simp only [F.flow_zero,add_zero] at h
  linarith


omit [T2Space P] in
theorem le_f_flow_of_nonpos (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (x : CappedCylinder (U:Set P)) {t : ℝ} (ht : t ≤ 0) :
    g x ≤ g (F.flow t x) := by
  have := F.f_flow_antitone  hf x ht
  simpa using this


omit [T2Space P] in
theorem f_flow_le_sub_of_nonpos (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (x : CappedCylinder (U:Set P)) {t : ℝ} (ht : t ≤ 0) :
    g (F.flow t x) ≤ g x - t := by
  have := F.sub_le_f_flow  hf (F.flow t x) (neg_nonneg.2 ht)
  rw [F.flow_neg_flow] at this
  linarith


omit [T2Space P] in
theorem f_flow_mem_uIcc (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (x : CappedCylinder (U:Set P)) (s : ℝ) :
    g (F.flow s x) ∈ uIcc (g x) (g x - s) := by
  rw [mem_uIcc]
  rcases le_or_gt 0 s with hs | hs
  · right; exact ⟨F.sub_le_f_flow hf x hs, F.f_flow_le hf x hs⟩
  · left; exact ⟨F.le_f_flow_of_nonpos hf x hs.le, F.f_flow_le_sub_of_nonpos hf x hs.le⟩


omit [T2Space P] in
theorem f_flow_mem_uIcc_of_mem_uIcc (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (x : CappedCylinder (U:Set P)) {s u : ℝ}
    (hu : u ∈ uIcc 0 s) : g (F.flow u x) ∈ uIcc (g x) (g (F.flow s x)) := by
  have hanti := F.f_flow_antitone  hf x
  rw [mem_uIcc] at hu ⊢
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    refine ⟨hanti h2, ?_⟩
    have := hanti h1
    simpa using this
  · left
    refine ⟨?_, hanti h1⟩
    have := hanti h2
    simpa using this


omit [T2Space P] in
theorem f_flow_eq_sub_neg (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {x : CappedCylinder (U:Set P)} {T : ℝ} (hT : 0 ≤ T)
    (hstay : ∀ s ∈ Icc (-T) 0, F.flow s x ∈ D.unitRegion) :
    ∀ s ∈ Icc (-T) 0, g (F.flow s x) = g x - s := by
  set y := F.flow (-T) x with hy
  have hstay' : ∀ u ∈ Icc 0 T, F.flow u y ∈ D.unitRegion := by
    intro u hu
    rw [hy, F.add]
    exact hstay _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h := F.f_flow_eq_sub hf hstay'
  have hT' := h T (right_mem_Icc.2 hT)
  rw [hy, F.add, neg_add_cancel, F.flow_zero] at hT'
  intro s hs
  have hs' := h (s + T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hy, F.add, show -T + (s + T) = s by ring] at hs'
  rw [hs']
  linarith


omit [T2Space P] in
theorem f_flow_eq_sub_of_avoid_uIcc' (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {x : CappedCylinder (U:Set P)} {s : ℝ}
    (hx : g x ∈ Icc a b) (hs : g (F.flow s x) ∈ Icc a b)
    (havoid : ∀ u ∈ uIcc 0 s, ∀ p hp, F.flow u x ∉ D.smallBall p hp) :
    ∀ u ∈ uIcc 0 s, g (F.flow u x) = g x - u := by
  have hstay : ∀ u ∈ uIcc 0 s, F.flow u x ∈ D.unitRegion := fun u hu =>
    ⟨uIcc_subset_Icc hx hs (F.f_flow_mem_uIcc_of_mem_uIcc hf x hu), havoid u hu⟩
  rcases le_or_gt 0 s with h0 | h0
  · rw [uIcc_of_le h0] at hstay ⊢
    exact F.f_flow_eq_sub hf hstay
  · rw [uIcc_of_ge h0.le] at hstay ⊢
    have := F.f_flow_eq_sub_neg hf (T := -s) (by linarith) (by rwa [neg_neg])
    rwa [neg_neg] at this


omit [T2Space P] in
theorem f_flow_eq_sub_of_avoid_uIcc (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {x : CappedCylinder (U:Set P)} {T : ℝ}
    (hx : g x ∈ Icc a b) (hxT : g x - T ∈ Icc a b)
    (havoid : ∀ s ∈ uIcc 0 T, ∀ p hp, F.flow s x ∉ D.smallBall p hp) :
    ∀ s ∈ uIcc 0 T, g (F.flow s x) = g x - s := by
  have hstay : ∀ u ∈ uIcc 0 T, F.flow u x ∈ D.unitRegion := fun u hu =>
    ⟨uIcc_subset_Icc hx hxT (uIcc_subset_uIcc left_mem_uIcc (by
      rw [mem_uIcc] at hu ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; constructor <;> linarith
      · left; constructor <;> linarith) (F.f_flow_mem_uIcc hf x u)), havoid u hu⟩
  rcases le_or_gt 0 T with h0 | h0
  · rw [uIcc_of_le h0] at hstay ⊢
    exact F.f_flow_eq_sub hf hstay
  · rw [uIcc_of_ge h0.le] at hstay ⊢
    have := F.f_flow_eq_sub_neg hf (T := -T) (by linarith) (by rwa [neg_neg])
    rwa [neg_neg] at this


omit [T2Space P] in
theorem f_flow_eq_sub_of_levels (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {x : CappedCylinder (U:Set P)} {T : ℝ}
    (hx : g x ∈ Icc a b) (hxT : g x - T ∈ Icc a b)
    (hU : ∀ y, g y ∈ uIcc (g x) (g x - T) → ∀ p hp, y ∉ D.smallBall p hp) :
    ∀ s ∈ uIcc 0 T, g (F.flow s x) = g x - s := by
  refine F.f_flow_eq_sub_of_avoid_uIcc hf hx hxT fun s hs => hU _ ?_
  refine uIcc_subset_uIcc left_mem_uIcc ?_ (F.f_flow_mem_uIcc hf x s)
  rw [mem_uIcc] at hs ⊢
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; constructor <;> linarith
  · left; constructor <;> linarith


end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
