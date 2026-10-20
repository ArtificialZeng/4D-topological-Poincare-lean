import ActualNativeGeneralPosition

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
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

def regularFlowDomain (c : ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | g x ∈ Ioo a b ∧ ∀ s ∈ uIcc 0 (g x - c), ∀ p hp, F.flow s x ∉ D.closedSmallBall p hp}

def π (c : ℝ) (x : (CappedCylinder (U:Set P))) : (CappedCylinder (U:Set P)) := F.flow (g x - c) x

theorem isOpen_regularFlowDomain (hf : Continuous g) (c : ℝ) : IsOpen (F.regularFlowDomain c) := by
  have hC : IsClosed D.closedSmallBalls := D.isClosed_closedSmallBalls
  set G : ℝ × (CappedCylinder (U:Set P)) → (CappedCylinder (U:Set P)) := fun q => F.flow (q.1 * (g q.2 - c)) q.2 with hG
  have hGc : Continuous G := by
    have h1 : Continuous (fun q : ℝ × (CappedCylinder (U:Set P)) => (q.1 * (g q.2 - c), q.2)) :=
      (continuous_fst.mul ((hf.comp continuous_snd).sub continuous_const)).prodMk continuous_snd
    exact F.smooth.continuous.comp h1
  have hΩ : F.regularFlowDomain c = {x | g x ∈ Ioo a b} ∩
      {x | ∀ l ∈ Icc (0 : ℝ) 1, G (l, x) ∉ D.closedSmallBalls} := by
    ext x
    simp only [regularFlowDomain, mem_inter_iff, mem_ofPred_eq, D.notMem_closedSmallBalls_iff]
    exact and_congr_right fun _ =>
      forall_mem_uIcc_zero_iff (P := fun s => ∀ p hp, F.flow s x ∉ D.closedSmallBall p hp)
  rw [hΩ]
  refine (isOpen_Ioo.preimage hf).inter ?_
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hsub : Icc (0 : ℝ) 1 ×ˢ {x} ⊆ G ⁻¹' D.closedSmallBallsᶜ := by
    rintro ⟨l, x'⟩ ⟨hl, hx'⟩
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact hx l hl
  obtain ⟨u, v, -, hv, hsu, hxv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hC.isOpen_compl.preimage hGc) hsub
  exact ⟨v, fun x' hx' l hl => huv ⟨hsu hl, hx'⟩, hv, hxv rfl⟩

omit [T2Space P] in
theorem contMDiff_π (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (c : ℝ) : ContMDiff fiveModel fiveModel ∞ (F.π c) := by
  have h1 : ContMDiff fiveModel (𝓘(ℝ, ℝ).prod fiveModel) ∞ (fun x => (g x - c, x)) :=
    (hf.sub contMDiff_const).prodMk contMDiff_id
  exact F.smooth.comp h1

omit [T2Space P] in
theorem continuous_π (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (c : ℝ) : Continuous (F.π c) :=
  (F.contMDiff_π hf c).continuous



omit [T2Space P] in
theorem f_flow_eq_sub_of_mem_regularFlowDomain (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ} (hc : c ∈ Icc a b) {x : (CappedCylinder (U:Set P))}
    (hx : x ∈ F.regularFlowDomain c) : ∀ s ∈ uIcc 0 (g x - c), g (F.flow s x) = g x - s :=
  F.f_flow_eq_sub_of_avoid_uIcc hf ⟨hx.1.1.le, hx.1.2.le⟩ (by rwa [sub_sub_cancel])
    fun s hs p hp hmem => hx.2 s hs p hp (D.smallBall_subset_closedSmallBall p hp hmem)

omit [T2Space P] in
theorem f_π (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ} (hc : c ∈ Icc a b) {x : (CappedCylinder (U:Set P))} (hx : x ∈ F.regularFlowDomain c) :
    g (F.π c x) = c := by
  have := F.f_flow_eq_sub_of_mem_regularFlowDomain hf hc hx _ right_mem_uIcc
  rw [π, this]; ring

omit [T2Space P] in
theorem π_notMem_closedSmallBall {c : ℝ} {x : (CappedCylinder (U:Set P))} (hx : x ∈ F.regularFlowDomain c) (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) :
    F.π c x ∉ D.closedSmallBall p hp :=
  hx.2 _ right_mem_uIcc p hp

omit [T2Space P] in
theorem π_mem_regularFlowDomain (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ} (hc : c ∈ Ioo a b) {x : (CappedCylinder (U:Set P))}
    (hx : x ∈ F.regularFlowDomain c) : F.π c x ∈ F.regularFlowDomain c := by
  have hπ : g (F.π c x) = c := F.f_π hf ⟨hc.1.le, hc.2.le⟩ hx
  refine ⟨by rw [hπ]; exact hc, fun s hs p hp => ?_⟩
  rw [hπ, sub_self, uIcc_self, mem_singleton_iff] at hs
  rw [hs, F.flow_zero]
  exact F.π_notMem_closedSmallBall hx p hp

omit [T2Space P] in
theorem π_eq_self_of_level {c : ℝ} {x : (CappedCylinder (U:Set P))} (hx : g x = c) : F.π c x = x := by
  rw [π, hx, sub_self, F.flow_zero]

omit [T2Space P] in
theorem π_flow (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ} (hc : c ∈ Icc a b)
    (hcU : ∀ p hp, ∀ y ∈ D.smallBall p hp, g y ≠ c) {x : (CappedCylinder (U:Set P))} {s : ℝ} (hx : x ∈ F.regularFlowDomain c)
    (hs : F.flow s x ∈ F.regularFlowDomain c) : F.π c (F.flow s x) = F.π c x := by
  have h1 : g (F.π c x) = c := F.f_π hf hc hx
  have h2 : g (F.π c (F.flow s x)) = c := F.f_π hf hc hs
  have hcU' : ∀ y, g y = c → dfV fiveModel g D.V y = -1 := fun y hy => D.dfV_eq_neg_one_of_level hc hcU hy
  unfold π at h1 h2 ⊢
  rw [F.add] at h2 ⊢
  rw [F.flow_level_unique hf hcU' h2 h1]

omit [T2Space P] in
theorem flow_mem_regularFlowDomain (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ} {x : (CappedCylinder (U:Set P))} {s : ℝ}
    (hx : x ∈ F.regularFlowDomain c) (hs : g (F.flow s x) ∈ Ioo a b)
    (havoid : ∀ u ∈ uIcc 0 s, ∀ p hp, F.flow u x ∉ D.closedSmallBall p hp) :
    F.flow s x ∈ F.regularFlowDomain c := by
  have hfs : ∀ u ∈ uIcc 0 s, g (F.flow u x) = g x - u :=
    F.f_flow_eq_sub_of_avoid_uIcc' hf ⟨hx.1.1.le, hx.1.2.le⟩ ⟨hs.1.le, hs.2.le⟩
      fun u hu p hp hm => havoid u hu p hp (D.smallBall_subset_closedSmallBall p hp hm)
  have hfs' := hfs s right_mem_uIcc
  refine ⟨hs, fun u hu p hp => ?_⟩
  rw [F.add]
  rw [hfs'] at hu
  have hmem : s + u ∈ uIcc s (g x - c) := by
    rw [mem_uIcc] at hu ⊢
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  rcases uIcc_subset_uIcc_union_uIcc (b := 0) hmem with h | h
  · rw [uIcc_comm] at h
    exact havoid _ h p hp
  · exact hx.2 _ h p hp

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
