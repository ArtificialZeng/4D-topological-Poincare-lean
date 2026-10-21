import NativeBridgeGlobalPath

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
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

/-! Genuine common-epsilon consumer parameterization; old source unchanged. -/

def nativeArmsAgreeAt (ε : ℝ) : Prop :=
  ∀ q hq (hk : (D.chart q hq).k=1),
    (∀ i, (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk
      ε i)∈F.bottom) ∨
    ∃ p hp,(D.chart p hp).k=0 ∧
      ∀ i,(D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk
        ε i)∈F.indexZeroBasin p hp

theorem IsClassFun.exists_const_leftSphere_at (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {ε : ℝ} (hε : 0 < ε) (hεr : ∀ r hr, 8 * ε < D.rm r hr ^ 2) (harms : F.nativeArmsAgreeAt ε) {cls : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P))} {r : CappedCylinder (U:Set P)} {hr : r ∈ crit}
    (hk : 1 ≤ (D.chart r hr).k) (hcls : IsClassFun F cls (g r)) :
    ∃ v, ∀ w ∈ (D.chart r hr).χ '' (D.chart r hr).leftModelSphere ε, cls w = v := by
  have hεr := hεr r hr
  set d := D.chart r hr with hd
  have hloc : ∀ w ∈ d.χ '' d.leftModelSphere ε, ∀ᶠ y in 𝓝 w, cls y = cls w := by
    intro w hw
    apply hcls.locallyConstant
    rcases F.leftSphere_terminal hg hε hr hεr hw with hb | ⟨r', hr', -, hlt, hc'⟩
    · exact Or.inl hb
    · rcases Nat.eq_zero_or_pos (D.chart r' hr').k with hk0 | hk1
      · exact Or.inr (Or.inl ⟨r', hr', hk0, by rwa [← F.nativeCaptured_index_zero_eq_basin hk0]⟩)
      · exact Or.inr (Or.inr ⟨r', hr', hk1, hlt, hc'⟩)
  rcases Nat.lt_or_ge d.k 2 with hk1 | hk2
  · have hk1' : d.k = 1 := by omega
    refine ⟨cls (d.χ (NativeBridgeArmGeometry.armPt d hk1' ε 0)), fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hw
    rcases NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere d hk1' hε hy with rfl | rfl
    · rfl
    · rcases harms r hr hk1' with h | ⟨p, hp, hkp, h⟩
      · rw [hcls.bottom_eq _ (h 1), hcls.bottom_eq _ (h 0)]
      · rw [hcls.basin_eq p hp hkp _ (h 1), hcls.basin_eq p hp hkp _ (h 0)]
  · have hrm0 := D.rm_pos r hr
    have hεR : 2 * ε ≤ d.R ^ 2 := by
      have := pow_le_pow_left₀ hrm0.le (D.hrm r hr).2 2
      linarith [hεr, pow_pos hrm0 2]
    have hpre : IsPreconnected (d.χ '' d.leftModelSphere ε) := by
      refine (NativeBridgeArmGeometry.isPreconnected_leftModelSphere d hk2 hε).image _ (d.χ.continuousOn.mono ?_)
      intro y hy
      exact d.hball (d.mem_ball_of_le (d.morseNorm_le_R_of_mem_leftModelSphere hεR hy))
    obtain ⟨y₀, hy₀⟩ := NativeBridgeArmGeometry.leftModelSphere_nonempty d (by omega) hε.le
    have hlc : IsLocallyConstant (fun z : (d.χ '' d.leftModelSphere ε) => cls z) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      exact continuousAt_subtype_val.eventually (hloc z z.2)
    have : PreconnectedSpace (d.χ '' d.leftModelSphere ε) :=
      isPreconnected_iff_preconnectedSpace.1 hpre
    exact ⟨cls (d.χ y₀), fun w hw =>
      hlc.apply_eq_of_preconnectedSpace ⟨w,hw⟩ ⟨d.χ y₀,y₀,hy₀,rfl⟩⟩

theorem exists_isClassFun_at (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hinj : InjOn g (crit : Set (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0 < ε) (hεr : ∀ r hr, 8 * ε < D.rm r hr ^ 2) (harms : F.nativeArmsAgreeAt ε) (c : ℝ) :
    ∃ cls, IsClassFun F cls c := by
  classical
  suffices key : ∀ N : ℕ, ∀ c : ℝ,
      (crit.attach.filter fun r => 1 ≤ (D.chart r.1 r.2).k ∧ g r.1 < c).card = N →
        ∃ cls, IsClassFun F cls c from key _ c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c hN
  set S := crit.attach.filter fun r => 1 ≤ (D.chart r.1 r.2).k ∧ g r.1 < c with hS
  rcases S.eq_empty_or_nonempty with hemp | hne
  · refine F.exists_isClassFun_base hg fun r hr hk hlt => ?_
    have : (⟨r, hr⟩ : {r // r ∈ crit}) ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hk, hlt⟩
    rw [hemp] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨r, hrS, hmax⟩ := S.exists_max_image (fun r => g r.1) hne
    obtain ⟨-, hk, hlt⟩ := Finset.mem_filter.1 hrS
    set S' := crit.attach.filter fun r' => 1 ≤ (D.chart r'.1 r'.2).k ∧ g r'.1 < g r.1 with hS'
    have hsub : S' ⊆ S := fun r' hr' => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr'
      exact Finset.mem_filter.2 ⟨h1, h2, h3.trans hlt⟩
    have hss : S' ⊂ S := by
      rw [Finset.ssubset_iff_of_subset hsub]
      exact ⟨r, hrS, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩
    have hcard := Finset.card_lt_card hss
    rw [hN] at hcard
    obtain ⟨cls, hcls⟩ := ih _ hcard (g r.1) rfl
    obtain ⟨v, hv⟩ := IsClassFun.exists_const_leftSphere_at F hg hε hεr harms hk hcls
    refine IsClassFun.extend F hg hε (hεr r.1 r.2) hk hcls hv fun r' hr' hk' hlt' => ?_
    have hmem : (⟨r', hr'⟩ : {r // r ∈ crit}) ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hk', hlt'⟩
    rcases (hmax _ hmem).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (hinj hr' r.2 h)

theorem exists_cls_at (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hinj : InjOn g (crit : Set (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0 < ε) (hεr : ∀ r hr, 8 * ε < D.rm r hr ^ 2) (harms : F.nativeArmsAgreeAt ε) :
    ∃ cls : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P)), (∀ x ∈ F.bottom, cls x = none) ∧
      (∀ p hp, (D.chart p hp).k = 0 → ∀ x ∈ F.indexZeroBasin p hp, cls x = some p) ∧
      (∀ x t, cls (F.flow t x) = cls x) ∧
      ∀ x, g x ∈ Icc a b → ∀ᶠ y in 𝓝 x, cls y = cls x := by
  obtain ⟨cls, hcls⟩ := F.exists_isClassFun_at hg hinj hε hεr harms b
  refine ⟨cls, hcls.bottom_eq, hcls.basin_eq, hcls.flow_eq, fun x hx => ?_⟩
  apply hcls.locallyConstant
  rcases F.terminal_classification hg hx with hb | ⟨r, hr, hc⟩
  · exact Or.inl hb
  · rcases Nat.eq_zero_or_pos (D.chart r hr).k with hk0 | hk1
    · exact Or.inr (Or.inl ⟨r, hr, hk0, by rwa [← F.nativeCaptured_index_zero_eq_basin hk0]⟩)
    · exact Or.inr (Or.inr ⟨r, hr, hk1, (D.f_mem_Ioo r hr).2, hc⟩)

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
