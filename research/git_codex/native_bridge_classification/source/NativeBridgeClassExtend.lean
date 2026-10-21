import NativeBridgeClassBase
import NativeUniformExit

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

theorem exists_f_flow_lt_of_mem_nativeCaptured {r : CappedCylinder (U:Set P)} {hr : r ∈ crit} {x : CappedCylinder (U:Set P)}
    (hx : x ∈ F.nativeCaptured r hr) {η : ℝ} (hη : 0 < η) : ∃ T, g (F.flow T x) < g r + η := by
  have hρ : 0 < min (Real.sqrt η) (D.rm r hr) := lt_min (Real.sqrt_pos.2 hη) (D.rm_pos r hr)
  obtain ⟨T, hT⟩ := F.nativeCaptured_eventually_small hx hρ
  obtain ⟨z, ⟨hz1, hz2⟩, hzT⟩ := hT T le_rfl
  refine ⟨T, ?_⟩
  have hzrm : morseNorm 5 z < D.rm r hr := hz1.trans_le (min_le_right _ _)
  have hzη : morseNorm 5 z < Real.sqrt η := hz1.trans_le (min_le_left _ _)
  have hzsq : morseNorm 5 z ^ 2 < η := (Real.lt_sqrt (ModelField.morseNorm_nonneg z)).1 hzη
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk z
  rw [hz2, norm_zero] at hsq
  rw [← hzT, (D.chart r hr).hnorm z (hzrm.le.trans (D.hrm r hr).2), morseNormalForm_split, hz2,
    norm_zero]
  nlinarith

theorem IsClassFun.extend (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {ε : ℝ} (hε : 0 < ε)
    {cls : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P))}
    {r : CappedCylinder (U:Set P)} {hr : r ∈ crit} (hεr : 8 * ε < D.rm r hr ^ 2) (hk : 1 ≤ (D.chart r hr).k) (hcls : IsClassFun F cls (g r))
    {v : Option (CappedCylinder (U:Set P))} (hv : ∀ w ∈ (D.chart r hr).χ '' (D.chart r hr).leftModelSphere ε, cls w = v)
    {c : ℝ} (hc : ∀ r' hr', 1 ≤ (D.chart r' hr').k → g r' < c → g r' < g r ∨ r' = r) :
    ∃ cls', IsClassFun F cls' c := by
  classical
  have hkr : (D.chart r hr).k ≠ 0 := by omega
  have hpr : ∀ p (hp : p ∈ crit), (D.chart p hp).k = 0 → p ≠ r := fun p hp hkp h =>
    hkr (by subst h; exact hkp)
  set d := D.chart r hr with hd
  set cls' : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P)) := fun x => if x ∈ F.nativeCaptured r hr then v else cls x with hcls'
  have hmem : ∀ x ∈ F.nativeCaptured r hr, cls' x = v := fun x hx => by
    simp only [hcls', ite_eq_left hx]
  have hnot : ∀ x ∉ F.nativeCaptured r hr, cls' x = cls x := fun x hx => by
    simp only [hcls', ite_eq_right hx]
  have hgr : g r < b := (D.f_mem_Ioo r hr).2
  have hglow : ∀ x t, cls' (F.flow t x) = cls' x := by
    intro x t
    by_cases hx : x ∈ F.nativeCaptured r hr
    · rw [hmem _ hx, hmem _ ((F.flow_mem_nativeCaptured_iff x t).2 hx)]
    · rw [hnot _ hx, hnot _ (fun h => hx ((F.flow_mem_nativeCaptured_iff x t).1 h)), hcls.flow_eq]
  have hA : ∀ w ∈ d.χ '' d.leftModelSphere ε, ∀ᶠ y in 𝓝 w, cls' y = v := by
    intro w hw
    have hgw : g w < g r := by
      obtain ⟨y, hy, rfl⟩ := hw
      rw [d.f_chart_of_mem_leftModelSphere (by
        have := pow_le_pow_left₀ (D.rm_pos r hr).le (D.hrm r hr).2 2
        nlinarith [sq_nonneg (D.rm r hr)]) hy]
      linarith
    have hloc : ∀ᶠ y in 𝓝 w, cls y = cls w := by
      apply hcls.locallyConstant
      rcases F.leftSphere_terminal hg hε hr hεr hw with hb | ⟨r', hr', -, hlt, hc'⟩
      · exact Or.inl hb
      · rcases Nat.eq_zero_or_pos (D.chart r' hr').k with hk0 | hk1
        · exact Or.inr (Or.inl ⟨r', hr', hk0, by rwa [← F.nativeCaptured_index_zero_eq_basin hk0]⟩)
        · exact Or.inr (Or.inr ⟨r', hr', hk1, hlt, hc'⟩)
    have hlt : ∀ᶠ y in 𝓝 w, g y < g r := (hg.continuous.tendsto w).eventually (gt_mem_nhds hgw)
    filter_upwards [hloc, hlt] with y hy hy'
    have hy'' : y ∉ F.nativeCaptured r hr :=
      F.notMem_nativeCaptured_of_f_flow_lt hg (t := 0) (by rwa [F.flow_zero])
    rw [hnot _ hy'', hy, hv w hw]
  set O : Set (CappedCylinder (U:Set P)) := {w | ∀ᶠ y in 𝓝 w, cls' y = v} with hU
  have hUopen : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hUS : F.leftSphere r hr ε (g r - ε) ⊆ O := by
    intro w hw
    obtain ⟨z,hz,heq⟩ := hw
    rw [sub_self,F.flow_zero] at heq
    exact hA w (heq ▸ hz)
  have hUv : ∀ w ∈ O, cls' w = v := fun w hw => hw.self_of_nhds
  obtain ⟨ρ, hρ, hρU⟩ := F.exists_uniform_exit hg r hr hε hεr hUopen hUS
  set ρ' := min ρ (D.rm r hr) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (D.rm_pos r hr)
  have hB : ∀ y, morseNorm 5 y < ρ' → cls' (d.χ y) = v := by
    intro y hy
    by_cases hu : negPart d.hk y = 0
    · apply hmem
      refine ⟨0,?_⟩
      rw [F.flow_zero]
      exact ⟨y,⟨hy.trans_le (min_le_right _ _),hu⟩,rfl⟩
    · obtain ⟨t, -, htU, -⟩ := hρU y (hy.trans_le (min_le_left _ _)) hu
      rw [← hglow _ t]
      exact hUv _ htU
  have hC : ∀ x ∈ F.nativeCaptured r hr, ∀ᶠ y in 𝓝 x, cls' y = cls' x := by
    intro x hx
    rw [hmem _ hx]
    obtain ⟨T, hT⟩ := F.nativeCaptured_eventually_small hx hρ'
    have hO : IsOpen (d.χ '' {y | morseNorm 5 y < ρ'}) :=
      d.isOpen_image_of_lt ((min_le_right _ _).trans (D.rm_lt_R' r hr).le)
    have hxT : F.flow T x ∈ d.χ '' {y | morseNorm 5 y < ρ'} :=
      image_mono (fun z hz => hz.1) (hT T le_rfl)
    have hev : ∀ᶠ y in 𝓝 x, F.flow T y ∈ d.χ '' {y | morseNorm 5 y < ρ'} :=
      ((F.continuous_flow T).tendsto x).eventually (hO.eventually_mem hxT)
    filter_upwards [hev] with y hy
    obtain ⟨z, hz, hzy⟩ := hy
    rw [← hglow y T, ← hzy]
    exact hB z hz
  have hbot' : ∀ x ∈ F.bottom, cls' x = none := fun x hx => by
    rw [hnot _ (Set.disjoint_left.1 (F.disjoint_bottom_nativeCaptured hg r hr) hx), hcls.bottom_eq x hx]
  have hbas' : ∀ p hp, (D.chart p hp).k = 0 → ∀ x ∈ F.indexZeroBasin p hp, cls' x = some p := by
    intro p hp hkp x hx
    rw [hnot _ (Set.disjoint_left.1 (F.disjoint_indexZeroBasin_nativeCaptured hkp (hpr p hp hkp)) hx),
      hcls.basin_eq p hp hkp x hx]
  refine ⟨cls', ⟨hbot', hbas', hglow, ?_⟩⟩
  intro x hx
  rcases hx with hb | ⟨p, hp, hkp, hbas⟩ | ⟨r', hr', hk', hlt', hc'⟩
  · filter_upwards [(F.isOpen_bottom hg.continuous).eventually_mem hb] with y hy
    rw [hbot' y hy, hbot' x hb]
  · filter_upwards [(F.isOpen_indexZeroBasin p hp).eventually_mem hbas] with y hy
    rw [hbas' p hp hkp y hy, hbas' p hp hkp x hbas]
  · rcases hc r' hr' hk' hlt' with hlt | rfl
    · have hloc := hcls.locallyConstant x (Or.inr (Or.inr ⟨r', hr', hk', hlt, hc'⟩))
      obtain ⟨T, hT⟩ := F.exists_f_flow_lt_of_mem_nativeCaptured hc' (η := g r - g r') (by linarith)
      have hT' : g (F.flow T x) < g r := by linarith
      have hev : ∀ᶠ y in 𝓝 x, g (F.flow T y) < g r :=
        ((hg.continuous.comp (F.continuous_flow T)).tendsto x).eventually (gt_mem_nhds hT')
      filter_upwards [hloc, hev] with y hy hy'
      rw [hnot _ (F.notMem_nativeCaptured_of_f_flow_lt hg hy'),
        hnot _ (F.notMem_nativeCaptured_of_f_flow_lt hg hT'), hy]
    · exact hC x hc'

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
