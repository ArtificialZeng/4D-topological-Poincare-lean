import NativeIndexZeroBasinTube
import NativeGradientRegularTransport

/-! A height bound forces a point of the actual native index-zero basin
to have already entered the genuine model ball. This ports the first-exit
argument of Morse/Strip/Substrip.lean:99–157 to RelativeGradientFlow. -/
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
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
-- The reference helper lives in the unimported Boundaryless Isolate module.
-- Its scalar compactness proof requires no manifold or boundary hypothesis.
private theorem exists_first_time
    {K : Set (CappedCylinder (U:Set P))} (hK : IsClosed K)
    {γ : ℝ→CappedCylinder (U:Set P)} (hγ : Continuous γ)
    {t : ℝ} (h : ∃ s∈Icc 0 t, γ s∈K) :
    ∃ s₀∈Icc 0 t, γ s₀∈K ∧ ∀ s∈Ico 0 s₀, γ s∉K := by
  have hc : IsCompact {s | s∈Icc 0 t ∧ γ s∈K} :=
    isCompact_Icc.inter_right (hK.preimage hγ)
  obtain ⟨s₀,⟨hs₀I,hs₀K⟩,hmin⟩ := hc.exists_isLeast h
  refine ⟨s₀,hs₀I,hs₀K,fun s hs hsK => ?_⟩
  have := hmin ⟨⟨hs.1,hs.2.le.trans hs₀I.2⟩,hsK⟩
  linarith [hs.2]

/-- A point in the actual forward index-zero basin whose height lies below
the model-ball boundary is already in that same actual model ball. -/
theorem mem_modelBall_of_mem_indexZeroBasin
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p : CappedCylinder (U:Set P)} {hp : p∈crit} (hk : (D.chart p hp).k=0)
    {z : CappedCylinder (U:Set P)} (hz : z∈F.indexZeroBasin p hp)
    (hgz : 2*(g z-g p)<D.rm p hp^2) :
    z∈(D.chart p hp).χ '' {y | morseNorm 5 y<D.rm p hp} := by
  obtain ⟨s,hs,hmem⟩ := hz
  set d := D.chart p hp with hd
  set B := d.χ '' {y | morseNorm 5 y<D.rm p hp} with hB
  have hBo : IsOpen B := D.isOpen_modelBall p hp
  by_contra hzB
  set γ : ℝ→CappedCylinder (U:Set P) := fun u => F.flow (s-u) z with hγ
  have hγc : Continuous γ :=
    F.smooth.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hγs : γ s∈Bᶜ := by
    change F.flow (s-s) z∉B
    rw [sub_self,F.flow_zero]
    exact hzB
  obtain ⟨s₀,hs₀,hs₀K,hmin⟩ :=
    exists_first_time hBo.isClosed_compl hγc (t:=s) ⟨s,⟨hs,le_rfl⟩,hγs⟩
  have hs₀pos : 0<s₀ := by
    rcases hs₀.1.eq_or_lt with h | h
    · exfalso
      apply hs₀K
      change F.flow (s-s₀) z∈B
      rw [←h,sub_zero]
      exact hmem
    · exact h
  have hrm0 := D.rm_pos p hp
  set ρ := Real.sqrt (2*(g z-g p)) with hρ
  have hin : ∀ u∈Ico 0 s₀, γ u∈d.χ '' {y | morseNorm 5 y≤ρ} := by
    intro u hu
    have hB' : γ u∈B := not_not.1 (hmin u hu)
    obtain ⟨y,hy,hyγ⟩ := hB'
    refine ⟨y,?_,hyγ⟩
    have hgγ : g (γ u)≤g z := F.f_flow_le hg z (by linarith [hu.2,hs₀.2])
    have hgy : g (d.χ y)=g p+morseNorm 5 y^2/2 := by
      have hdk : d.k=0 := hk
      have hneg : negPart d.hk y=0 := by
        ext i
        have := i.isLt
        omega
      rw [d.hnorm y (hy.le.trans (D.hrm p hp).2),morseNormalForm_split,
        morseNorm_sq_eq_negPart_add_posPart d.hk,hneg,norm_zero]
      ring
    rw [←hyγ,hgy] at hgγ
    change morseNorm 5 y≤ρ
    rw [hρ]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hρrm : ρ<D.rm p hp := by
    rw [hρ,Real.sqrt_lt' hrm0]
    exact hgz
  have hK' : IsCompact (d.χ '' {y | morseNorm 5 y≤ρ}) :=
    d.isCompact_image_le (hρrm.trans (D.rm_lt_R' p hp))
  have hlim : γ s₀∈d.χ '' {y | morseNorm 5 y≤ρ} := by
    refine hK'.isClosed.mem_of_tendsto
      (hγc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio s₀))) ?_
    filter_upwards [Ico_mem_nhdsLT hs₀pos] with u hu using hin u hu
  exact hs₀K (image_mono (fun y hy => lt_of_le_of_lt hy hρrm) hlim)

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
