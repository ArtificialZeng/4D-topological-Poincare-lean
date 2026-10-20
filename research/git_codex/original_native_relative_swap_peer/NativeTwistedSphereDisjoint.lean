import NativeTwistedSpheres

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
variable {D:GradientLikeStrip fiveModel g a b crit}
  (F:RelativeGradientFlow D) {p:CappedCylinder (U:Set P)} {hp:p∈crit} {η ρ:ℝ}
  {z:EuclideanSpace ℝ (Fin (D.chart p hp).k)}
  (hf:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hη:0<η) (hρ:0<ρ)
  (hsupp:2*η+18*ρ^2/η<(D.chart p hp).R^2) (hηrm:η≤D.rm p hp^2)
  (hr₀η:4*(D.chart p hp).r₀^2<η)
  (Ft:RelativeGradientFlow (twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
    hf hη hρ hsupp hηrm hr₀η))

/-- Genuine actual common-level sphere disjointness. The input z is an
actual Sard witness for F, the perturbed flow Ft is the actual native flow,
and no Boundaryless-W or desired sphere-disjointness premise is used. -/
theorem disjoint_spheres_twisted {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) {ε c : ℝ} (hε : 0 < ε) (hεη : ε ≤ η / 2)
    (hr₀ε : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε) (hz : ‖z‖ ≤ ρ)
    (hB : 2 * η + ρ ^ 2 / ε < D.rm p hp ^ 2) (hεq : 2 * ε ≤ (D.chart q hq).R ^ 2)
    (hc : g p + η < c) (hcq : c < g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + η) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp')
    (hzF : z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp) :
    Disjoint (Ft.rightSphere p hp ε c)
      (Ft.leftSphere q hq ε c) := by
  have hqb : g q < b := (D.f_mem_Ioo q hq).2
  rw [leftSphere_twisted (F:=F) (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hq hεq hc hcq.le]
  refine Set.disjoint_left.2 fun x hxR hxL => ?_
  have hxR' := rightSphere_twisted_subset (F:=F) (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hε hεη hr₀ε hz hB hc
    (by linarith) (fun y hy => hlev y ⟨hy.1, by linarith [hy.2]⟩) hxR
  obtain ⟨_, ⟨y₁, ⟨hy₁S, hy₁nf, hy₁J⟩, rfl⟩, rfl⟩ := hxR'
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hx⟩ := hxL
  obtain ⟨hw0, hsp⟩ := (D.chart q hq).sphereParam_of_mem hε hy₂
  have hy₁R : morseNorm 5 y₁ < (D.chart p hp).R := by
    have := lt_of_pow_lt_pow_left₀ 2 (D.rm_pos p hp).le
      (lt_of_le_of_lt (show morseNorm 5 y₁ ^ 2 ≤ _ from hy₁S) hB)
    exact this.trans_le (D.hrm p hp).2
  have hland : F.landing p hq ε c η ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ)
      (negPart (D.chart q hq).hk y₂)) = (D.chart p hp).χ y₁ := by
    unfold RelativeGradientFlow.landing
    rw [hsp, hx, F.add, show g p + η - c + (c - (g p + η)) = 0 by ring, F.flow_zero]
  apply hzF
  refine ⟨_, ⟨hw0, ?_⟩, ?_⟩
  · change F.landing p hq ε c η _ ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < (D.chart p hp).R}
    rw [hland]
    exact ⟨y₁, hy₁R, rfl⟩
  · unfold RelativeGradientFlow.sardMap
    rw [hland, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y₁ hy₁R.le)]
    exact hy₁J


end Poincare4D.NativeRelativeCriticalSwap
