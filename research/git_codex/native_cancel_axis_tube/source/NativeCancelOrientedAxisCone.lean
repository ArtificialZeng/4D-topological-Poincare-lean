import NativeCancelAxisCone

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
  {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}
namespace AxisData
variable (B : AxisData D F hp hq)

/-- The actual first (and, kq=1, unique) negative q-coordinate. -/
def qUq (y : Fin 5→ℝ) : ℝ :=
  negPart (D.chart q hq).hk y ⟨0,by have h := B.hkq;omega⟩

theorem continuous_qUq : Continuous B.qUq := by
  change Continuous (fun y : Fin 5→ℝ =>
    (ModelField.negPartL (D.chart q hq).hk y) ⟨0,by have h := B.hkq;omega⟩)
  exact (EuclideanSpace.proj (⟨0,by have h := B.hkq;omega⟩ : Fin (D.chart q hq).k)).continuous.comp
    (ModelField.negPartL (D.chart q hq).hk).continuous

def orientedTube (σ : ℝ) : Set (CappedCylinder (U:Set P)) :=
  nativeTransverseTube F hq B.lo B.hi (g q-B.ν) ∩
    {x | 0<σ*B.qUq (nativeTransverseCoordinates F hq (g q-B.ν) x)}

def orientedConeDomain (σ δ' : ℝ) : Set (CappedCylinder (U:Set P)) :=
  B.orientedTube σ ∩ (nativeTransverseZeta F hq (g q-B.ν)) ⁻¹' Metric.ball 0 δ'

theorem coordinates_axis (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    nativeTransverseCoordinates F hq (g q-B.ν) ((D.chart p hp).χ (ρ • B.axis))=B.u₀ := by
  unfold nativeTransverseCoordinates
  rw [B.pi_axis hg hρ,(D.chart q hq).χ.left_inv
    ((D.chart q hq).hsrc B.u₀ (B.u_mem.le.trans (D.hrm q hq).2))]

theorem isOpen_orientedTube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (σ : ℝ) :
    IsOpen (B.orientedTube σ) := by
  have hc : ContinuousOn (fun x => σ*B.qUq (nativeTransverseCoordinates F hq (g q-B.ν) x))
      (nativeTransverseTube F hq B.lo B.hi (g q-B.ν)) :=
    continuousOn_const.mul (B.continuous_qUq.comp_continuousOn
      (TransverseField.contMDiffOn_w F hq hg B.lo B.hi (g q-B.ν)).continuousOn)
  exact hc.isOpen_inter_preimage (TransverseField.isOpen_tube F hq hg B.lo B.hi (g q-B.ν)) isOpen_Ioi

theorem isOpen_orientedConeDomain (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (σ δ' : ℝ) :
    IsOpen (B.orientedConeDomain σ δ') := by
  exact ((TransverseField.contMDiffOn_ζ F hq hg B.lo B.hi (g q-B.ν)).continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (B.isOpen_orientedTube hg σ) Metric.isOpen_ball

theorem axis_mem_orientedConeDomain (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {σ δ' : ℝ} (hσu : 0<σ*B.qUq B.u₀) (hδ' : 0<δ')
    {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    (D.chart p hp).χ (ρ • B.axis)∈B.orientedConeDomain σ δ' := by
  refine ⟨⟨B.axis_mem_tube hg hρ,?_⟩,?_⟩
  · change 0<σ*B.qUq (nativeTransverseCoordinates F hq (g q-B.ν) _)
    rwa [B.coordinates_axis hg hρ]
  · change nativeTransverseZeta F hq (g q-B.ν) _∈Metric.ball 0 δ'
    rw [B.zeta_axis hg hρ]
    exact Metric.mem_ball_self hδ'

/-- Arbitrary open-neighborhood version of the actual p-chart cone control.
This auxiliary geometric lemma is instantiated below by a constructed O. -/
theorem cone_control_of_open {O : Set (CappedCylinder (U:Set P))} (hO : IsOpen O)
    (haxis : ∀ ρ∈Icc B.ρA B.ρB, (D.chart p hp).χ (ρ • B.axis)∈O)
    {δmax τmax : ℝ} (hδmax : 0<δmax) (hτmax : 0<τmax) :
    ∃ δ τ : ℝ, 0<δ ∧ δ<δmax ∧ 0<τ ∧ τ<τmax ∧ τ^2≤1/4 ∧ δ<B.ρA/2 ∧
      ∀ y : Fin 5→ℝ, B.ρA≤morseNorm 5 y → morseNorm 5 y≤B.ρB →
        B.perpSq y≤τ^2*B.axial y^2+2*δ^2 → -δ≤B.axial y → (D.chart p hp).χ y∈O := by
  let V : Set (Fin 5→ℝ) := Metric.ball 0 (D.chart p hp).R' ∩ (D.chart p hp).χ ⁻¹' O
  have hVo : IsOpen V :=
    ((D.chart p hp).χ.continuousOn.mono (D.chart p hp).hball).isOpen_inter_preimage Metric.isOpen_ball hO
  have haxisV : ∀ ρ∈Icc B.ρA B.ρB, ρ • B.axis∈V := by
    intro ρ hρ
    refine ⟨?_,haxis ρ hρ⟩
    apply mem_ball_of_morseNorm_lt
    rw [B.axis_radius_norm hρ]
    exact (hρ.2.trans_lt B.right).trans (D.rm_lt_R' p hp)
  let e : EuclideanSpace ℝ (Fin 5) := (EuclideanSpace.equiv (Fin 5) ℝ).symm B.axis
  let W : Set (EuclideanSpace ℝ (Fin 5)) := (EuclideanSpace.equiv (Fin 5) ℝ) ⁻¹' V
  have he : ‖e‖=1 := by change morseNorm 5 B.axis=1;exact B.axis_norm
  have hW : IsOpen W := hVo.preimage (EuclideanSpace.equiv (Fin 5) ℝ).continuous
  have haxisW : ∀ ρ∈Icc B.ρA B.ρB, ρ • e∈W := by
    intro ρ hρ
    change (EuclideanSpace.equiv (Fin 5) ℝ) (ρ • e)∈V
    simpa only [map_smul,e,ContinuousLinearEquiv.apply_symm_apply] using haxisV ρ hρ
  obtain ⟨Δ,T,hΔ,hT,hT1,hΔA,hcone⟩ := compact_axis_cone he B.rhoA_pos
    (B.base_bounds.1.trans B.base_bounds.2) hW haxisW
  let δ := min Δ (δmax/2)
  let τ := min T (τmax/2)
  have hδ : 0<δ := lt_min hΔ (by positivity)
  have hτ : 0<τ := lt_min hT (by positivity)
  have hδΔ : δ≤Δ := min_le_left _ _
  have hτT : τ≤T := min_le_left _ _
  have hδmax' : δ<δmax := (min_le_right _ _).trans_lt (by linarith)
  have hτmax' : τ<τmax := (min_le_right _ _).trans_lt (by linarith)
  have hτsq : τ^2≤T^2 := pow_le_pow_left₀ hτ.le hτT 2
  have hδsq : δ^2≤Δ^2 := pow_le_pow_left₀ hδ.le hδΔ 2
  refine ⟨δ,τ,hδ,hδmax',hτ,hτmax',hτsq.trans hT1,hδΔ.trans_lt hΔA,
    fun y hyA hyB hc ha => ?_⟩
  have hconebig : B.perpSq y≤T^2*B.axial y^2+2*Δ^2 :=
    hc.trans (by nlinarith [mul_le_mul_of_nonneg_right hτsq (sq_nonneg (B.axial y))])
  have habig : -Δ≤B.axial y := by linarith
  have hx := hcone ((EuclideanSpace.equiv (Fin 5) ℝ).symm y) hyA hyB hconebig habig
  have hyV : y∈V := by
    change (EuclideanSpace.equiv (Fin 5) ℝ) ((EuclideanSpace.equiv (Fin 5) ℝ).symm y)∈V at hx
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx
  exact hyV.2

/-- The hcone-domain consumer: actual oriented tube, actual zeta, and arbitrarily
small positive widths. The only orientation input is the real selected arm. -/
theorem exists_oriented_cone_control (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {σ δ' δmax τmax : ℝ} (_hσ : σ=1 ∨ σ=-1) (hσu : 0<σ*B.qUq B.u₀)
    (hδ' : 0<δ') (hδmax : 0<δmax) (hτmax : 0<τmax) :
    ∃ δ τ : ℝ, 0<δ ∧ δ<δmax ∧ 0<τ ∧ τ<τmax ∧ τ^2≤1/4 ∧ δ<B.ρA/2 ∧
      ∀ y : Fin 5→ℝ, B.ρA≤morseNorm 5 y → morseNorm 5 y≤B.ρB →
        B.perpSq y≤τ^2*B.axial y^2+2*δ^2 → -δ≤B.axial y →
        (D.chart p hp).χ y∈B.orientedConeDomain σ δ' :=
  B.cone_control_of_open (B.isOpen_orientedConeDomain hg σ δ')
    (fun ρ hρ => B.axis_mem_orientedConeDomain hg hσu hδ' hρ) hδmax hτmax

end AxisData
end Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
