import B2SOriginalLowerAxialLocus

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalLowerModelTube X)

local notation "L" => lowerExtendedModelChart C B.sectionData.cp
local notation "dp" => lowerChart C
local notation "E" => lowerDirection X B.tail.T
local notation "A" => lowerArc X B.tail.T
local notation "Pv" => lowerPerp X B.tail.T
def lowerAxialVector : Fin 5 → ℝ := recombine (dp).hk 0 E
local notation "axial" => lowerAxialVector B

private def arcL : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ E).comp (ModelField.posPartL (dp).hk)

omit [T2Space P] in
private theorem arcL_apply (y : Fin 5 → ℝ) : arcL B y = A y := by
  simp only [arcL, lowerArc, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ModelField.posPartL_apply]
  exact real_inner_comm _ _

private def perpL : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (5 - (dp).k)) :=
  ModelField.posPartL (dp).hk - (arcL B).smulRight E

omit [T2Space P] in
private theorem perpL_apply (y : Fin 5 → ℝ) : perpL B y = Pv y := by
  simp only [perpL, lowerPerp, sub_apply, ContinuousLinearMap.smulRight_apply,
    ModelField.posPartL_apply, arcL_apply]

omit [T2Space P] in
theorem lowerModel_potential_add_arc_axis (η μ : ℝ) (y : Fin 5 → ℝ) :
    fderiv ℝ (fun z => lowerQuad X B.tail.T η z + μ * A z) y axial = μ := by
  let N := ModelField.negPartL (dp).hk
  let R := perpL B
  let F := arcL B
  have hfunc : (fun z => lowerQuad X B.tail.T η z + μ * A z) =
      fun z => (‖N z‖ ^ 2 - η * ‖R z‖ ^ 2) + μ * F z := by
    funext z
    simp only [N, R, F, lowerQuad, ModelField.negPartL_apply, perpL_apply, arcL_apply]
  rw [hfunc]
  have hD := ((N.hasFDerivAt (x := y)).norm_sq.sub
    ((R.hasFDerivAt (x := y)).norm_sq.const_mul η)).add
      ((F.hasFDerivAt (x := y)).const_mul μ)
  change fderiv ℝ (((fun z => ‖N z‖ ^ 2) - fun z => η * ‖R z‖ ^ 2) +
    fun z => μ * F z) y axial = μ
  rw [hD.fderiv]
  have hn : N axial = 0 := by simp [N, lowerAxialVector, ModelField.negPart_recombine]
  have hf : F axial = 1 := by
    change arcL B axial = 1
    rw [arcL_apply, lowerArc, lowerAxialVector, ModelField.posPart_recombine, real_inner_self_eq_norm_sq,
      B.tail.direction_unit]
    norm_num
  have hr : R axial = 0 := by
    change perpL B axial = 0
    rw [perpL, sub_apply, ContinuousLinearMap.smulRight_apply, ModelField.posPartL_apply,
      show arcL B axial = 1 from hf, one_smul, lowerAxialVector, ModelField.posPart_recombine, sub_self]
  simp [ContinuousLinearMap.comp_apply, hn, hr, hf]

/-- Along a tangent transported to the pure positive axial vector of this
original lower chart, only the linear axial term contributes. -/
theorem lowerTube_potential_add_arc_axis {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) (η μ : ℝ)
    {w : TangentSpace fiveModel x}
    (hw : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) L x w = axial) :
    mfderiv fiveModel 𝓘(ℝ,ℝ)
      (fun z => lowerTubePotential X B.sectionData B.tail η z + μ * lowerTubeArc B z) x w = μ := by
  let G := fun y => lowerQuad X B.tail.T η y + μ * A y
  have hg : DifferentiableAt ℝ G (L x) :=
    ((lowerQuad_contDiff X B.tail.T η).differentiable (by simp) (L x)).add
      (((lowerArc_contDiff B.tail.T (X := X)).differentiable (by simp) (L x)).const_mul μ)
  have hL := (B.extension_smooth.contMDiffAt
    ((isOpen_lowerExtendedModelDomain C B.sectionData.radius_le).mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hg.mdifferentiableAt hL
  rw [mfderiv_eq_fderiv] at h
  have he := DFunLike.congr_fun h w
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) (G ∘ L) x) w =
    fderiv ℝ G (L x) (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) L x w) at he
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) (G ∘ L) x) w = μ
  rw [hw] at he
  exact he.trans (lowerModel_potential_add_arc_axis B η μ (L x))

end Poincare4D.B2S
