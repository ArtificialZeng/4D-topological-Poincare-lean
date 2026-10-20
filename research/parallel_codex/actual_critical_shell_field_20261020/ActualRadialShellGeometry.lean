import OriginalRadialShellField

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalShellField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ProperCobordism NativeComparisonTransport
open CountableMorseSupplier ActualSmoothMorseNormalProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem actualShell_coordinates (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ actualShell Dq) :
    x ∈ Dq.χ.target ∧ Dq.χ.symm x ∈ modelShell Dq := by
  obtain ⟨y,hy,rfl⟩ := hx
  constructor
  · exact Dq.χ.map_source (modelShell_subset_source Dq hy)
  · simpa only [Dq.χ.left_inv (modelShell_subset_source Dq hy)] using hy

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem actualShell_subset_smoothImage (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    actualShell Dq ⊆ Dq.χ '' Metric.ball 0 Dq.smoothRadius := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,by simpa only [Metric.mem_ball,dist_zero_right] using norm_lt_smoothRadius Dq hy.1,rfl⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem native_contMDiffAt_inverseChart (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ actualShell Dq) :
    ContMDiffAt nativeModel 𝓘(ℝ,MorseModel 5) ∞ Dq.χ.symm x := by
  have hχ := (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left
    (I:=nativeModel)).mp Dq.symm_contMDiffOn
  exact hχ.contMDiffAt (mem_of_superset ((isOpen_actualShell Dq).mem_nhds hx)
    (actualShell_subset_smoothImage Dq))

/-- A genuine local field on the ORIGINAL ambient W, smooth on the explicit
open chart shell. No replacement field or desired smoothness certificate is input. -/
theorem contMDiffAt_actualRadialField (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ actualShell Dq) :
    ContMDiffAt nativeModel nativeModel.tangent ∞
      (fun z => (⟨z,chartRadialField Dq z⟩ : TangentBundle nativeModel _)) x := by
  have hc := actualShell_coordinates Dq hx
  have h := (contMDiffAt_chartRadialSection Dq hc.2).comp x
    (native_contMDiffAt_inverseChart Dq hx)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_actualShell Dq).mem_nhds hx] with z hz
  change (⟨z,chartRadialField Dq z⟩ : TangentBundle nativeModel _) =
    ⟨Dq.χ (Dq.χ.symm z),chartRadialField Dq (Dq.χ (Dq.χ.symm z))⟩
  rw [Dq.χ.right_inv (actualShell_coordinates Dq hz).1]

theorem contMDiffOn_actualRadialField (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun z => (⟨z,chartRadialField Dq z⟩ : TangentBundle nativeModel _)) (actualShell Dq) :=
  fun _ hx => (contMDiffAt_actualRadialField Dq hx).contMDiffWithinAt

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem original_dg_actualRadialField (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ actualShell Dq) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (chartRadialField Dq x) : ℝ) = 1 := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact original_dg_chartRadialField D₀ Dq hy

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- SAME original inverse coordinates recover the precise radial vector. -/
theorem inverseChart_radialField (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {y : MorseModel 5} (hy : y ∈ modelShell Dq) :
    mfderiv nativeModel 𝓘(ℝ,MorseModel 5) Dq.χ.symm (Dq.χ y)
      (chartRadialField Dq (Dq.χ y)) = modelRadialField two_le_five y := by
  rw [chartRadialField_apply_chart Dq hy]
  have hcomp := mfderiv_comp y
    ((native_contMDiffAt_inverseChart Dq ⟨y,hy,rfl⟩).mdifferentiableAt (by simp))
    ((native_contMDiffAt_chart Dq hy).mdifferentiableAt (by simp))
  have heq : (Dq.χ.symm ∘ Dq.χ) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_modelShell Dq).mem_nhds hy] with z hz
    exact Dq.χ.left_inv (modelShell_subset_source Dq hz)
  have h1 : mfderiv 𝓘(ℝ,MorseModel 5) 𝓘(ℝ,MorseModel 5) (Dq.χ.symm ∘ Dq.χ) y =
      fderiv ℝ (Dq.χ.symm ∘ Dq.χ) y := mfderiv_eq_fderiv
  have h2 : fderiv ℝ (Dq.χ.symm ∘ Dq.χ) y = ContinuousLinearMap.id ℝ (MorseModel 5) := by
    rw [heq.fderiv_eq,fderiv_id]
  exact DFunLike.congr_fun ((hcomp.symm.trans h1).trans h2) (modelRadialField two_le_five y)

/-- The actual radius-squared observable, using the ORIGINAL inverse chart. -/
def actualRadiusSq (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    (x : CappedCylinder (U:Set P)) : ℝ := morseNorm 5 (Dq.χ.symm x)^2

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem original_dRadiusSq_actualRadialField
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ actualShell Dq) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (actualRadiusSq Dq) x (chartRadialField Dq x) : ℝ) = 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hQ : ContDiff ℝ ∞ (fun z : MorseModel 5 => morseNorm 5 z^2) := by
    simp_rw [morseNorm_sq_eq_negPart_add_posPart two_le_five]
    exact ((negPartCLM two_le_five).contDiff.norm_sq ℝ).add
      ((posPartCLM two_le_five).contDiff.norm_sq ℝ)
  have hcomp := mfderiv_comp (Dq.χ y)
    ((hQ.contMDiff _).mdifferentiableAt (by simp))
    ((native_contMDiffAt_inverseChart Dq ⟨y,hy,rfl⟩).mdifferentiableAt (by simp))
  have h1 : mfderiv 𝓘(ℝ,MorseModel 5) 𝓘(ℝ,ℝ) (fun z => morseNorm 5 z^2)
      (Dq.χ.symm (Dq.χ y)) = fderiv ℝ (fun z => morseNorm 5 z^2) (Dq.χ.symm (Dq.χ y)) :=
    mfderiv_eq_fderiv
  change mfderiv nativeModel 𝓘(ℝ,ℝ)
    ((fun z => morseNorm 5 z^2) ∘ Dq.χ.symm) (Dq.χ y) (chartRadialField Dq (Dq.χ y)) = 0
  rw [hcomp,ContinuousLinearMap.comp_apply,inverseChart_radialField Dq hy,h1,
    Dq.χ.left_inv (modelShell_subset_source Dq hy)]
  exact fderiv_morseNorm_sq_modelRadialField two_le_five hy.2

section OriginalJointFamily
open ProperJointHandles OriginalSmoothSphereTubes
variable {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- True native-interior geometry is internally supplied by the ORIGINAL
JointFamily q chart; no assumed shell-interior certificate is needed. -/
theorem joint_actualShell_native_interior
    (F : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x ∈ Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q = 2)
    {x : CappedCylinder (U:Set P)}
    (hx : x ∈ actualShell (indexTwoChart (F.interior.D q) hq)) :
    nativeModel.IsInteriorPoint x := by
  apply F.interior.interior q
  rw [←indexTwoChart_target_eq (F.interior.D q) hq]
  exact (actualShell_coordinates _ hx).1

end OriginalJointFamily
end Poincare4D.ActualCriticalShellField
