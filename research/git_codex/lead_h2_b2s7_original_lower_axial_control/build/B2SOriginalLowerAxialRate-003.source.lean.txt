import B2SOriginalLowerModelTube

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
local notation "ld" => lowerChart C
local notation "A" => lowerArc X B.tail.T

omit [T2Space P] in
theorem lowerArc_contDiff (T : ℝ) : ContDiff ℝ ∞ (lowerArc X T) := by
  have h : ContDiff ℝ ∞ (posPart (ld).hk) := (ModelField.posPartL (ld).hk).contDiff
  exact h.inner ℝ contDiff_const

/-- The original lower axial scalar, with the direction of the actual crossing. -/
def lowerTubeArc : W U → ℝ := A ∘ L

omit [T2Space P] in
theorem lowerTubeArc_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (lowerTubeArc B)
      (lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) :=
  (lowerArc_contDiff B.tail.T (X := X)).contMDiff.comp_contMDiffOn B.extension_smooth

/-- Exact original lower axial field rate on the extended lower domain. -/
theorem lowerTubeArc_rate {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) :
    dfV fiveModel (lowerTubeArc B) C.strip.V x =
      -(ModelField.theta (ld).r₀ (L x) * lowerTubeArc B x) := by
  have hL := (B.extension_smooth.contMDiffAt
    ((isOpen_lowerExtendedModelDomain C B.sectionData.radius_le).mem_nhds hx)).mdifferentiableAt (by simp)
  have hA := ((lowerArc_contDiff B.tail.T (X := X)).differentiable (by simp) (L x)).mdifferentiableAt
  have hc := mfderiv_comp x hA hL
  rw [mfderiv_eq_fderiv] at hc
  have he := DFunLike.congr_fun hc (C.strip.V x)
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) (A ∘ L) x) (C.strip.V x) =
    (fderiv ℝ A (L x)) ((mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) L x) (C.strip.V x)) at he
  rw [B.extension_field x hx] at he
  exact he.trans (lowerArc_model_deriv X B.tail.T (L x))

/-- The same rate with the original carrier's native model and transported fie(ld). -/
theorem lowerTubeArc_native_rate {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerTubeArc B) x) (toNativeField C.strip.V x) =
      -(ModelField.theta (ld).r₀ (L x) * lowerTubeArc B x) := by
  have hf := ((lowerTubeArc_smooth B).contMDiffAt
    ((isOpen_lowerExtendedModelDomain C B.sectionData.radius_le).mem_nhds hx)).mdifferentiableAt (by simp)
  have ht := ((modelChange U).contMDiff x).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) (lowerTubeArc B) x :=
    MDifferentiableAt.comp (g := lowerTubeArc B) x hf ht
  have hc : mfderiv fiveModel 𝓘(ℝ,ℝ) (lowerTubeArc B) x =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerTubeArc B) x).comp
        (mfderiv fiveModel nativeModel (modelChange U).symm x) :=
    mfderiv_comp x hn (((modelChange U).symm.contMDiff x).mdifferentiableAt (by simp))
  have he : dfV fiveModel (lowerTubeArc B) C.strip.V x =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerTubeArc B) x) (toNativeField C.strip.V x) :=
    DFunLike.congr_fun hc (C.strip.V x)
  exact he.symm.trans (lowerTubeArc_rate B hx)

theorem lowerTubeArc_rate_negative {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ)
    (hpos : 0 < lowerTubeArc B x) :
    dfV fiveModel (lowerTubeArc B) C.strip.V x < 0 := by
  rw [lowerTubeArc_rate B hx]
  exact neg_lt_zero.mpr (mul_pos (ModelField.theta_pos (ld).hr₀ (L x)) hpos)

end Poincare4D.B2S
