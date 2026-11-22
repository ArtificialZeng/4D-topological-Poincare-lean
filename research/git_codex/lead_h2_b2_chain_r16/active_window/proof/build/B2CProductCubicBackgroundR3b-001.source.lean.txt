import B2CProductStripChartsR3b
import B2CLocalNormalizationR3b
import B2SBirthLocalField
import NativeGradientFlowModel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem birthNegativeGradient_eq_vectorR3b (s : ℝ) (y : E5) :
    birthNegativeGradient (birth s) y = birthVector s y := by
  ext i
  rw [birthNegativeGradient,fderiv_birth]
  fin_cases i <;> simp [birthD,birthVector]

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductBornStateR3b
variable (B : B2CProductBornStateR3b)

def cubicVector (y : E5) : E5 := birthNegativeGradient (Poincare4D.B2S.birth (3*B.r^2)) y

def cubicFiveField := birthChartPush B.e5 B.cubicVector
def cubicNativeField := toNativeField B.cubicFiveField

theorem cubicField_neg {y : E5} (hy : y ∈ B.box)
    (hc : ¬ IsCriticalPointAt nativeModel B.T.val.f (B.e y)) :
    b2cNativeRateR3b B.T.val.f B.cubicNativeField (B.e y) < 0 := by
  let O := literalCoordinates ⁻¹' (Ioo (-B.l) B.l ×ˢ ball (0 : BirthTrans) B.R)
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_ball).preimage literalCoordinates.continuous
  have hh : B.T.val.f ∘ B.e =ᶠ[𝓝 y] (fun z => (1/2 : ℝ) +
    Poincare4D.B2S.birth (3*B.r^2) z) :=
    eventuallyEq_of_mem (hO.mem_nhds (B.box_in_core hy)) (fun _ hz => B.born_core_height hz)
  have hder : fderiv ℝ (B.T.val.f ∘ B.e) y = fderiv ℝ (Poincare4D.B2S.birth (3*B.r^2)) y :=
    hh.fderiv_eq.trans (fderiv_const_add (1/2 : ℝ))
  have hd : fderiv ℝ (Poincare4D.B2S.birth (3*B.r^2)) y ≠ 0 := by
    intro h
    exact hc ((nativeBirthChart_critical_data B.e B.T.val.smooth (B.box_source hy)).1.mpr (hder.trans h))
  have hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ B.T.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr B.T.val.smooth
  have hs₅ := B.box_source5 hy
  have he := dfV_birthChartPush B.e5 B.cubicVector hg hs₅
  have hrate := toFiveField_rate B.T.val.f B.T.val.smooth B.cubicNativeField (B.e y)
  have hv : toFiveField B.cubicNativeField = B.cubicFiveField :=
    funext fun x => toFiveField_toNativeField B.cubicFiveField x
  rw [hv] at hrate
  change dfV fiveModel B.T.val.f B.cubicFiveField (B.e5 y) =
    b2cNativeRateR3b B.T.val.f B.cubicNativeField (B.e y) at hrate
  rw [hrate.symm]
  have he' : dfV fiveModel B.T.val.f B.cubicFiveField (B.e5 y) =
      fderiv ℝ (B.T.val.f ∘ B.e) y (B.cubicVector y) := he
  rw [he',hder]
  exact birthNegativeGradient_descends hd

theorem cubicField_smoothOn :
    ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,B.cubicNativeField x⟩ : TangentBundle nativeModel ProductNativeR3b)) B.e.target := by
  have hF := contMDiffOn_birthChartPush B.e5
    (contDiff_birthNegativeGradient (birth_smooth (3*B.r^2)))
  have hT := ((modelChange productCapR2).symm.contMDiff.contMDiff_tangentMap
    (m := ∞) (by simp)).comp_contMDiffOn hF
  have hsubset : B.e.target ⊆ B.e5.target := fun x hx =>
    ⟨mem_univ x,hx⟩
  exact (hT.mono hsubset).comp (modelChange productCapR2).contMDiff.contMDiffOn
    (fun _ hx => hx)

variable {B}

theorem compact_box_patch (B : B2CProductBornStateR3b) :
    IsCompact (B.e '' B.box) :=
  B.box_compact.image_of_continuousOn (B.e.contMDiffOn.continuousOn.mono B.box_source)

theorem cubic_backgroundR3b
    (G : NativeChartBackground productCapR2 B.T.val.f productBirthOuterA productBirthOuterB) :
    ∃ F : NativeRegularBackground productCapR2 B.T.val.f
        (B.T.val.f ⁻¹' Icc productBirthOuterA productBirthOuterB \ normalSmallBalls G.chart),
      ∀ y ∈ B.box, B.e y ∉ normalSmallBalls G.chart →
        F.V (B.e y) = (-b2cNativeRateR3b B.T.val.f B.cubicNativeField (B.e y))⁻¹ •
          B.cubicNativeField (B.e y) := by
  let : CompactSpace ProductNativeR3b := ⟨productTriadR2.compact⟩
  let K := B.e '' B.box \ normalSmallBalls G.chart
  have hopen : IsOpen (normalSmallBalls G.chart) := by
    apply isOpen_iUnion
    intro q
    apply (G.chart q.1 q.2).isOpen_image_of_lt
    linarith [(G.chart q.1 q.2).hr₀R,(G.chart q.1 q.2).hRR',(G.chart q.1 q.2).hr₀]
  have hK : IsCompact K := B.compact_box_patch.diff hopen
  have hloc : K ⊆ B.e.target := by
    rintro _ ⟨⟨y,hy,rfl⟩,_⟩
    exact B.e.map_source (B.box_source hy)
  have hneg (x : ProductNativeR3b) (hx : x ∈ K) :
      b2cNativeRateR3b B.T.val.f B.cubicNativeField x < 0 := by
    obtain ⟨⟨y,hy,rfl⟩,hn⟩ := hx
    apply B.cubicField_neg hy
    intro hc
    have hcrit := (G.critical (B.e y)).mpr ⟨B.born_points_in_band hy,hc⟩
    apply hn
    apply mem_iUnion.mpr
    refine ⟨⟨B.e y,hcrit⟩,0,?_,(G.chart (B.e y) hcrit).hχ0⟩
    simpa only [mem_ofPred_eq,morseNorm_zero] using (G.chart (B.e y) hcrit).hr₀
  obtain ⟨F,hF⟩ := native_background_normalizes_local_fieldR3b B.T.val.smooth
    G.background hK B.cubicNativeField B.e.open_target
    B.cubicField_smoothOn hloc
    (fun x hx =>
      ((B.e.symm.isLocalDiffeomorphAt _ _ _ hx).isInteriorPoint_iff (by simp)).mpr
        BoundarylessManifold.isInteriorPoint)
    hneg
  exact ⟨F,fun y hy hn => hF _ ⟨mem_image_of_mem _ hy,hn⟩⟩

end B2CProductBornStateR3b
end Poincare4D.B2S
