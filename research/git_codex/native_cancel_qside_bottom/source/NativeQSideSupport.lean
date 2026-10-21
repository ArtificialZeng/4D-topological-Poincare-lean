import NativeQSideGeometry
import NativeTubeHighQPositiveTarget

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets NativeQSideBottomTargets
open NativeQChartFlowODETargets NativeQPositiveCoefficientTargets NativeTransverseFieldTargets NativeQChartZTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε) (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (GoodCancelConsts.parameters C K hg hε hchart hlt)
local notation "ν" => (GoodCancelConsts.νMax C K hg hε hchart hlt)
local notation "Q" => (qRegion C K hg hε hchart hlt)
local notation "N" => (qNegativeRegion C K hg hε hchart hlt)
local notation "A" => (qAxis C K hg hε hchart hlt)
local notation "Bq" => ((D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε})

include G

/-- Literal low-middle carrier inclusion, using the real G.hHσ basin. -/
theorem closedFlowTube_low_subset_pClosedBall :
    (k).middle.carrier∩{x | g x≤(k).middle.lo₂}⊆NativePFirstAxialEntryTargets.pClosedBall C := by
  rintro x ⟨hx,hf⟩
  have hb := closedFlowTube_subset_basin D F hg hp hq hε hchart hlt C K G hx
  have hρsq : C.data.ρB^2=2*C.data.γ+bufferEta D hp hq ε/2 := by
    rw [C.rhoB_eq,C.gamma_eq]
    unfold rhoB
    apply Real.sq_sqrt
    have hγ := C.data.hγ
    rw [C.gamma_eq] at hγ
    have hη : 0<bufferEta D hp hq ε := (k).middle.hη
    positivity
  have hρlt := PInnerAngularExit.rhoB_sq_lt_three C hε hchart
  have hh : 2*(g x-g p)<D.rm p hp^2 := by
    change g x≤g p+C.data.γ+bufferEta D hp hq ε/4 at hf
    nlinarith [(hchart p hp).2]
  obtain ⟨y,hy,rfl⟩ := F.mem_modelBall_of_mem_indexZeroBasin hg C.data.hkp hb hh
  have hneg : negPart (D.chart p hp).hk y=0 := by
    ext i
    have := i.isLt
    have := C.data.hkp
    omega
  have hnorm : g ((D.chart p hp).χ y)=g p+morseNorm 5 y^2/2 := by
    rw [(D.chart p hp).hnorm y (hy.le.trans (D.hrm p hp).2),morseNormalForm_split,
      morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk,hneg,norm_zero]
    ring
  have hρ0 : 0<C.data.ρB := C.data.rhoA_pos.trans_le (C.data.base_bounds.1.trans C.data.base_bounds.2)
  refine ⟨y,?_,rfl⟩
  apply (pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg y) hρ0.le two_ne_zero).1
  change g ((D.chart p hp).χ y)≤g p+C.data.γ+bufferEta D hp hq ε/4 at hf
  nlinarith only [hf,hnorm,hρsq]

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets GoodCancelConsts NativeFullCancelConstsTargets
open NativeQSideBottomTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exact raw support cases; DS203 is the sole explicit Core hypothesis. -/
theorem nativeSupportCasesTarget_of_tubeHigh [T2Space P]
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeSupportCasesTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx
  rcases hx with (hKp|hKq)|hS
  · left
    obtain ⟨y,hy,rfl⟩ := hKp
    exact ⟨y,NativeQSideBottom.pK_norm D F hg hp hq hε hchart hlt C K G hy,rfl⟩
  · right;right
    obtain ⟨y,hy,rfl⟩ := hKq
    exact ⟨y,NativeQSideBottom.qK_subset_coordinates D F hg hp hq hε hchart hlt C K G hy,rfl⟩
  · rcases le_or_gt (g x) k.middle.lo₂ with hlo|hlo
    · left
      exact NativeQSideBottom.closedFlowTube_low_subset_pClosedBall D F hg hp hq hε hchart hlt C K G ⟨hS,hlo⟩
    · rcases le_or_gt (g x) k.middle.hi₁ with hhi|hhi
      · exact Or.inr (Or.inl ⟨hS,hlo.le,hhi⟩)
      · exact Or.inr (Or.inr (NativeQPositiveFaceCore.positive_subset D F hp hq hg hε hchart hlt C K
          (Hhigh D F hp hq hg hε hchart hlt C K G x hS hhi.le)))

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomCore
