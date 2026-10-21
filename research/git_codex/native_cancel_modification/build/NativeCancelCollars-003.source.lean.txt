import NativeCancelModificationTarget
import NativeCancelSupport
import NativeGradientFlowLaws
import FlowCompactLyapunov

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelCollars
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
  (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
local notation "k" => GoodCancelConsts.parameters C K hg hε hchart hlt

def chartCaps : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y≤(D.chart p hp).R} ∪
  (D.chart q hq).χ '' {y | morseNorm 5 y≤(D.chart q hq).R}

omit [T2Space P] in
theorem isCompact_chartCaps : IsCompact (chartCaps D hp hq) :=
  ((D.chart p hp).isCompact_image_le (D.chart p hp).hRR').union
    ((D.chart q hq).isCompact_image_le (D.chart q hq).hRR')

omit [T2Space P] in
theorem chartCaps_subset_strip : chartCaps D hp hq⊆g ⁻¹' Ioo a b := by
  rintro x (hx|hx)
  · exact D.inStrip p hp ((image_mono ((D.chart p hp).le_subset_ball (D.chart p hp).hRR')) hx)
  · exact D.inStrip q hq ((image_mono ((D.chart q hq).le_subset_ball (D.chart q hq).hRR')) hx)

theorem pushCarrier_subset_caps : (k).pushCarrier⊆chartCaps D hp hq := by
  have H := NativeCancelSupportTargets.nativeCancelSupportTarget_proof D F hg hp hq
    C.data.hkp C.data.hkq hε hchart hlt
  dsimp only at H
  rcases H with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,HS⟩
  have S := HS K.δ K.τ C.σ C.e₁ K.hδ K.hδsq K.hτ K.hτ1 C.e₁_unit C.sigma_cases
  rintro x (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
  · exact Or.inl ⟨y,(S.2.2.1 y hy).2.2,rfl⟩
  · exact Or.inr ⟨y,(S.2.2.2.1 y hy).2.2.2,rfl⟩

theorem carrier_subset_strip : (k).carrier⊆g ⁻¹' Ioo a b := by
  have B := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  rintro x (hx|hx)
  · exact chartCaps_subset_strip D hp hq (pushCarrier_subset_caps D F hg hp hq hε hchart hlt C K hx)
  · have H : g x∈Icc ((k).middle.c₁-(k).middle.η/2) ((k).middle.c₂+(k).middle.η/2) := hx.1
    have L : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := B.strip_left
    have R : g q-upperEps D hq ε+bufferEta D hp hq ε<b := B.strip_right
    change g x∈Icc (g p+C.data.γ-bufferEta D hp hq ε/2)
      (g q-C.data.ν+bufferEta D hp hq ε/2) at H
    rw [C.gamma_eq,C.nu_eq] at H
    have he : 0<bufferEta D hp hq ε := B.eta_pos
    constructor <;> linarith [H.1,H.2]

theorem exists_collar_margin : ∃ h : ℝ, 0<h ∧ 2*h<b-a ∧
    ∀ x∈(k).carrier∪chartCaps D hp hq, a+h<g x ∧ g x<b-h := by
  have B := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have he : 0<bufferEta D hp hq ε := B.eta_pos
  have L : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := B.strip_left
  have R : g q-upperEps D hq ε+bufferEta D hp hq ε<b := B.strip_right
  have hac : a≤(k).middle.c₁-(k).middle.η/2 := by
    change a≤g p+C.data.γ-bufferEta D hp hq ε/2
    rw [C.gamma_eq]; linarith
  have hdb : (k).middle.c₂+(k).middle.η/2≤b := by
    change g q-C.data.ν+bufferEta D hp hq ε/2≤b
    rw [C.nu_eq]; linarith
  have hc := (k).isCompact_carrier (NativeCompactGradientSlab.isCompact_heightSlab D hg hac hdb)
  have hcompact := (hc.union (isCompact_chartCaps D hp hq)).image hg.continuous
  have hsub : g '' ((k).carrier∪chartCaps D hp hq)⊆Ioo a b := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with hx|hx
    · exact carrier_subset_strip D F hg hp hq hε hchart hlt C K hx
    · exact chartCaps_subset_strip D hp hq hx
  obtain ⟨δ,hδ,hthick⟩ := hcompact.exists_cthickening_subset_open isOpen_Ioo hsub
  have hpab : g p∈Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hab : a<b := hpab.1.trans hpab.2
  let h := min δ ((b-a)/4)
  have hh : 0<h := lt_min hδ (by linarith)
  refine ⟨h,hh,?_,?_⟩
  · have H := min_le_right δ ((b-a)/4); change h≤(b-a)/4 at H; linarith
  · intro x hx
    have hxS : g x∈g '' ((k).carrier∪chartCaps D hp hq) := mem_image_of_mem _ hx
    have hL := hthick (Metric.mem_cthickening_of_dist_le _ _ δ _ hxS
      (show dist (g x-δ) (g x)≤δ by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hδ]))
    have hR := hthick (Metric.mem_cthickening_of_dist_le _ _ δ _ hxS
      (show dist (g x+δ) (g x)≤δ by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ]))
    have H := min_le_left δ ((b-a)/4); change h≤δ at H
    constructor <;> linarith [hL.1,hR.2]
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelCollars
