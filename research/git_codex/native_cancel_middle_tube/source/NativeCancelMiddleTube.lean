import NativeTransverseField
import NativeCancelModel
import NativeBridgeArmGeometry

/-! Actual compact middle tube for the same native D/F. A compact height
slab is the honest properness input; no compactness of the desired tube,
orientation certificate or perturbation field is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {q : CappedCylinder (U:Set P)} (hq : q∈crit)

def qTubeCoordinates (hk : (D.chart q hq).k=1) (δ' ν σ : ℝ) : Set (Fin 5→ℝ) :=
  {y | morseNorm 5 y^2≤2*δ'^2+2*ν ∧ 0≤σ*CancelModel.uq (D.chart q hq).hk hk y}

def closedFlowTube (hk : (D.chart q hq).k=1) (L H c₂ δ' ν σ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  (g ⁻¹' Icc L H) ∩ (fun x => F.flow (g x-c₂) x) ⁻¹'
    ((D.chart q hq).χ '' qTubeCoordinates hq hk δ' ν σ)

def orientedTube (hk : (D.chart q hq).k=1) (lo hi c₂ σ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  nativeTransverseTube F hq lo hi c₂ ∩
    {x | 0<σ*CancelModel.uq (D.chart q hq).hk hk (nativeTransverseCoordinates F hq c₂ x)}

omit [T2Space P] in
theorem isCompact_qTubeCoordinates (hk : (D.chart q hq).k=1) (δ' ν σ : ℝ) :
    IsCompact (qTubeCoordinates hq hk δ' ν σ) :=
  (isCompact_morseNorm_le (Real.sqrt (2*δ'^2+2*ν))).of_isClosed_subset
    ((isClosed_le (continuous_morseNorm.pow 2) continuous_const).inter
      (isClosed_le continuous_const
        (continuous_const.mul (CancelModel.continuous_uq (D.chart q hq).hk hk))))
    (fun _ hy => Real.le_sqrt_of_sq_le hy.1)

omit [T2Space P] in
theorem morseNorm_lt_rm_of_mem_qTubeCoordinates
    (hk : (D.chart q hq).k=1) {δ' ν σ : ℝ}
    (hrad : 2*δ'^2+2*ν<D.rm q hq^2) {y : Fin 5→ℝ}
    (hy : y∈qTubeCoordinates hq hk δ' ν σ) : morseNorm 5 y<D.rm q hq :=
  lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le (hy.1.trans_lt hrad)

omit [T2Space P] in
theorem isCompact_image_qTubeCoordinates
    (hk : (D.chart q hq).k=1) {δ' ν σ : ℝ}
    (hrad : 2*δ'^2+2*ν<D.rm q hq^2) :
    IsCompact ((D.chart q hq).χ '' qTubeCoordinates hq hk δ' ν σ) :=
  (D.chart q hq).isCompact_image_of_subset (isCompact_qTubeCoordinates hq hk δ' ν σ)
    (D.rm_lt_R' q hq) (fun _ hy => (morseNorm_lt_rm_of_mem_qTubeCoordinates hq hk hrad hy).le)

theorem isClosed_closedFlowTube
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hk : (D.chart q hq).k=1)
    {L H c₂ δ' ν σ : ℝ} (hrad : 2*δ'^2+2*ν<D.rm q hq^2) :
    IsClosed (closedFlowTube F hq hk L H c₂ δ' ν σ) :=
  (isClosed_Icc.preimage hg.continuous).inter
    ((isCompact_image_qTubeCoordinates hq hk hrad).isClosed.preimage (F.continuous_π hg c₂))

theorem isCompact_closedFlowTube
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hk : (D.chart q hq).k=1)
    {A B L H c₂ δ' ν σ : ℝ} (hslab : IsCompact (g ⁻¹' Icc A B))
    (hAL : A≤L) (hHB : H≤B) (hrad : 2*δ'^2+2*ν<D.rm q hq^2) :
    IsCompact (closedFlowTube F hq hk L H c₂ δ' ν σ) :=
  hslab.of_isClosed_subset (isClosed_closedFlowTube F hq hg hk hrad)
    (fun _ hx => ⟨hAL.trans hx.1.1,hx.1.2.trans hHB⟩)

omit [T2Space P] in
theorem closedFlowTube_subset_tube
    (hk : (D.chart q hq).k=1) {lo hi L H c₂ δ' ν σ : ℝ}
    (hlo : lo<L) (hhi : H<hi) (hrad : 2*δ'^2+2*ν<D.rm q hq^2) :
    closedFlowTube F hq hk L H c₂ δ' ν σ ⊆ nativeTransverseTube F hq lo hi c₂ := by
  rintro x ⟨hx, y, hy, hyx⟩
  exact ⟨⟨hlo.trans_le hx.1,hx.2.trans_lt hhi⟩,
    y,morseNorm_lt_rm_of_mem_qTubeCoordinates hq hk hrad hy,hyx⟩

omit [T2Space P] in
/-- The q reference level is honestly inside the original strip, as witnessed
by an actual negative q arm. It is not an extra cut-membership premise. -/
theorem reference_level_mem_strip
    (hk : (D.chart q hq).k=1) {δ' ν : ℝ} (hν : 0<ν)
    (hrad : 2*δ'^2+2*ν<D.rm q hq^2) : g q-ν∈Ioo a b := by
  let y := NativeBridgeArmGeometry.armPt (D.chart q hq) hk ν 0
  have hyS : y∈(D.chart q hq).leftModelSphere ν :=
    NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hk hν.le 0
  have hySq : morseNorm 5 y^2=2*ν := by
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk,hyS.1,norm_zero,hyS.2]
    ring
  have hyrm : morseNorm 5 y<D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    rw [hySq]
    nlinarith [sq_nonneg δ']
  have hR : 2*ν≤(D.chart q hq).R^2 := by
    have := pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2
    nlinarith [sq_nonneg δ']
  have hyball : y∈Metric.ball 0 (D.chart q hq).R' :=
    mem_ball_of_morseNorm_lt (hyrm.trans (D.rm_lt_R' q hq))
  have hlev := (D.chart q hq).f_chart_of_mem_leftModelSphere hR hyS
  have hs : g ((D.chart q hq).χ y)∈Ioo a b := D.inStrip q hq (mem_image_of_mem _ hyball)
  rwa [hlev] at hs

omit [T2Space P] in
theorem closedFlowTube_subset_orientedTube
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hk : (D.chart q hq).k=1)
    {lo hi L H c₂ δ' ν σ : ℝ} (hν : 0<ν) (hc₂ : c₂=g q-ν)
    (hσ : σ=1 ∨ σ=-1) (hlo : lo<L) (hhi : H<hi)
    (hrad : 2*δ'^2+2*ν<D.rm q hq^2)
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) :
    closedFlowTube F hq hk L H c₂ δ' ν σ ⊆ orientedTube F hq hk lo hi c₂ σ := by
  intro x hx
  have hxT := closedFlowTube_subset_tube F hq hk hlo hhi hrad hx
  obtain ⟨y,hy,hyx⟩ := hx.2
  change (D.chart q hq).χ y=F.π c₂ x at hyx
  have hyrm := morseNorm_lt_rm_of_mem_qTubeCoordinates hq hk hrad hy
  have hw : nativeTransverseCoordinates F hq c₂ x=y := by
    unfold nativeTransverseCoordinates
    rw [←hyx,(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y (hyrm.le.trans (D.hrm q hq).2))]
  have hc₂ab : c₂∈Ioo a b := hc₂ ▸ reference_level_mem_strip hq hk hν hrad
  have hsq := TransverseField.normSq_negPart_w F hq hg hc₂ hreg hc₂ab hxT
  rw [hw,CancelModel.norm_negPart_sq (D.chart q hq).hk hk] at hsq
  have hu : CancelModel.uq (D.chart q hq).hk hk y≠0 := by
    intro hu
    rw [hu] at hsq
    nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
  have hσ0 : σ≠0 := by rcases hσ with hσ | hσ <;> rw [hσ] <;> norm_num
  refine ⟨hxT,?_⟩
  change 0<σ*CancelModel.uq (D.chart q hq).hk hk (nativeTransverseCoordinates F hq c₂ x)
  rw [hw]
  exact lt_of_le_of_ne hy.2 (mul_ne_zero hσ0 hu).symm

omit [T2Space P] in
theorem closedFlowTube_interior
    (hk : (D.chart q hq).k=1) {lo hi L H c₂ δ' ν σ : ℝ}
    (hlo : lo<L) (hhi : H<hi) (hrad : 2*δ'^2+2*ν<D.rm q hq^2)
    {x : CappedCylinder (U:Set P)} (hx : x∈closedFlowTube F hq hk L H c₂ δ' ν σ) :
    nativeModel.IsInteriorPoint x :=
  TransverseField.tube_interior F hq (closedFlowTube_subset_tube F hq hk hlo hhi hrad hx)

omit [T2Space P] in
theorem closedFlowTube_disjoint_ends
    (hk : (D.chart q hq).k=1) {lo hi L H c₂ δ' ν σ : ℝ}
    (hlo : lo<L) (hhi : H<hi) (hrad : 2*δ'^2+2*ν<D.rm q hq^2) :
    Disjoint (closedFlowTube F hq hk L H c₂ δ' ν σ)
      (range (bottom (U:Set P)) ∪ range (top (U:Set P))) := by
  refine disjoint_left.mpr fun x hx he => ?_
  have hi := closedFlowTube_interior F hq hk hlo hhi hrad hx
  have hb : nativeModel.IsBoundaryPoint x := by
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    simpa only [nativeModel,CappedBoundary.boundary_eq_ends] using he
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hb

end Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube
