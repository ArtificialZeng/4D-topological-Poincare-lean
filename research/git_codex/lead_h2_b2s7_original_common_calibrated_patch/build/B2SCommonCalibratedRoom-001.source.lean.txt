import B2SCommonRegularBlend
import B2SCommonRegularField
import B2SProfileSectionBounds

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}
  (A : OriginalCommonBlendCutoffs B)

namespace OriginalCommonRegularTube

variable (B)

abbrev pRead : W U → Fin 5 → ℝ := lowerExtendedModelChart C B.cp
abbrev qRead : W U → Fin 5 → ℝ := upperExtendedModelChart C B.cq

def pAxial : W U → ℝ := lowerArc X B.lower.tail.T ∘ B.pRead

def qAxial : W U → ℝ := qArc (upperNativeChart C).hk (upperSectionDirection B.upper) ∘ B.qRead

abbrev qCalibrated : W U → ℝ := qHeightCoordinate B.upper

abbrev pQuadratic (η : ℝ) : W U → ℝ := lowerTubePotential X B.lower.sectionData B.lower.tail η

abbrev qQuadratic (η : ℝ) : W U → ℝ := upperTransversePotential B.upper η

omit [T2Space P] in
theorem pArc_smooth :
    ContDiff ℝ ∞ (lowerArc X B.lower.tail.T) :=
  (ModelField.posPartL (lowerChart C).hk).contDiff.inner ℝ contDiff_const

omit [T2Space P] in
theorem qArc_smooth :
    ContDiff ℝ ∞ (qArc (upperNativeChart C).hk (upperSectionDirection B.upper)) := by
  let d := upperNativeChart C
  let e := upperSectionDirection B.upper
  rw [← show (⇑(qArcL d.hk e)) = qArc d.hk e from funext (qArcL_apply d.hk e)]
  exact (qArcL d.hk e).contDiff

omit [T2Space P] in
theorem center_mem_orbit (s : ℝ) :
    commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ) ∈ range X.gamma :=
  ⟨_, X.orbit (B.cp - s) B.lower.sectionData.τ⟩

omit [T2Space P] in
theorem center_projection_q {s : ℝ} (hs : s ∈ Icc B.cp B.cq) :
    C.flow.π B.cq (commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)) =
      X.gamma B.upper.τ := by
  have h := (B.project_move _ ⟨B.orbit_in_V, B.lower.sectionData.section_height⟩ s hs).2
  rw [h]
  unfold commonRegularMove
  rw [← X.orbit, show B.cp - B.cq + B.lower.sectionData.τ = B.upper.τ by
    have hg := B.time_gap
    change B.lower.sectionData.τ - B.upper.τ = B.cq - B.cp at hg
    linarith]

end OriginalCommonRegularTube

/-- The exact room before choosing uniform time and lower-section neighborhoods. -/
def commonCalibratedGood : Set (W U) :=
  A.O ∩ (B.domain ∩ (qProfileDomain B.upper ∩
    ((C.flow.π B.cq) ⁻¹' ((upperNativeChart C).χ '' qProfileSectionPatch B.lower B.upper) ∩
      (B.pAxial ⁻¹' Ioi 0 ∩ B.qAxial ⁻¹' Ioi (qProfileCutoff B.upper)))))

private theorem isOpen_commonCalibratedGood : IsOpen (commonCalibratedGood A) := by
  let d := upperNativeChart C
  have hs : qProfileSectionPatch B.lower B.upper ⊆ d.χ.source :=
    fun y hy => d.hsrc y (hy.1.1.le.trans B.upper.radius_le)
  have hQ := (d.χ.isOpen_image_iff_of_subset_source hs).mpr (isOpen_qProfileSectionPatch B.lower B.upper)
  let J := qProfileDomain B.upper ∩
    (C.flow.π B.cq) ⁻¹' (d.χ '' qProfileSectionPatch B.lower B.upper)
  have hJ : IsOpen J := (isOpen_qProfileDomain B.upper).inter (hQ.preimage B.projection_smooth.2.continuous)
  let K := B.domain ∩ J
  have hK : IsOpen K := B.open_tube.inter hJ
  have hp : ContinuousOn B.pAxial K :=
    (B.pArc_smooth.continuous.comp_continuousOn B.both_reads_smooth.1.continuousOn).mono inter_subset_left
  have hq : ContinuousOn B.qAxial K :=
    (B.qArc_smooth.continuous.comp_continuousOn B.both_reads_smooth.2.continuousOn).mono inter_subset_left
  have hP : IsOpen (K ∩ B.pAxial ⁻¹' Ioi 0) := hp.isOpen_inter_preimage hK isOpen_Ioi
  have hQ' : IsOpen (K ∩ B.qAxial ⁻¹' Ioi (qProfileCutoff B.upper)) :=
    hq.isOpen_inter_preimage hK isOpen_Ioi
  have h := A.open_O.inter (hP.inter hQ')
  convert h using 1
  ext x
  simp only [K, J, commonCalibratedGood, mem_inter_iff]
  tauto

private theorem switch_center_in_good {s : ℝ} (hs : s ∈ Icc A.lo A.hi) :
    commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ) ∈ commonCalibratedGood A := by
  let x := commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)
  have hinside : s ∈ Ioo B.cp B.cq :=
    ⟨(A.order.1.trans A.order.2.1).trans_le hs.1,
      hs.2.trans_lt (A.order.2.2.2.1.trans A.order.2.2.2.2)⟩
  have hx : x ∈ B.domain := B.center s hinside
  have ho : x ∈ A.O := A.K_in_O (by
    rw [A.K_eq]
    exact mem_image_of_mem _ ⟨A.order.2.1.le.trans hs.1, hs.2.trans A.order.2.2.2.1.le⟩)
  have hcross : x ∈ range X.gamma := B.center_mem_orbit s
  have hfs : S.f x = s := B.move_height _ ⟨B.orbit_in_V,B.lower.sectionData.section_height⟩ _
    (Ioo_subset_Icc_self hinside)
  have hQ := qProfile_tube_axis B.upper hx.1.2 hcross
  refine ⟨ho, hx, hQ.2.2.1, ?_, ?_, hQ.2.1⟩
  · change C.flow.π B.cq x ∈ (upperNativeChart C).χ '' qProfileSectionPatch B.lower B.upper
    rw [B.center_projection_q (Ioo_subset_Icc_self hinside)]
    refine ⟨upperOrbitCoord X B.upper.τ, upperCut_in_qProfileSectionPatch B.lower B.upper, ?_⟩
    apply (upperNativeChart C).symm_image_eq
    obtain ⟨y, hy, he⟩ := B.upper.section_in_chart
    exact ⟨y, (upperNativeChart C).mem_ball_of_le (hy.1.le.trans B.upper.radius_le), he⟩
  · change 0 < B.pAxial x
    unfold OriginalCommonRegularTube.pAxial
    rw [Function.comp_apply, lowerExtended_pArc_on_crossing B.lower (Or.inr hx.1.1) hcross, hfs]
    exact Real.sqrt_pos.2 (by linarith [B.lower.sectionData.cut_lower, hinside.1])

def calibratedSubTube (B : OriginalCommonRegularTube X) (l r : ℝ) (V : Set (W U)) : Set (W U) :=
  B.domain ∩ (S.f ⁻¹' Ioo l r ∩ (C.flow.π B.cp) ⁻¹' V)

/-- A compact-time shrink of the existing common tube and cutoff plateau.
It retains the original trajectories, charts, and spatial cutoff. -/
structure OriginalCommonCalibratedPatch where
  l : ℝ
  r : ℝ
  order : B.cp ≤ l ∧ l < A.lo ∧ A.hi < r ∧ r ≤ B.cq
  V : Set (W U)
  open_V : IsOpen V
  V_subset : V ⊆ B.V
  anchor_mem : X.gamma B.lower.sectionData.τ ∈ V
  compact_V : IsCompact (closure V)
  admitted : calibratedSubTube B l r V ⊆ commonCalibratedGood A

theorem exists_originalCommonCalibratedPatch :
    Nonempty (OriginalCommonCalibratedPatch A) := by
  let x₀ := X.gamma B.lower.sectionData.τ
  let F := fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2
  have hF : Continuous F := (originalFlow_joint_continuous C).comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hopen : IsOpen (F ⁻¹' commonCalibratedGood A) := (isOpen_commonCalibratedGood A).preimage hF
  have hprod : Icc A.lo A.hi ×ˢ {x₀} ⊆ F ⁻¹' commonCalibratedGood A := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    have he : y = x₀ := hy
    subst y
    exact switch_center_in_good A hs
  obtain ⟨J,N,hJ,hN,hIJ,hxN,hJN⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hprod
  have hh := A.order.2.2.1
  have hlo : A.lo ∈ J := hIJ (left_mem_Icc.mpr hh.le)
  have hhi : A.hi ∈ J := hIJ (right_mem_Icc.mpr hh.le)
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hlo)
  obtain ⟨c, d, ⟨hc, hd⟩, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hhi)
  let l := max B.cp a
  let r := min B.cq d
  have hl : l < A.lo := max_lt (A.order.1.trans A.order.2.1) ha
  have hr : A.hi < r := lt_min (A.order.2.2.2.1.trans A.order.2.2.2.2) hd
  have hsub : Ioo l r ⊆ J := by
    intro s hs
    by_cases hslo : s < A.lo
    · exact hab ⟨(le_max_right B.cp a).trans_lt hs.1, hslo.trans hb⟩
    by_cases hshi : A.hi < s
    · exact hcd ⟨hc.trans hshi, hs.2.trans_le (min_le_right B.cq d)⟩
    exact hIJ ⟨le_of_not_gt hslo, le_of_not_gt hshi⟩
  let V := N ∩ B.V
  have hVB : V ⊆ B.V := inter_subset_right
  refine ⟨⟨l,r,⟨le_max_left _ _,hl,hr,min_le_left _ _⟩,V,hN.inter B.open_V,hVB,
    ⟨hxN (mem_singleton x₀),B.orbit_in_V⟩,
    B.compact_V.of_isClosed_subset isClosed_closure (closure_mono hVB),?_⟩⟩
  intro x hx
  have h := hJN (show (S.f x,C.flow.π B.cp x) ∈ J ×ˢ N from ⟨hsub hx.2.1, hx.2.2.1⟩)
  change commonRegularMove C B.cp (S.f x) (C.flow.π B.cp x) ∈ commonCalibratedGood A at h
  rwa [B.inverse_p x hx.1] at h

namespace OriginalCommonCalibratedPatch

variable {A} (R : OriginalCommonCalibratedPatch A)

abbrev room : Set (W U) := calibratedSubTube B R.l R.r R.V

omit [T2Space P] in
theorem open_room : IsOpen R.room :=
  B.open_tube.inter ((isOpen_Ioo.preimage S.smooth.continuous).inter
    (R.open_V.preimage B.projection_smooth.1.continuous))

theorem room_eq_swept : R.room =
    (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) ''
      (Ioo R.l R.r ×ˢ commonRegularSection C B.cp R.V) := by
  ext x
  constructor
  · intro hx
    refine ⟨(S.f x, C.flow.π B.cp x), ⟨hx.2.1,hx.2.2,(B.project_p x hx.1).2⟩, B.inverse_p x hx.1⟩
  · rintro ⟨⟨s,y⟩, ⟨hs,hy⟩, rfl⟩
    have hI : s ∈ Ioo B.cp B.cq := ⟨R.order.1.trans_lt hs.1, hs.2.trans_le R.order.2.2.2⟩
    have hy' : y ∈ B.sectionP := ⟨R.V_subset hy.1, hy.2⟩
    have h := B.move_height y hy' s (Ioo_subset_Icc_self hI)
    have hπ := (B.project_move y hy' s (Ioo_subset_Icc_self hI)).1
    refine ⟨B.move_mem y hy' s hI, ?_, ?_⟩
    · change S.f (commonRegularMove C B.cp s y) ∈ Ioo R.l R.r
      rwa [h]
    · change C.flow.π B.cp (commonRegularMove C B.cp s y) ∈ R.V
      rw [hπ]
      exact hy.1

theorem shorter_center_in_room :
    (fun s => commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)) '' Icc A.lo A.hi ⊆ R.room := by
  rintro x ⟨s,hs,rfl⟩
  rw [R.room_eq_swept]
  exact ⟨(s,X.gamma B.lower.sectionData.τ),⟨⟨R.order.2.1.trans_le hs.1, hs.2.trans_lt R.order.2.2.1⟩,
    R.anchor_mem,B.lower.sectionData.section_height⟩,rfl⟩

omit [T2Space P] in
theorem section_coordinates {x : W U} (hx : x ∈ R.room) :
    (upperNativeChart C).χ.symm (C.flow.π B.cq x) ∈ qProfileSectionPatch B.lower B.upper := by
  obtain ⟨y,hy,he⟩ := (R.admitted hx).2.2.2.1
  rw [← he, (upperNativeChart C).χ.left_inv ((upperNativeChart C).hsrc y
    (hy.1.1.le.trans B.upper.radius_le))]
  exact hy

end OriginalCommonCalibratedPatch

/-- The actual common-tube supplier with its existing compact weights and a
calibrated refinement of its shorter switch-center segment. -/
theorem exists_originalCommonCalibratedBand (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    ∃ (B : OriginalCommonRegularTube X) (A : OriginalCommonBlendCutoffs B),
      Nonempty (OriginalCommonCalibratedPatch A) := by
  obtain ⟨B,⟨A⟩⟩ := exists_originalCommonRegularBand X hclear
  exact ⟨B,A,exists_originalCommonCalibratedPatch A⟩

end Poincare4D.B2S
