import B2SUpperLyapunovGeometry
import B2SUpperLyapunovDirection

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

variable (B) {A : OriginalCommonBlendCutoffs B}

omit [T2Space P] in
theorem upper_room_physical_interior {x : W U} (hx : x ∈ upperLyapunovRoom B A) :
    nativeModel.IsInteriorPoint x := by
  let d := upperNativeChart C
  have hmodel {y : W U} (hy : y ∈ d.χ '' Metric.ball 0 d.R') : nativeModel.IsInteriorPoint y := by
    exact NormalChartInterior.morseNormalChart_ball_interior d hy
  rcases hx.2.2.2 with hD | hc
  · have hsec : nativeModel.IsInteriorPoint (C.flow.π B.cq x) := by
      obtain ⟨z,hz,he⟩ := hD.1.2.2
      exact hmodel ⟨z,d.mem_ball_of_le (hz.1.le.trans B.upper.radius_le),he⟩
    exact (C.flow.flow_interior_iff x (S.f x - B.cq)).mp hsec
  · obtain ⟨z,hz,he⟩ := hc.1
    let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
    have hR : morseNorm 5 z ≤ d.R := hz.le.trans
      ((half_le_self (C.strip.rm_pos C.q hq).le).trans (C.strip.hrm C.q hq).2)
    exact hmodel ⟨z,d.mem_ball_of_le hR,he⟩

omit [T2Space P] in
theorem upper_negative_rank_two (h : Index S C.q = 2) :
    (upperNativeChart C).k = 2 :=
  (upperNativeChart_index C).trans h

namespace OriginalUpperLyapunovPiece

variable {B} {R : OriginalCommonCalibratedPatch A} {L : OriginalCentralLyapunovPatch R}
  (Q : OriginalUpperLyapunovPiece B L)

def carrier : Set (W U) := upperEndSweep B Q.lower Q.upper Q.V ∪ closure Q.cap

omit [T2Space P] in
theorem carrier_compact : IsCompact Q.carrier :=
  (upperEndSweep_compact B Q.compact_V Q.lower Q.upper).union Q.cap_compact

omit [T2Space P] in
theorem carrier_in_room : Q.carrier ⊆ upperLyapunovRoom B A :=
  union_subset (fun _ hx => (Q.sweep_good hx).1) (fun _ hx => (Q.cap_good hx).1.1)

omit [T2Space P] in
theorem carrier_clearance :
    Q.carrier ⊆ interior Z.carrier \ closure D.N :=
  fun _ hx => (Q.carrier_in_room hx).1.1

omit [T2Space P] in
theorem upper_section_anchor : X.gamma B.upper.τ ∈ upperEndSection B Q.V := by
  refine ⟨X.gamma B.lower.sectionData.τ,⟨subset_closure Q.anchor_mem,B.lower.sectionData.section_height⟩,?_⟩
  unfold commonRegularMove
  rw [← X.orbit, show B.cp - B.cq + B.lower.sectionData.τ = B.upper.τ by
    have h := B.time_gap
    change B.lower.sectionData.τ - B.upper.τ = B.cq - B.cp at h
    linarith]

theorem upper_section_height_and_transport {y : W U} (hy : y ∈ upperEndSection B Q.V)
    {s : ℝ} (hs : s ∈ Icc Q.lower Q.upper) :
    let x := commonRegularMove C B.cq s y
    S.f y = B.cq ∧ S.f x = s ∧ C.flow.π B.cq x = y ∧
      x ∈ upperModelDomain C B.cq B.upper.ρ ∧
      B.qRead x = UpperModel.modelLift (upperNativeChart C).hk (S.f C.q) s
        ((upperNativeChart C).χ.symm y) := by
  obtain ⟨z,hz,rfl⟩ := hy
  have hz' : z ∈ B.sectionP := ⟨Q.section_in hz.1,hz.2⟩
  have hsc : s ∈ Ioo B.cp B.cq := ⟨
    ((A.order.1.trans (A.order.2.1.trans A.order.2.2.1)).trans Q.order.1).trans_le hs.1,
    hs.2.trans_lt Q.order.2.2.2.2⟩
  have hreb : commonRegularMove C B.cq s (commonRegularMove C B.cp B.cq z) =
      commonRegularMove C B.cp s z := by
    unfold commonRegularMove
    rw [C.flow.add,show B.cp - B.cq + (B.cq - s) = B.cp - s by ring]
  have hft := B.move_height z hz' s (Ioo_subset_Icc_self hsc)
  have hπ := (B.project_move z hz' s (Ioo_subset_Icc_self hsc)).2
  have hd := (B.move_mem z hz' s hsc).1.2
  dsimp only
  rw [hreb]
  refine ⟨B.move_height z hz' B.cq (right_mem_Icc.mpr B.height_order.le),hft,hπ,hd,?_⟩
  change upperExtendedModelChart C B.cq _ = _
  rw [upperExtendedModelChart_on_tube C B.upper.radius_le
    (Ioo_subset_Icc_self B.upper.cut_mem) B.upper.cut_lt hd,upperModelLift,hft,hπ]

/-- The old central plateau is an exact pure-q overlap on an actual
open neighborhood. -/
def overlap : Set (W U) := L.room ∩ interior Q.carrier ∩ S.f ⁻¹' Ioi A.hi

omit [T2Space P] in
theorem overlap_open : IsOpen Q.overlap :=
  (L.open_room.inter isOpen_interior).inter (isOpen_Ioi.preimage S.smooth.continuous)

theorem overlap_center : commonCenter B Q.start ∈ Q.overlap := by
  have ho : Q.start ∈ Ioo L.l L.r :=
    ⟨(L.order.2.1.trans (A.order.2.2.1.trans Q.order.1)).trans Q.order.2.1,Q.order.2.2.1⟩
  have h : Q.start ∈ Ioo B.cp B.cq :=
    ⟨(R.order.1.trans L.order.1.le).trans_lt ho.1,ho.2.trans_le
      (L.order.2.2.2.le.trans R.order.2.2.2)⟩
  have hf := commonCenter_height B (Ioo_subset_Icc_self h)
  refine ⟨⟨?_, Q.cover ⟨subset_closure (commonCenter_on_orbit B _),by change Q.start ≤ S.f (commonCenter B Q.start); rw [hf]⟩⟩,?_⟩
  · rw [L.room_eq_swept]
    exact ⟨(Q.start,X.gamma B.lower.sectionData.τ),⟨ho,L.anchor_mem,B.lower.sectionData.section_height⟩,rfl⟩
  · change A.hi < S.f (commonCenter B Q.start)
    rw [hf]
    exact Q.order.1.trans Q.order.2.1

theorem covers_from_switch :
    closure (range X.gamma) ∩ S.f ⁻¹' Ici A.hi ⊆ L.room ∪ interior Q.carrier := by
  intro x hx
  by_cases h : Q.start ≤ S.f x
  · exact Or.inr (Q.cover ⟨hx.1,h⟩)
  have hstart := lt_of_not_ge h
  have hlow : B.cp < S.f x :=
    (A.order.1.trans (A.order.2.1.trans A.order.2.2.1)).trans_le hx.2
  have hhigh : S.f x < B.cq := hstart.trans (Q.order.2.2.2.1.trans Q.order.2.2.2.2)
  have ht : x ∈ range X.gamma := by
    have hcl := hx.1
    rw [crossing_closure_range X] at hcl
    refine hcl.resolve_right ?_
    intro he
    rcases (by simpa using he : x = C.p ∨ x = C.q) with rfl | rfl
    · exact B.lower.sectionData.cut_lower.not_ge hlow.le
    · exact B.upper.cut_lt.not_ge hhigh.le
  have hc : x = commonCenter B (S.f x) := by
    obtain ⟨t,rfl⟩ := ht
    obtain ⟨u,hu⟩ := commonCenter_on_orbit B (S.f (X.gamma t))
    have hh := commonCenter_height B ⟨hlow.le,hhigh.le⟩
    rw [← hu] at hh
    rw [← hu,show u = t from (crossing_height_strictAnti X).injective hh]
  apply Or.inl
  rw [L.room_eq_swept]
  have hh : S.f x ∈ Ioo L.l L.r :=
    ⟨(L.order.2.1.trans A.order.2.2.1).trans_le hx.2,hstart.trans Q.order.2.2.1⟩
  exact ⟨(S.f x,X.gamma B.lower.sectionData.τ),⟨hh,L.anchor_mem,B.lower.sectionData.section_height⟩,hc.symm⟩

omit [T2Space P] in
theorem overlap_eq_pure_q (η : ℝ) :
    EqOn A.centralAxial B.qCalibrated Q.overlap ∧ EqOn (A.centralQuadratic η) (B.qQuadratic η) Q.overlap := by
  have he (x : W U) (hx : x ∈ Q.overlap) : A.weightP x = 0 ∧ A.weightQ x = 1 := by
    have hh : A.hi < S.f x := hx.2
    have hR := L.admitted hx.1.1
    rw [(R.weights_exact hR).1,(R.weights_exact hR).2,A.switch_one hh.le,sub_self]
    exact ⟨rfl,rfl⟩
  constructor <;> intro x hx <;> simp only [OriginalCommonBlendCutoffs.blend,
    (he x hx).1,(he x hx).2,zero_mul,one_mul,zero_add]

theorem rates {x : W U} (hx : x ∈ Q.carrier) {η : ℝ} (hη : 0 < η) :
    0 ≤ dfV fiveModel (B.qQuadratic η) C.strip.V x ∧
    (x ∉ closure (range X.gamma) →
      0 < dfV fiveModel (B.qQuadratic η) C.strip.V x ∨
        (dfV fiveModel (B.qQuadratic η) C.strip.V x = 0 ∧
          0 < dfV fiveModel B.qCalibrated C.strip.V x)) ∧
    (x ∈ closure (range X.gamma) →
      dfV fiveModel (B.qQuadratic η) C.strip.V x = 0 ∧
        (x ≠ C.q → dfV fiveModel B.qCalibrated C.strip.V x < 0)) :=
  upperLyapunov_signs B (Q.carrier_in_room hx) hη

omit [T2Space P] in
theorem cap_read_eq_old :
    EqOn B.qRead (upperNativeChart C).χ.symm (closure Q.cap) :=
  fun _ hx => upper_core_read B (Q.cap_good hx).1.2

theorem mixed_profile_noncritical {x : W U} (hx : x ∈ Q.carrier) (η : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (qProfilePotential B.upper η μ) x ≠ 0 :=
  upperProfile_mfderiv_ne_zero B (Q.carrier_in_room hx) η hμ

theorem endpoint_mem : C.q ∈ Q.cap := by
  apply Q.cap_cover
  rw [crossing_closure_range X]
  exact ⟨Or.inr (by simp),B.upper.cut_lt.le⟩

end OriginalUpperLyapunovPiece

omit [T2Space P] in
/-- The original central cutoff is supported below the q cut. The
positive q profile at the endpoint forces a distinct supported extension. -/
theorem centralAxial_ne_upper_at_endpoint :
    A.centralAxial C.q ≠ B.qCalibrated C.q := by
  have hq : C.q ∉ B.domain := fun hx => B.upper.cut_lt.not_ge hx.1.2.1.1.le
  have ht : C.q ∉ tsupport A.χ := fun hx => hq (A.χ_support hx)
  have hχ : A.χ C.q = 0 := image_eq_zero_of_notMem_tsupport ht
  have hzero : A.centralAxial C.q = 0 := by
    simp only [OriginalCommonBlendCutoffs.blend,OriginalCommonBlendCutoffs.weightP,
      OriginalCommonBlendCutoffs.weightQ,hχ,zero_mul,add_zero]
  have hσ : B.qAxial C.q = 0 := by
    change qArc _ _ (B.qRead C.q) = 0
    rw [upper_endpoint_read B,← qArcL_apply]
    exact map_zero _
  have hp : 0 < B.qCalibrated C.q := by
    change 0 < qHeightProfile B.upper (B.qAxial C.q)
    rw [hσ]
    unfold qHeightProfile UpperProfile.profile UpperProfile.gain
    have hD := qProfileSqSum_pos C
    have hρ := qProfileRadius_pos C
    have hε := qProfileCutoff_pos B.upper
    have hc := UpperProfile.cut_nonneg (qProfileCutoff B.upper / 2) (qProfileCutoff B.upper) 0
    apply add_pos_of_pos_of_nonneg
    · exact Real.sqrt_pos.2 (by simpa using hD)
    · positivity
  rw [hzero]
  exact hp.ne

end Poincare4D.B2S
