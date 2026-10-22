import IntegerGermCoefficients

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualZeroFramingNextSpec

open ActualIntegerSmoothGermNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualMiddleGermNextSpec ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
set_option linter.style.haveILetI false

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {m : ℤ} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : IntegerGermGeometry B B' theta room τ ε m U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))

include G in
theorem inserted_edge_base (side : Bool) (t : unitInterval) :
    B'.beta (edgeSource side t)=edgeBase E side t := by
  rw [edgeSource_physical, G.boundary_value]
  cases side
  · exact beta_edge_value B false t
  · exact beta_edge_value B true t

/-- The SAME supplied D' reader is smooth along each real physical edge.
Only actual edge base equality is used to identify the native tangent curve. -/
theorem middleCurveCoefficient_smooth (side : Bool) :
    ContMDiffOn 𝓘(ℝ,ℝ) IPlane ∞
      (middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side)
      (Ioo (0:ℝ) 1) := by
  let J : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩
  letI : ChartedSpace ℝ (J : Set ℝ) := inferInstanceAs (ChartedSpace ℝ J)
  let Ω := D'.coordinates.room.omega
  letI : ChartedSpace ℂ (Ω : Set ℂ) := ActualSmoothNormalQuotientBundle.openRoomChartedSpace Ω
  let c : ↥(J : Set ℝ) → Ω := fun t =>
    ⟨edgeSource side t, D'.coordinates.room.contains (by
      rw [edgeSource_physical side (⟨t.val,le_of_lt t.property.1,le_of_lt t.property.2⟩ : unitInterval)]
      exact (frontierBase _).property)⟩
  let v : ∀ t : (J : Set ℝ), TangentSpace JFour (B'.beta (c t)) := fun t =>
    tangentSpaceCast JFour (edgeBase E side t) (B'.beta (c t)) (middleNative E theta.sign side t)
  have hc : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ c := by
    apply (ContMDiff.subtypeVal_comp_iff Ω c).mp
    exact (edgeSource_smooth side).comp contMDiff_subtype_val
  have hv : ContMDiff 𝓘(ℝ,ℝ) JFour.tangent ∞
      (fun t => (⟨B'.beta (c t),v t⟩ : TangentBundle JFour X)) := by
    have hm := (middleNative_smooth E theta.sign side).comp
      (contMDiff_subtype_val : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (Subtype.val : J → ℝ))
    convert! hm using 1
    funext t
    apply Bundle.TotalSpace.ext
      (inserted_edge_base G side (⟨t.val,le_of_lt t.property.1,le_of_lt t.property.2⟩ : unitInterval))
    rfl
  intro t ht
  have h := coefficient_along_curve_smoothAt D'.coordinates J c v ⟨t,ht⟩
    (hc.contMDiffAt) (hv.contMDiffAt)
  have hh : ContMDiffAt 𝓘(ℝ,ℝ) IPlane ∞
      (fun u : J => middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side u) ⟨t,ht⟩ := by
    convert! h using 1
    funext u
    exact originalCoefficient_on_room D'.coordinates _ (c u)
  exact ((contMDiffAt_subtype_iff (U:=J)).mp hh).contMDiffWithinAt

theorem middleCurveCoefficient_value (side : Bool) (t : unitInterval)
    (h0 : endpointRoom E ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 1-endpointRoom E) :
    middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side t =
      prescribedCoefficient G D' (physicalEdge side t) := by
  unfold middleCurveCoefficient
  rw [edgeSource_physical, originalCoefficient_disk_value G D']
  unfold prescribedCoefficient
  rw [prescribed_middle_anchor G side t h0 h1]


/-- An actual OPEN room for the fixed zero-corner coefficient function;
no inference from C∞ at a single point to a C∞ neighborhood is used. -/
theorem zero_corner_open_coefficient_room :
    ∃ R : Set ℂ, IsOpen R ∧
      ContMDiffOn IPlane IPlane ∞
        (originalCoefficient D'.coordinates (zeroSourceField E B'.beta)) R ∧
      ∀ side : Bool, ∀ t : unitInterval, (t:ℝ)≤endpointRoom E/8 →
        (frontierBase (physicalEdge side t) : ℂ) ∈ R := by
  obtain ⟨Ω,hΩ,heq,hcover⟩ := actual_corner_equality_room G
  let P : Set ℂ := planeCoordinates ⁻¹' (interior B.K ∩ zeroPatch E.edges.F.width)
  have hP : IsOpen P :=
    (isOpen_interior.inter (corner_patches_open E.edges.F.width_small).1).preimage planeCoordinates.continuous
  let R : Set ℂ := ((D'.coordinates.room.omega : Set ℂ) ∩ Ω) ∩ P
  refine ⟨R,(D'.coordinates.room.omega.isOpen.inter hΩ).inter hP,?_,?_⟩
  · intro z hz
    apply (originalCoefficient_contMDiffAt D'.coordinates _ (z:=⟨z,hz.1.1⟩) ?_).contMDiffWithinAt
    apply zeroSourceField_smoothAt_of_old_germ z ?_ hz.2.1 hz.2.2
    filter_upwards [hΩ.mem_nhds hz.1.2] with y hy
    exact heq hy
  · intro side t ht
    obtain ⟨q,hq,_hv⟩ := prescribed_zero_anchor G side t ht
    obtain ⟨hp,_hi⟩ := zero_anchor_source_inverse side t ht q hq
    refine ⟨⟨D'.coordinates.room.contains (frontierBase _).property,?_⟩,?_⟩
    · apply hcover
      exact Or.inl (by cases side <;> exact ht)
    · constructor
      · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using B.frontier_K (physicalEdge side t).property
      · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hp

/-- An actual OPEN room for the fixed one-corner coefficient function;
no inference from C∞ at a single point to a C∞ neighborhood is used. -/
theorem one_corner_open_coefficient_room :
    ∃ R : Set ℂ, IsOpen R ∧
      ContMDiffOn IPlane IPlane ∞
        (originalCoefficient D'.coordinates (oneSourceField E B'.beta)) R ∧
      ∀ side : Bool, ∀ t : unitInterval, 1-endpointRoom E/8≤(t:ℝ) →
        (frontierBase (physicalEdge side t) : ℂ) ∈ R := by
  obtain ⟨Ω,hΩ,heq,hcover⟩ := actual_corner_equality_room G
  let P : Set ℂ := planeCoordinates ⁻¹' (interior B.K ∩ onePatch E.edges.F.width)
  have hP : IsOpen P :=
    (isOpen_interior.inter (corner_patches_open E.edges.F.width_small).2).preimage planeCoordinates.continuous
  let R : Set ℂ := ((D'.coordinates.room.omega : Set ℂ) ∩ Ω) ∩ P
  refine ⟨R,(D'.coordinates.room.omega.isOpen.inter hΩ).inter hP,?_,?_⟩
  · intro z hz
    apply (originalCoefficient_contMDiffAt D'.coordinates _ (z:=⟨z,hz.1.1⟩) ?_).contMDiffWithinAt
    apply oneSourceField_smoothAt_of_old_germ z ?_ hz.2.1 hz.2.2
    filter_upwards [hΩ.mem_nhds hz.1.2] with y hy
    exact heq hy
  · intro side t ht
    obtain ⟨q,hq,_hv⟩ := prescribed_one_anchor G side t ht
    obtain ⟨hp,_hi⟩ := one_anchor_source_inverse side t ht q hq
    refine ⟨⟨D'.coordinates.room.contains (frontierBase _).property,?_⟩,?_⟩
    · apply hcover
      exact Or.inr (by cases side <;> exact ht)
    · constructor
      · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using B.frontier_K (physicalEdge side t).property
      · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hp


theorem middle_scalar_strip (side : Bool) :
    ∃ O : Set ℂ, IsOpen O ∧
      (∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        edgeSource side t ∈ O) ∧
      ContMDiffOn IPlane IPlane ∞
        (middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side) O ∧
      ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side
          (frontierBase (physicalEdge side t)) = prescribedCoefficient G D' (physicalEdge side t) := by
  let Ω : Set ℂ := {z | (planeCoordinates z).1 ∈ Ioo (0:ℝ) 1}
  have hx : ContMDiff IPlane 𝓘(ℝ,ℝ) ∞ (fun z : ℂ => (planeCoordinates z).1) :=
    planeCoordinates.contDiff.fst.contMDiff
  refine ⟨Ω,isOpen_Ioo.preimage hx.continuous,?_,?_,?_⟩
  · intro t h0 h1
    change (planeCoordinates (edgeSource side t)).1 ∈ Ioo (0:ℝ) 1
    have ht : 0 < (t:ℝ) ∧ (t:ℝ)<1 := by
      constructor <;> linarith [endpointRoom_pos E]
    cases side <;> simpa [edgeSource] using ht
  · exact (middleCurveCoefficient_smooth G D' side).comp hx.contMDiffOn (fun z hz => hz)
  · intro t h0 h1
    have hxv : (planeCoordinates (frontierBase (physicalEdge side t))).1=(t:ℝ) := by
      rw [←edgeSource_physical]
      cases side <;> simp [edgeSource]
    unfold middleStripCoefficient
    rw [hxv]
    exact middleCurveCoefficient_value G D' side t h0 h1

end Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
