import ActualMiddleScalarStrips

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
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


open ActualPrescribedFramingConsumerSpec

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

open ActualMiddleGermNextSpec

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))


theorem zeroSourceField_smoothAt_of_old_germ
    (z : ℂ) (hnew : B'.beta =ᶠ[𝓝 z] B.beta)
    (hK : planeCoordinates z∈interior B.K) (hP : planeCoordinates z∈zeroPatch E.edges.F.width) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨B'.beta y,zeroSourceField E B'.beta y⟩ : TangentBundle JFour X)) z := by
  have hδ : E.edges.F.width/16≤(1/8:ℝ) := by linarith [E.edges.F.width_small]
  have him : planeCoordinates z∈sourceCornerHomeoZero '' openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := hP
    exact ⟨q,hq,(sourceCornerHomeoZero_eq hδ hq).trans hqz⟩
  have hsq : sourceCornerHomeoZero.symm (planeCoordinates z)∈openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := him
    simpa only [←hqz,sourceCornerHomeoZero.symm_apply_apply] using hq
  have hrad : E.edges.F.width/16≤E.edges.F.C₀.radius := by
    linarith [E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.width_pos]
  have hsq' : sourceCornerHomeoZero.symm (planeCoordinates z)∈openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> linarith [hsq.1.1,hsq.1.2,hsq.2.1,hsq.2.2]
  have hi := ((zero_source_smooth hδ).2.contDiffAt
    ((sourceCornerHomeoZero.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds him)).comp z
      planeCoordinates.contDiff.contDiffAt
  have hv := ((originalZeroField_smooth E).contMDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq')).comp z hi.contMDiffAt
  apply native_cast_germ_smoothAt _ B'.beta _ z ?_ hv
  exact hnew.trans (old_zero_source_germ z hK hP)

theorem oneSourceField_smoothAt_of_old_germ
    (z : ℂ) (hnew : B'.beta =ᶠ[𝓝 z] B.beta)
    (hK : planeCoordinates z∈interior B.K) (hP : planeCoordinates z∈onePatch E.edges.F.width) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨B'.beta y,oneSourceField E B'.beta y⟩ : TangentBundle JFour X)) z := by
  have hδ : E.edges.F.width/16≤(1/8:ℝ) := by linarith [E.edges.F.width_small]
  have him : planeCoordinates z∈sourceCornerHomeoOne '' openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := hP
    exact ⟨q,hq,(sourceCornerHomeoOne_eq hδ hq).trans hqz⟩
  have hsq : sourceCornerHomeoOne.symm (planeCoordinates z)∈openSquare (E.edges.F.width/16) := by
    obtain ⟨q,hq,hqz⟩ := him
    simpa only [←hqz,sourceCornerHomeoOne.symm_apply_apply] using hq
  have hrad : E.edges.F.width/16≤E.edges.F.C₁.radius := by
    linarith [E.edges.F.width_one,E.edges.F.C₁.width_le_radius,E.edges.F.C₁.width_pos]
  have hsq' : sourceCornerHomeoOne.symm (planeCoordinates z)∈openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> linarith [hsq.1.1,hsq.1.2,hsq.2.1,hsq.2.2]
  have hi := ((one_source_smooth hδ).2.contDiffAt
    ((sourceCornerHomeoOne.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds him)).comp z
      planeCoordinates.contDiff.contDiffAt
  have hv := ((originalOneField_smooth E).contMDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq')).comp z hi.contMDiffAt
  apply native_cast_germ_smoothAt _ B'.beta _ z ?_ hv
  exact hnew.trans (old_one_source_germ z hK hP)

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

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
