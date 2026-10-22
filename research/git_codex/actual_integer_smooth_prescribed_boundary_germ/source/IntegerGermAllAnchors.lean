import IntegerGermRooms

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

/-- ONE genuinely produced scalar germ for ALL original closed anchors in
SAME D', from the actual integer native inputs. -/
theorem all_anchor_coefficient_germ :
    ∃ O : Set ℂ, IsOpen O ∧
      (∀ p : Frontier, prescribedAnchor E p → (frontierBase p : ℂ) ∈ O) ∧
      ∃ g : ℂ→ℂ, ContMDiffOn IPlane IPlane ∞ g O ∧
        ∀ p : Frontier, prescribedAnchor E p → g (frontierBase p)=prescribedCoefficient G D' p := by
  obtain ⟨Rz,hRz,hfz,hcz⟩ := zero_corner_open_coefficient_room G D'
  obtain ⟨Ro,hRo,hfo,hco⟩ := one_corner_open_coefficient_room G D'
  obtain ⟨Rl,hRl,hcl,hfl,hvl⟩ := middle_scalar_strip G D' false
  obtain ⟨Ru,hRu,hcu,hfu,hvu⟩ := middle_scalar_strip G D' true
  let ρ := endpointRoom E
  let raw : Fin 4 → Set ℂ := ![Rz,Ro,Rl,Ru]
  let R : Fin 4 → Set ℂ := fun i => raw i ∩ anchorWindows ρ i
  let f : Fin 4 → ℂ → ℂ :=
    ![originalCoefficient D'.coordinates (zeroSourceField E B'.beta),
      originalCoefficient D'.coordinates (oneSourceField E B'.beta),
      middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign false,
      middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign true]
  have ho : ∀ i, IsOpen (R i) := by
    intro i
    apply IsOpen.inter _ (anchorWindows_open ρ i)
    fin_cases i <;> assumption
  have hd : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    exact (anchorWindows_disjoint (endpointRoom_pos E) (endpointRoom_le_quarter E) hij).mono
      inter_subset_right inter_subset_right
  have hf : ∀ i, ContMDiffOn IPlane IPlane ∞ (f i) (R i) := by
    intro i
    fin_cases i
    · exact hfz.mono inter_subset_left
    · exact hfo.mono inter_subset_left
    · exact hfl.mono inter_subset_left
    · exact hfu.mono inter_subset_left
  obtain ⟨hsm,hval⟩ := finite_open_scalar_glue R f ho hd hf
  have hs : ∀ side : Bool, ∀ t : unitInterval, prescribedAnchor E (physicalEdge side t) →
      ∃ i, (frontierBase (physicalEdge side t) : ℂ) ∈ R i ∧
        f i (frontierBase (physicalEdge side t))=prescribedCoefficient G D' (physicalEdge side t) := by
    intro side t ha
    have hp : 0<ρ := endpointRoom_pos E
    have hq : ρ≤1/4 := endpointRoom_le_quarter E
    change (physicalEdge side t).val.1≤ρ/8 ∨ 1-ρ/8≤(physicalEdge side t).val.1 ∨
      (ρ≤(physicalEdge side t).val.1 ∧ (physicalEdge side t).val.1≤1-ρ) at ha
    rw [physicalEdge_time] at ha
    rcases ha with hz | ho | hm
    · refine ⟨0,⟨hcz side t hz,?_⟩,zero_anchor_coefficient G D' side t hz⟩
      change (planeCoordinates (frontierBase (physicalEdge side t))).1 < ρ/4
      rw [←edgeSource_physical]
      cases side <;> simp [edgeSource] <;> linarith
    · refine ⟨1,⟨hco side t ho,?_⟩,one_anchor_coefficient G D' side t ho⟩
      change 1-ρ/4 < (planeCoordinates (frontierBase (physicalEdge side t))).1
      rw [←edgeSource_physical]
      cases side <;> simp [edgeSource] <;> linarith
    · cases side
      · refine ⟨2,⟨?_,?_⟩,hvl t hm.1 hm.2⟩
        · rw [←edgeSource_physical]
          exact hcl t hm.1 hm.2
        · change ρ/2 < (planeCoordinates (frontierBase (physicalEdge false t))).1 ∧
            (planeCoordinates (frontierBase (physicalEdge false t))).1 < 1-ρ/2 ∧
            (planeCoordinates (frontierBase (physicalEdge false t))).2 <
              (planeCoordinates (frontierBase (physicalEdge false t))).1 *
                (1-(planeCoordinates (frontierBase (physicalEdge false t))).1)/3
          rw [←edgeSource_physical]
          simp [edgeSource]
          rcases hm with ⟨hm0,hm1⟩
          exact ⟨by linarith,by linarith,by nlinarith [mul_pos (show 0<(t:ℝ) by linarith) (show 0<1-(t:ℝ) by linarith)]⟩
      · refine ⟨3,⟨?_,?_⟩,hvu t hm.1 hm.2⟩
        · rw [←edgeSource_physical]
          exact hcu t hm.1 hm.2
        · change ρ/2 < (planeCoordinates (frontierBase (physicalEdge true t))).1 ∧
            (planeCoordinates (frontierBase (physicalEdge true t))).1 < 1-ρ/2 ∧
            2*(planeCoordinates (frontierBase (physicalEdge true t))).1 *
                (1-(planeCoordinates (frontierBase (physicalEdge true t))).1)/3 <
                  (planeCoordinates (frontierBase (physicalEdge true t))).2
          rw [←edgeSource_physical]
          simp [edgeSource]
          rcases hm with ⟨hm0,hm1⟩
          exact ⟨by linarith,by linarith,by nlinarith [mul_pos (show 0<(t:ℝ) by linarith) (show 0<1-(t:ℝ) by linarith)]⟩
  refine ⟨⋃ i,R i,isOpen_iUnion ho,?_,selectScalar R f,hsm,?_⟩
  · intro p hp
    obtain ⟨t,ht | ht⟩ := CollarFillingInsertion.frontier_lens_edges p.property
    · have he : p=physicalEdge false t := Subtype.ext ht
      rw [he] at hp ⊢
      obtain ⟨i,hi,_⟩ := hs false t hp
      exact mem_iUnion.mpr ⟨i,hi⟩
    · have he : p=physicalEdge true t := Subtype.ext ht
      rw [he] at hp ⊢
      obtain ⟨i,hi,_⟩ := hs true t hp
      exact mem_iUnion.mpr ⟨i,hi⟩
  · intro p hp
    obtain ⟨t,ht | ht⟩ := CollarFillingInsertion.frontier_lens_edges p.property
    · have he : p=physicalEdge false t := Subtype.ext ht
      rw [he] at hp ⊢
      obtain ⟨i,hi,hv⟩ := hs false t hp
      exact (hval i _ hi).trans hv
    · have he : p=physicalEdge true t := Subtype.ext ht
      rw [he] at hp ⊢
      obtain ⟨i,hi,hv⟩ := hs true t hp
      exact (hval i _ hi).trans hv

end Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
