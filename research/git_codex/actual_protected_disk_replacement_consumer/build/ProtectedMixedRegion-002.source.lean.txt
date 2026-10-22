import ProtectedReplacementConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualProtectedDiskReplacement
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open CollarFillingInsertion ActualNativeDualClearingNext
open NormalTubeParallelTransversality ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}
  {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- The concrete compact residual and allowed region for the original fixed
first sphere. The output is useful before choosing a parameter: old hits are
movable, and every relatively replaced disk has all interior hits in the same
compact residual. No transversality or mixed-triple conclusion is assumed. -/
theorem prepare_original_mixed_region (B : ProtectedGenericDisk C F N)
    (G : Set ℂ) (hGo : IsOpen G)
    (hGf : planeCoordinates ⁻¹' frontier lens ⊆ G)
    (havoid : ∀ z ∈ G, planeCoordinates z ∈ interior lens →
      B.beta z ∉ range (normalSlice O T a)) :
    ∃ V : Set ℂ, IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      closure V ⊆ G ∧ IsCompact (closure V) ∧
      IsCompact ((planeCoordinates ⁻¹' lens) \ V) ∧
      ((planeCoordinates ⁻¹' lens) \ V) ⊆ planeCoordinates ⁻¹' interior lens ∧
      IsOpen ((planeCoordinates ⁻¹' interior lens) \ closure V) ∧
      (∀ z ∈ (planeCoordinates ⁻¹' lens) \ V,
        B.beta z ∈ range (normalSlice O T a) →
        z ∈ (planeCoordinates ⁻¹' interior lens) \ closure V) ∧
      ∀ β : ℂ → X,
        RelativeReplacement B.beta β ((planeCoordinates ⁻¹' interior lens) \ closure V) →
        ∀ q ∈ originalInteriorSheetPairs β (normalSlice O T a),
          q.1 ∈ (planeCoordinates ⁻¹' lens) \ V := by
  have hfront : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  obtain ⟨V,hVo,hVf,hVG,hVc⟩ := exists_open_between_and_isCompact_closure
    (compact_coordinate_preimage hfront) hGo hGf
  have hRi : ((planeCoordinates ⁻¹' lens) \ V) ⊆
      planeCoordinates ⁻¹' interior lens := by
    intro z hz
    by_contra hzi
    exact hz.2 (hVf ⟨subset_closure hz.1,hzi⟩)
  refine ⟨V,hVo,hVf,hVG,hVc,
    (compact_coordinate_preimage isCompact_lens).diff hVo,hRi,
    (isOpen_interior.preimage planeCoordinates.continuous).sdiff isClosed_closure,?_,?_⟩
  · intro z hz hhit
    exact ⟨hRi hz,fun hcl => havoid z (hVG hcl) (hRi hz) hhit⟩
  · intro β hrep q hq
    refine ⟨show planeCoordinates q.1 ∈ lens from interior_subset hq.1,?_⟩
    intro hqV
    rcases hrep with ⟨_,D,_,_,_,H,hH,hfix⟩
    have hβ : β q.1 = B.beta q.1 :=
      (hH q.1).2.symm.trans (hfix 1 q.1 (fun hU => hU.2 (subset_closure hqV)))
    exact havoid q.1 (hVG (subset_closure hqV)) hq.1
      ⟨q.2,hq.2.symm.trans hβ⟩

end Poincare4D.ActualProtectedDiskReplacement
#print axioms Poincare4D.ActualProtectedDiskReplacement.prepare_original_mixed_region
