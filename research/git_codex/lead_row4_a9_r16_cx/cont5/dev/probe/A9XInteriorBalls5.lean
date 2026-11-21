import A9XInteriorJacobian5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

abbrev NativeEuclideanFour := EuclideanSpace ℝ (Fin 4)

def fourEuclideanEquiv : FourSpace ≃L[ℝ] NativeEuclideanFour :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [FourSpace,Module.finrank_prod,Complex.finrank_real_complex])

private theorem chart_image_coordinates_open {Q : LevelTree}
    (e : OpenPartialHomeomorph (Handle Q) FourSpace) :
    IsOpen (handleCoordinates '' e.source) := by
  let f := handleCoordinates ∘ e.symm
  have ho := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
    (E := FourSpace) (F := FourSpace) rfl e.open_target
    ((handleCoordinates_embedding Q).continuous.comp_continuousOn e.continuousOn_symm)
    ((handleCoordinates_embedding Q).injective.comp_injOn e.symm.injOn)
  have he : f '' e.target = handleCoordinates '' e.source := by
    have h : e.symm '' e.target = e.source := e.symm.image_source_eq_target
    rw [image_comp,h]
  exact he ▸ ho

theorem stageInteriorCoordinateImage_open {Q : LevelTree} (S : SmoothStage Q 2) :
    IsOpen (handleCoordinates '' stageInteriorInHandle Q) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,hx,rfl⟩
  let e := interiorHandleChart S (fun _ => false) x
  have he : e.source ⊆ stageInteriorInHandle Q := interiorHandleChart_source_subset S _ x
  exact ⟨handleCoordinates '' e.source,image_mono he,chart_image_coordinates_open e,
    mem_image_of_mem _ (interiorHandleChart_mem S _ x hx)⟩

abbrev interiorCoordinates {Q : LevelTree} :
    stageInteriorInHandle Q → FourSpace := fun x => handleCoordinates x.val

private theorem interiorCoordinates_openEmbedding {Q : LevelTree} (S : SmoothStage Q 2) :
    IsOpenEmbedding (interiorCoordinates (Q := Q)) := by
  have h : IsEmbedding (interiorCoordinates (Q := Q)) :=
    (handleCoordinates_embedding Q).comp IsEmbedding.subtypeVal
  exact ⟨h,by
    rw [show range (interiorCoordinates (Q := Q)) = handleCoordinates '' stageInteriorInHandle Q by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.val,y.property,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy⟩,rfl⟩]
    exact stageInteriorCoordinateImage_open S⟩

def stageInteriorReference {Q : LevelTree} (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) : OpenPartialHomeomorph (Handle Q) FourSpace :=
  let U : TopologicalSpace.Opens (Handle Q) := ⟨stageInteriorInHandle Q,stageInteriorInHandle_open S⟩
  (U.openPartialHomeomorphSubtypeCoe hN).symm.trans
    ((interiorCoordinates_openEmbedding S).toOpenPartialHomeomorph interiorCoordinates)

theorem stageInteriorReference_source {Q : LevelTree} (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) :
    (stageInteriorReference S hN).source = stageInteriorInHandle Q := by
  ext x
  simp [stageInteriorReference]

theorem stageInteriorReference_actual {Q : LevelTree} (S : SmoothStage Q 2)
    (a : FiniteBranchingPlumbingTower.PortIndex Q 1) :
    Nonempty (stageInteriorInHandle Q) := ⟨⟨_,stageInteriorInHandle_actual S a⟩⟩

private theorem ball_radius_exists {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    let e := interiorHandleChart S (fun _ => false) x
    ∃ r : ℝ, 0 < r ∧ ball (e x) r ⊆ e.target := by
  let e := interiorHandleChart S (fun _ => false) x
  exact Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source (interiorHandleChart_mem S _ x hx)))

def interiorBallChart {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    OpenPartialHomeomorph (Handle Q) FourSpace :=
  let e := interiorHandleChart S (fun _ => false) x
  (e.symm.restr (ball (e x) (ball_radius_exists S x hx).choose)).symm

theorem interiorBallChart_source {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    let e := interiorHandleChart S (fun _ => false) x
    (interiorBallChart S x hx).source =
      e.symm '' ball (e x) (ball_radius_exists S x hx).choose := by
  let e := interiorHandleChart S (fun _ => false) x
  let B := ball (e x) (ball_radius_exists S x hx).choose
  have h₁ : B ⊆ e.target := (ball_radius_exists S x hx).choose_spec.2
  change (e.symm.restr B).target = e.symm '' B
  rw [← (e.symm.restr B).image_source_eq_target]
  change e.symm '' (e.symm.restr B).source = _
  rw [OpenPartialHomeomorph.restr_source' _ _ Metric.isOpen_ball]
  change e.symm '' (e.target ∩ B) = e.symm '' B
  rw [inter_eq_right.mpr h₁]

theorem interiorBallChart_source_subset {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    (interiorBallChart S x hx).source ⊆ (interiorHandleChart S (fun _ => false) x).source := by
  rw [interiorBallChart_source]
  rintro _ ⟨v,hv,rfl⟩
  exact (interiorHandleChart S (fun _ => false) x).map_target ((ball_radius_exists S x hx).choose_spec.2 hv)

theorem interiorBallChart_mem {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) : x ∈ (interiorBallChart S x hx).source := by
  rw [interiorBallChart_source]
  let e := interiorHandleChart S (fun _ => false) x
  exact ⟨e x,mem_ball_self (ball_radius_exists S x hx).choose_spec.1,
    e.left_inv (interiorHandleChart_mem S _ x hx)⟩

theorem interiorBallChart_preconnected {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) : IsPreconnected (interiorBallChart S x hx).source := by
  rw [interiorBallChart_source]
  let e := interiorHandleChart S (fun _ => false) x
  exact (convex_ball _ _).isPreconnected.image _ (e.continuousOn_symm.mono
    (ball_radius_exists S x hx).choose_spec.2)

end Poincare4D.A9X
