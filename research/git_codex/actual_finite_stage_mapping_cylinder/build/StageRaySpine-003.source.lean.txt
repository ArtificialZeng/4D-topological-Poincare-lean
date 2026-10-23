import StageRayPasting

/-! Zero-time values land on the ORIGINAL finite Stage connecting spine. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder
open ActualStageConnectingSpine ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR
open ActualGlobalPortRay CoreFramedTubeBridge
variable (T : LevelTree) (N : ℕ)

theorem blockCore_mem_spine (d : ℕ) (hd : d ≤ N) (v : Vertex T d)
    (x : FiniteKinkPlumbing.Space (T.sign d v)) (hx : x ∈ range (FiniteKinkCore.coreDisk (T.sign d v))) :
    stageBlock T N d hd v x ∈ connectingSpine T N :=
  Or.inl (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd,mem_iUnion.mpr ⟨v,x,hx,rfl⟩⟩⟩)

theorem centerRay_mem_spine (d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) (z : loopCircle) (t : I) :
    stageBlock T N d ((Nat.le_succ d).trans hd) v
      (blockRay (T.sign d v) (originalPositiveTube (T.sign d v) k
        (z,ExplicitFiniteGeneratorTubes.center (T.sign d v) k),t)) ∈ connectingSpine T N := by
  have aux : ∀ (w : Vertex T (d+1)),
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (blockRay (T.sign d (T.children d w).1)
          (originalPositiveTube (T.sign d (T.children d w).1) (T.children d w).2
            (z,ExplicitFiniteGeneratorTubes.center (T.sign d (T.children d w).1) (T.children d w).2),t))
        ∈ connectingSpine T N := by
    intro w
    let s := T.sign d (T.children d w).1
    let j := (T.children d w).2
    let m := T.kinkCount (d+1) w
    let c := (FiniteOuterCoordinates.circleCoordinate m).symm z
    have he : explicitAttachMap s (fun _ => m) j (c,GlobalPlumbingCore.normalZero) =
        ExplicitFiniteGeneratorTubes.tube s j (z,ExplicitFiniteGeneratorTubes.center s j) := by
      change ExplicitFiniteGeneratorTubes.tube s j
        (FiniteOuterCoordinates.torusCoordinates m _ _ (c,GlobalPlumbingCore.normalZero)) = _
      rw [FiniteOuterCoordinates.torusCoordinates_core]
      change ExplicitFiniteGeneratorTubes.tube s j
        ((FiniteOuterCoordinates.circleCoordinate m) ((FiniteOuterCoordinates.circleCoordinate m).symm z),_) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨d,mem_iUnion.mpr ⟨hd,mem_iUnion.mpr ⟨w,
      mappingCylinderProduct (edgeProjection T d w) (c,t),?_⟩⟩⟩
    change stageBlock T N d _ _ (connectorIn s m j (mappingCylinderProduct _ (c,t))) = _
    rw [connectorIn_product,he]
    rfl
  let Q : (Σ u : Vertex T d, Fin (T.kinkCount d u)) → Prop := fun uk =>
    stageBlock T N d ((Nat.le_succ d).trans hd) uk.1
      (blockRay (T.sign d uk.1) (originalPositiveTube (T.sign d uk.1) uk.2
        (z,ExplicitFiniteGeneratorTubes.center (T.sign d uk.1) uk.2),t)) ∈ connectingSpine T N
  obtain ⟨w,hw⟩ := (T.children d).surjective ⟨v,k⟩
  exact Eq.mp (congrArg Q hw) (aux w)

theorem expandedSpine_mem_spine (d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (x : FiniteKinkPlumbing.Space (T.sign d v)) (hx : x ∈ ActualMultiportCoreNDR.allPortSpine (T.sign d v)) :
    stageBlock T N d ((Nat.le_succ d).trans hd) v x ∈ connectingSpine T N := by
  rcases hx with hc | ⟨k,z,t,rfl⟩
  · exact blockCore_mem_spine T N d _ v x hc
  · exact centerRay_mem_spine T N d hd v k z t

theorem localRay_zero_mem (d : ℕ) (hd : d ≤ N) (v : Vertex T d) (a : LocalBoundary T N d v) :
    stageBlock T N d hd v (localRay T N d v (a,0)) ∈ connectingSpine T N := by
  classical
  by_cases h : d < N
  · simp only [localRay,dite_eq_left h,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
    exact expandedSpine_mem_spine T N d (Nat.succ_le_of_lt h) v _
      (globalRay_zero _ _ _ _ _ _ _)
  · simp only [localRay,dite_eq_right h,ContinuousMap.comp_apply,ContinuousMap.coe_mk,blockRay_zero]
    exact blockCore_mem_spine T N d hd v _ (blockProjection (T.sign d v) _).property

variable (h : RayCompatible T N)

theorem gluedRay_zero_mem (a : PositiveBoundary T N) :
    gluedRay T N h (a,0) ∈ connectingSpine T N := by
  have ha : a ∈ ⋃ i : BlockIndex T N, piece T N i := by rw [piece_cover]; trivial
  obtain ⟨i,b,hb⟩ := mem_iUnion.mp ha
  rw [←hb,gluedRay_local]
  exact localRay_zero_mem T N i.1 _ i.2 b

def stageProjection : C(PositiveBoundary T N,Spine T N) :=
  ⟨fun a => ⟨gluedRay T N h (a,0),gluedRay_zero_mem T N h a⟩,
    ((gluedRay T N h).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

end Poincare4D.ActualFiniteStageRays
