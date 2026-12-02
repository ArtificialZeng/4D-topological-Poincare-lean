import ActualFirstSuccessorWedgeMove

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph (PinchedInterval)
open FiniteKinkFundamentalGroup (basepoint)

variable (T : LevelTree) (v : Vertex T 6)

local notation "W" => BranchVertex T v 1
local notation "G" => FirstGraphFamily T v
local notation "gi" => innerGraphTip T v
local notation "j" => firstCenterGraphTip T v

def firstToCenterWedge : C(FirstGraphAdjunction T v,FirstCenterWedge T v) :=
  (firstCenterCoreCollapse T v).comp (firstMarkedGraphComparison T v)

theorem firstToCenterWedge_child (z : G) :
    firstToCenterWedge T v (firstGraphAdjunctionGraph T v z) = wedgeGraph j z := by
  change firstCenterCoreCollapse T v (firstMarkedGraphComparison T v
    (firstGraphAdjunctionGraph T v z)) = _
  rw [firstMarkedGraphComparison_child]
  rfl

theorem firstToCenterWedge_parent (p : FirstParentTree T v) :
    firstToCenterWedge T v
      (firstGraphAdjunctionTree T v (intervalAttachmentIn (firstTreeLeaves T v) p)) =
      wedgePoint j := by
  change firstCenterCoreCollapse T v (firstMarkedGraphComparison T v
    (firstGraphRegroupHomeomorph T v (firstSuccessorParentCell T v p))) = _
  rw [firstMarkedGraphComparison_parent]
  rfl

def firstWedgeCollar (w : W) : C(I,FirstCenterWedge T v) :=
  (firstToCenterWedge T v).comp ((firstGraphAdjunctionTree T v).comp
    ⟨fun t => adjunctionCell (fun w : W => (w,(1:I))) (firstTreeLeaves T v) (w,t),
      (continuous_adjunctionCell _ _).comp (continuous_const.prodMk continuous_id)⟩)

theorem firstWedgeCollar_zero (w : W) : firstWedgeCollar T v w 0 = wedgeGraph j (gi w) := by
  change firstToCenterWedge T v
    (firstGraphAdjunctionTree T v (firstConnectingTreeTip T v w)) = _
  change firstToCenterWedge T v
    (adjunctionLower (i := gi) (firstConnectingTreeTip T v) (firstConnectingTreeTip T v w)) = _
  rw [← adjunction_coherence gi (firstConnectingTreeTip T v) w]
  exact firstToCenterWedge_child T v (gi w)

theorem firstWedgeCollar_one (w : W) : firstWedgeCollar T v w 1 = wedgePoint j := by
  change firstToCenterWedge T v
    (firstGraphAdjunctionTree T v (adjunctionCell (fun w : W => (w,(1:I))) (firstTreeLeaves T v) (w,1))) = _
  rw [adjunction_coherence (fun w : W => (w,(1:I))) (firstTreeLeaves T v) w]
  exact firstToCenterWedge_parent T v (firstParentTreeLeaf T v w)

private def componentProjection (w : W) : C(G,PinchedInterval (FirstCount T v w)) :=
  ⟨fun z => if h : z.1 = w then h ▸ z.2 else basepoint (FirstCount T v w), by
    classical
    apply continuous_sigma
    intro u
    by_cases h : u = w
    · subst u
      simp only
      exact continuous_id
    · simpa [h] using (continuous_const :
        Continuous (fun _ : PinchedInterval (FirstCount T v u) => basepoint (FirstCount T v w)))⟩

private theorem componentProjection_center (w u : W) :
    componentProjection T v w (j u) = basepoint (FirstCount T v w) := by
  by_cases h : u = w
  · subst u
    simp [componentProjection,firstCenterGraphTip]
  · simp [componentProjection,firstCenterGraphTip,h]

private def wedgeComponent (w : W) : C(FirstCenterWedge T v,PinchedInterval (FirstCount T v w)) :=
  ⟨Quot.lift (Sum.elim (componentProjection T v w) (ContinuousMap.const Unit (basepoint _))) (by
    rintro _ _ ⟨u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact componentProjection_center T v w u
    · exact (componentProjection_center T v w u).symm),
    continuous_adjunction_lift _ _ _ ((componentProjection T v w).continuous.sumElim continuous_const)⟩

private theorem wedgeComponent_graph (w : W) (z : PinchedInterval (FirstCount T v w)) :
    wedgeComponent T v w (wedgeGraph j ⟨w,z⟩) = z := by
  change componentProjection T v w ⟨w,z⟩ = _
  simp [componentProjection]

def firstWedgeAxisMotion : (innerGraphTip T v).Homotopy (firstCenterGraphTip T v) := by
  classical
  let F (w : W) : C(I,G) :=
    (ContinuousMap.sigmaMk (X := fun w : W => PinchedInterval (FirstCount T v w)) w).comp
      ((wedgeComponent T v w).comp (firstWedgeCollar T v w))
  let F' : C(I × W,G) := ⟨fun p => F p.2 p.1,by
    change Continuous ((fun p : W × I => F p.1 p.2) ∘ Prod.swap)
    apply Continuous.comp _ continuous_swap
    rw [continuous_prod_of_discrete_left]
    exact fun w => (F w).continuous⟩
  refine ⟨F', ?_, ?_⟩
  · intro w
    change (⟨w,wedgeComponent T v w (firstWedgeCollar T v w 0)⟩ : G) = gi w
    rw [firstWedgeCollar_zero]
    exact congrArg (Sigma.mk w) (wedgeComponent_graph T v w _)
  · intro w
    change (⟨w,wedgeComponent T v w (firstWedgeCollar T v w 1)⟩ : G) = j w
    rw [firstWedgeCollar_one]
    rfl

theorem firstWedgeAxisMotion_read (w : W) (u : I) :
    wedgeGraph j (firstWedgeAxisMotion T v (u,w)) = firstWedgeCollar T v w u := by
  change wedgeGraph j ⟨w,wedgeComponent T v w (firstWedgeCollar T v w u)⟩ = _
  have h : firstWedgeCollar T v w u =
      firstCenterCoreCollapse T v (firstMarkedGraphComparison T v
        (firstGraphRegroupHomeomorph T v (firstSuccessorCollarCell T v w u))) := rfl
  rcases firstMarkedGraphComparison_collar T v w u with ⟨p,hp⟩ | ⟨z,hz⟩
  · rw [h,hp]
    change wedgeGraph j ⟨w,basepoint (FirstCount T v w)⟩ = wedgePoint j
    exact adjunction_coherence j (fun _ => ()) w
  · rw [h,hz]
    change wedgeGraph j ⟨w,wedgeComponent T v w (wedgeGraph j ⟨w,z⟩)⟩ = wedgeGraph j ⟨w,z⟩
    rw [wedgeComponent_graph]

/-- The marked wedge comparison is supplied by the actual normalized collar
paths and the point HEP on the child graphs. -/
theorem firstSuccessorMarkedWedgeLeaf_holds : FirstSuccessorMarkedWedgeLeaf T v := by
  let H := firstWedgeAxisMotion T v
  obtain ⟨E,hE₀,hE⟩ := firstAxisTipHEP T v (wedgeGraph j)
    ((wedgeGraph j).comp H.toContinuousMap) (fun w => congrArg (wedgeGraph j) (H.apply_zero w))
  obtain ⟨e,hpoint,hgraph⟩ := wedgeMove_equiv (firstAxisTipHEP T v) (firstCenterTipHEP T v)
    H E hE₀ hE
  let Ec : C(I × FirstConnectingTree T v,FirstCenterWedge T v) :=
    ((firstToCenterWedge T v).comp (firstGraphAdjunctionTree T v)).comp
      (intervalAttachmentMotion (firstTreeLeaves T v))
  let h := ParametricAdjunction.desc gi (firstConnectingTreeTip T v) E Ec (fun u w => by
    change E (u,gi w) = firstWedgeCollar T v w (attachedIntervalTime u 0)
    have ht : attachedIntervalTime u 0 = u := Subtype.ext (by
      change (1-(u:ℝ))*0+u = (u:ℝ)
      ring)
    rw [hE,ht]
    exact firstWedgeAxisMotion_read T v w u)
  refine ⟨e, ⟨⟨h,?_,?_⟩⟩⟩
  · intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | x
      · exact (hE₀ x).trans (firstToCenterWedge_child T v x).symm
      · change ((firstToCenterWedge T v).comp (firstGraphAdjunctionTree T v))
          (intervalAttachmentCollapse (firstTreeLeaves T v) (0,x)) = _
        rw [ContinuousMap.Homotopy.apply_zero]
        rfl
  · intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | x
      · exact (hgraph x).symm
      · change ((firstToCenterWedge T v).comp (firstGraphAdjunctionTree T v))
          (intervalAttachmentCollapse (firstTreeLeaves T v) (1,x)) = e (wedgePoint gi)
        rw [ContinuousMap.Homotopy.apply_one,hpoint]
        exact firstToCenterWedge_parent T v (intervalAttachmentRetract (firstTreeLeaves T v) x)

theorem firstSuccessorSpineEquivalence :
    ∃ e : FirstSuccessorComplex T v ≃ₕ Branch T v 1,
      e.toFun = firstSuccessorComplexMap T v :=
  firstSuccessorSpineEquivalence_of_markedWedge T v (firstSuccessorMarkedWedgeLeaf_holds T v)

end Poincare4D.ActualMitosis
