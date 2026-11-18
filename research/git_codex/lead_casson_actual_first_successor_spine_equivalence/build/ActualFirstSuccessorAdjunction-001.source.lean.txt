import ActualFirstSuccessorFilledCore
import ActualFirstSuccessorTreeCollapse

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteChildTraceHomotopy (componentConstants)

section Glue
variable {A B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  (i : A → B) (f : A → X)

private def adjCell : C(B,AdjunctionSpace i f) :=
  ⟨adjunctionCell i f,continuous_adjunctionCell i f⟩

private def adjLower : C(X,AdjunctionSpace i f) :=
  ⟨adjunctionLower (i := i) f,continuous_adjunctionLower i f⟩

private def adjDesc (g : C(B,Y)) (h : C(X,Y)) (coh : ∀ a, g (i a) = h (f a)) :
    C(AdjunctionSpace i f,Y) :=
  ⟨Quot.lift (Sum.elim g h) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact coh a
      · exact (coh a).symm),
    continuous_adjunction_lift _ _ _ (g.continuous.sumElim h.continuous)⟩

end Glue

variable (T : LevelTree) (v : Vertex T 6)

/-- Regroup the original physical tree and collar arcs before adjoining the child graphs. -/
abbrev FirstGraphAdjunction :=
  AdjunctionSpace (innerGraphTip T v) (firstConnectingTreeTip T v)

def firstGraphAdjunctionGraph : C(FirstGraphFamily T v,FirstGraphAdjunction T v) :=
  adjCell (innerGraphTip T v) (firstConnectingTreeTip T v)

def firstGraphAdjunctionTree : C(FirstConnectingTree T v,FirstGraphAdjunction T v) :=
  adjLower (innerGraphTip T v) (firstConnectingTreeTip T v)

private def firstTreeArcCell : C(BranchVertex T v 1 × I,FirstConnectingTree T v) :=
  adjCell (fun w : BranchVertex T v 1 => (w,(1:I))) (firstTreeLeaves T v)

private def firstRegroupChild : C(FirstChildComplex T v,FirstGraphAdjunction T v) :=
  adjDesc (collarArcFoot T v) (innerGraphTip T v)
    ((firstGraphAdjunctionTree T v).comp (firstTreeArcCell T v)) (firstGraphAdjunctionGraph T v)
    (fun w => (adjunction_coherence (innerGraphTip T v) (firstConnectingTreeTip T v) w).symm)

def firstGraphRegroup : C(FirstSuccessorComplex T v,FirstGraphAdjunction T v) :=
  adjDesc (firstParentTreeLeaf T v) (firstChildComplexTip T v)
    ((firstGraphAdjunctionTree T v).comp (intervalAttachmentIn (firstTreeLeaves T v)))
    (firstRegroupChild T v) (fun w => congrArg (firstGraphAdjunctionTree T v)
      (adjunction_coherence (fun w : BranchVertex T v 1 => (w,(1:I))) (firstTreeLeaves T v) w).symm)

private def firstRegroupTreeBack : C(FirstConnectingTree T v,FirstSuccessorComplex T v) :=
  adjDesc (fun w : BranchVertex T v 1 => (w,(1:I))) (firstTreeLeaves T v)
    ((adjLower (firstParentTreeLeaf T v) (firstChildComplexTip T v)).comp
      (adjCell (collarArcFoot T v) (innerGraphTip T v)))
    (adjCell (firstParentTreeLeaf T v) (firstChildComplexTip T v))
    (firstSuccessorCollarCell_one T v)

def firstGraphRegroupBack : C(FirstGraphAdjunction T v,FirstSuccessorComplex T v) :=
  adjDesc (innerGraphTip T v) (firstConnectingTreeTip T v)
    ((adjLower (firstParentTreeLeaf T v) (firstChildComplexTip T v)).comp
      (adjLower (collarArcFoot T v) (innerGraphTip T v))) (firstRegroupTreeBack T v)
    (fun w => (firstSuccessorCollarCell_zero T v w).symm)

def firstGraphRegroupHomeomorph : FirstSuccessorComplex T v ≃ₜ FirstGraphAdjunction T v where
  toFun := firstGraphRegroup T v
  invFun := firstGraphRegroupBack T v
  left_inv p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with p | p
      · rfl
      · induction p using Quot.ind with
        | mk p => rcases p with p | p <;> rfl
  right_inv p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with p | p
      · rfl
      · induction p using Quot.ind with
        | mk p => rcases p with p | p <;> rfl
  continuous_toFun := (firstGraphRegroup T v).continuous
  continuous_invFun := (firstGraphRegroupBack T v).continuous

theorem firstGraphRegroup_graph (x : FirstGraphFamily T v) :
    firstGraphRegroupHomeomorph T v (firstSuccessorGraphCell T v x) =
      firstGraphAdjunctionGraph T v x := rfl

theorem firstGraphRegroup_collar (w : BranchVertex T v 1) (t : I) :
    firstGraphRegroupHomeomorph T v (firstSuccessorCollarCell T v w t) =
      firstGraphAdjunctionTree T v (firstTreeArcCell T v (w,t)) := rfl

/-- The normalized space consists of the filled parent and the original child
bodies with precisely the child centers identified. -/
abbrev FirstFilledAdjunction :=
  AdjunctionSpace (firstChildCenters T v) (firstFilledParentCore T v)

def firstFilledAdjunctionChild : C(FirstChildren T v,FirstFilledAdjunction T v) :=
  adjCell (firstChildCenters T v) (firstFilledParentCore T v)

def firstFilledAdjunctionCore : C(FirstFilledParent T v,FirstFilledAdjunction T v) :=
  adjLower (firstChildCenters T v) (firstFilledParentCore T v)

def firstNormalizedRegroupBack : C(FirstFilledAdjunction T v,FirstNormalizedSpan T v) :=
  adjDesc (firstChildCenters T v) (firstFilledParentCore T v)
    ((cell (componentConstants (FirstSign T v)) (firstGraphMark T v)).comp
      (mappingCylinderOriginal (componentConstants (FirstSign T v))))
    (firstFilledParentMap T v) (fun _ => rfl)

private def firstNormalizedRegroupCylinder :
    C(MappingCylinder (componentConstants (FirstSign T v)),FirstFilledAdjunction T v) :=
  let j := firstTraceIndex T v
  let f := firstGraphMark T v
  mappingCylinderDesc (componentConstants (FirstSign T v))
    ((firstFilledAdjunctionCore T v).comp ((cell j f).comp (mappingCylinderProduct j)))
    (firstFilledAdjunctionChild T v) (fun a => by
      change firstFilledAdjunctionCore T v (cell j f (mappingCylinderProduct j (a,0))) =
        firstFilledAdjunctionChild T v (firstChildCenters T v a.1)
      rw [mappingCylinder_seam]
      exact (adjunction_coherence (firstChildCenters T v) (firstFilledParentCore T v) a.1).symm)

def firstNormalizedRegroup : C(FirstNormalizedSpan T v,FirstFilledAdjunction T v) :=
  adjDesc (freeEnd (componentConstants (FirstSign T v))) (firstGraphMark T v)
    (firstNormalizedRegroupCylinder T v)
    ((firstFilledAdjunctionCore T v).comp (lower (firstTraceIndex T v) (firstGraphMark T v)))
    (fun a => congrArg (firstFilledAdjunctionCore T v)
      (seam (firstTraceIndex T v) (firstGraphMark T v) a))

def firstNormalizedRegroupHomeomorph : FirstNormalizedSpan T v ≃ₜ FirstFilledAdjunction T v where
  toFun := firstNormalizedRegroup T v
  invFun := firstNormalizedRegroupBack T v
  left_inv p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with p | p
      · induction p using Quot.ind with
        | mk p => rcases p with p | p <;> rfl
      · rfl
  right_inv p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with p | p
      · rfl
      · induction p using Quot.ind with
        | mk p =>
          rcases p with p | p
          · induction p using Quot.ind with
            | mk p =>
              rcases p with p | w
              · rfl
              · exact adjunction_coherence (firstChildCenters T v) (firstFilledParentCore T v) w
          · rfl
  continuous_toFun := (firstNormalizedRegroup T v).continuous
  continuous_invFun := (firstNormalizedRegroupBack T v).continuous

theorem firstNormalizedRegroup_child (b : FirstChildren T v) :
    firstNormalizedRegroupHomeomorph T v
      (cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (mappingCylinderOriginal (componentConstants (FirstSign T v)) b)) =
      firstFilledAdjunctionChild T v b := rfl

theorem firstNormalizedRegroup_core (p : FirstFilledParent T v) :
    firstNormalizedRegroupHomeomorph T v (firstFilledParentMap T v p) =
      firstFilledAdjunctionCore T v p := by
  change firstNormalizedRegroupHomeomorph T v
      ((firstNormalizedRegroupHomeomorph T v).symm (firstFilledAdjunctionCore T v p)) = _
  exact (firstNormalizedRegroupHomeomorph T v).apply_symm_apply _

open FiniteKinkCoreGraph (PinchedInterval axisInclusion)
open FiniteKinkParentReplacement (projection inclusion)

private theorem zeroGraph_center {n : ℕ} (sgn : Fin n → Bool) :
    inclusion sgn (FiniteKinkFundamentalGroup.basepoint n) =
      FiniteChildTraceHomotopy.basepoint sgn := by
  change FiniteKinkFundamentalGroup.actualBasepoint sgn = _
  rw [FiniteKinkFundamentalGroup.actualBasepoint_formula]
  unfold FiniteChildTraceHomotopy.basepoint FiniteOuterCoordinates.coreDisk
  change FiniteKinkCore.coreDisk sgn (axisInclusion n (FiniteKinkFundamentalGroup.zeroParameter n)) =
    FiniteKinkCore.coreDisk sgn
      (FiniteOuterCoordinates.sourceCell n ((FiniteOuterCoordinates.sourceCell n).symm
        (FiniteChildTraceHomotopy.sourceZero n)))
  rw [Homeomorph.apply_symm_apply]
  rfl

def firstCenterGraphTip : C(BranchVertex T v 1,FirstGraphFamily T v) :=
  ⟨fun w => ⟨w,FiniteKinkFundamentalGroup.basepoint (FirstCount T v w)⟩,
    continuous_of_discreteTopology⟩

def firstChildGraphInclusion : C(FirstGraphFamily T v,FirstChildren T v) :=
  ⟨fun a => ⟨a.1,inclusion (FirstSign T v a.1) a.2⟩,
    continuous_sigma fun w => continuous_sigmaMk.comp (inclusion (FirstSign T v w)).continuous⟩

def firstChildGraphProjection : C(FirstChildren T v,FirstGraphFamily T v) :=
  ⟨fun a => ⟨a.1,projection (FirstSign T v a.1) a.2⟩,
    continuous_sigma fun w => continuous_sigmaMk.comp (projection (FirstSign T v w)).continuous⟩

theorem firstChildGraphInclusion_center (w : BranchVertex T v 1) :
    firstChildGraphInclusion T v (firstCenterGraphTip T v w) = firstChildCenters T v w :=
  congrArg (Sigma.mk w) (zeroGraph_center (FirstSign T v w))

theorem firstChildGraphProjection_left (a : FirstGraphFamily T v) :
    firstChildGraphProjection T v (firstChildGraphInclusion T v a) = a :=
  congrArg (Sigma.mk a.1) (FiniteParentTraceHomotopy.projection_inclusion _ _)

abbrev FirstFilledGraphAdjunction :=
  AdjunctionSpace (firstCenterGraphTip T v) (firstFilledParentCore T v)

def firstFilledGraphInclusion : C(FirstFilledGraphAdjunction T v, FirstFilledAdjunction T v) :=
  adjDesc (firstCenterGraphTip T v) (firstFilledParentCore T v)
    ((firstFilledAdjunctionChild T v).comp (firstChildGraphInclusion T v))
    (firstFilledAdjunctionCore T v) (fun w =>
      (congrArg (firstFilledAdjunctionChild T v) (firstChildGraphInclusion_center T v w)).trans
        (adjunction_coherence (firstChildCenters T v) (firstFilledParentCore T v) w))

def firstFilledGraphProjection : C(FirstFilledAdjunction T v,FirstFilledGraphAdjunction T v) :=
  adjDesc (firstChildCenters T v) (firstFilledParentCore T v)
    ((adjCell (firstCenterGraphTip T v) (firstFilledParentCore T v)).comp (firstChildGraphProjection T v))
    (adjLower (firstCenterGraphTip T v) (firstFilledParentCore T v)) (fun w => by
      change adjunctionCell (firstCenterGraphTip T v) (firstFilledParentCore T v)
        (firstChildGraphProjection T v (firstChildCenters T v w)) =
        adjunctionLower (i := firstCenterGraphTip T v) (firstFilledParentCore T v)
          (firstFilledParentCore T v w)
      rw [← firstChildGraphInclusion_center T v w,firstChildGraphProjection_left]
      exact adjunction_coherence (firstCenterGraphTip T v) (firstFilledParentCore T v) w)

private def childGraphMotion {n : ℕ} (sgn : Fin n → Bool) :
    (ContinuousMap.id (FiniteKinkPlumbing.Space sgn)).Homotopy
      ((inclusion sgn).comp (projection sgn)) := by
  let D := FiniteKinkRetraction.strongDeformationRetractActualCore sgn
  let E := FiniteKinkCoreGraph.strongDeformationRetractGraph sgn
  let j := ParentSDRAttachment.inclusion (FiniteKinkCoreGraph.CoreImage sgn)
  let e := FiniteKinkCoreGraph.intervalQuotientHomeomorph sgn
  let H := (ContinuousMap.Homotopy.refl j).comp
    (E.homotopy.toHomotopy.compContinuousMap D.retraction)
  refine D.homotopy.toHomotopy.trans (H.cast (ContinuousMap.ext fun x => rfl) ?_)
  apply ContinuousMap.ext
  intro x
  change (E.retraction (D.retraction x)).val.val =
    (e (e.symm (E.retraction (D.retraction x)))).val.val
  rw [Homeomorph.apply_symm_apply]

private theorem childGraphMotion_fixed {n : ℕ} (sgn : Fin n → Bool) (u : I)
    (z : PinchedInterval n) :
    childGraphMotion sgn (u,inclusion sgn z) = inclusion sgn z := by
  let D := FiniteKinkRetraction.strongDeformationRetractActualCore sgn
  let E := FiniteKinkCoreGraph.strongDeformationRetractGraph sgn
  let p := FiniteKinkCoreGraph.intervalQuotientHomeomorph sgn z
  have hr : D.retraction (inclusion sgn z) = p.val :=
    Subtype.ext (D.retraction_eq p.val.property)
  unfold childGraphMotion
  rw [Homotopy.trans_apply]
  split_ifs with h
  · exact D.homotopy_fixed_on _ p.val.property
  · change (E.homotopy (_, D.retraction (inclusion sgn z))).val = _
    rw [hr, E.homotopy_fixed_on _ p.property]
    rfl

def firstChildGraphMotion :
    (ContinuousMap.id (FirstChildren T v)).Homotopy
      ((firstChildGraphInclusion T v).comp (firstChildGraphProjection T v)) where
  toFun p := ⟨p.2.1,childGraphMotion (FirstSign T v p.2.1) (p.1,p.2.2)⟩
  continuous_toFun := by
    let e : I × FirstChildren T v ≃ₜ
        Σ w : BranchVertex T v 1,FiniteKinkPlumbing.Space (FirstSign T v w) × I :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    change Continuous ((fun a : (Σ w : BranchVertex T v 1,FiniteKinkPlumbing.Space (FirstSign T v w) × I) =>
      (⟨a.1,childGraphMotion (FirstSign T v a.1) (a.2.2,a.2.1)⟩ : FirstChildren T v)) ∘ e)
    refine Continuous.comp ?_ e.continuous
    apply continuous_sigma
    intro w
    exact continuous_sigmaMk.comp ((childGraphMotion (FirstSign T v w)).continuous.comp continuous_swap)
  map_zero_left a := congrArg (Sigma.mk a.1) ((childGraphMotion (FirstSign T v a.1)).apply_zero a.2)
  map_one_left a := congrArg (Sigma.mk a.1) ((childGraphMotion (FirstSign T v a.1)).apply_one a.2)

theorem firstChildGraphMotion_center (u : I) (w : BranchVertex T v 1) :
    firstChildGraphMotion T v (u,firstChildCenters T v w) = firstChildCenters T v w := by
  rw [← firstChildGraphInclusion_center T v w]
  exact congrArg (Sigma.mk w) (childGraphMotion_fixed (FirstSign T v w) u _)

def firstFilledGraphMotion :
    (ContinuousMap.id (FirstFilledAdjunction T v)).Homotopy
      ((firstFilledGraphInclusion T v).comp (firstFilledGraphProjection T v)) where
  toFun := ParametricAdjunction.desc (firstChildCenters T v) (firstFilledParentCore T v)
    ((firstFilledAdjunctionChild T v).comp (firstChildGraphMotion T v).toContinuousMap)
    ((firstFilledAdjunctionCore T v).comp ContinuousMap.snd)
    (fun u w => (congrArg (firstFilledAdjunctionChild T v) (firstChildGraphMotion_center T v u w)).trans
      (adjunction_coherence (firstChildCenters T v) (firstFilledParentCore T v) w))
  continuous_toFun := (ParametricAdjunction.desc _ _ _ _ _).continuous
  map_zero_left x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with b | p
      · exact congrArg (firstFilledAdjunctionChild T v) ((firstChildGraphMotion T v).apply_zero b)
      · rfl
  map_one_left x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with b | p
      · exact congrArg (firstFilledAdjunctionChild T v) ((firstChildGraphMotion T v).apply_one b)
      · rfl

def firstFilledGraphEquiv : FirstFilledAdjunction T v ≃ₕ FirstFilledGraphAdjunction T v where
  toFun := firstFilledGraphProjection T v
  invFun := firstFilledGraphInclusion T v
  left_inv := ⟨(firstFilledGraphMotion T v).symm⟩
  right_inv := by
    have h : (firstFilledGraphProjection T v).comp (firstFilledGraphInclusion T v) =
        ContinuousMap.id (FirstFilledGraphAdjunction T v) := by
      ext x
      induction x using Quot.ind with
      | mk x =>
        rcases x with b | p
        · exact congrArg (adjCell (firstCenterGraphTip T v) (firstFilledParentCore T v))
            (firstChildGraphProjection_left T v b)
        · rfl
    rw [h]

def firstFilledGraphChild : C(FirstGraphFamily T v,FirstFilledGraphAdjunction T v) :=
  adjCell (firstCenterGraphTip T v) (firstFilledParentCore T v)

def firstFilledGraphCore : C(FirstFilledParent T v,FirstFilledGraphAdjunction T v) :=
  adjLower (firstCenterGraphTip T v) (firstFilledParentCore T v)

theorem firstFilledGraphProjection_child (z : FirstGraphFamily T v) :
    firstFilledGraphProjection T v (firstFilledAdjunctionChild T v (firstChildGraphInclusion T v z)) =
      firstFilledGraphChild T v z := by
  change firstFilledGraphChild T v (firstChildGraphProjection T v (firstChildGraphInclusion T v z)) = _
  rw [firstChildGraphProjection_left]

theorem firstFilledGraphProjection_core (z : FirstFilledParent T v) :
    firstFilledGraphProjection T v (firstFilledAdjunctionCore T v z) =
      firstFilledGraphCore T v z := rfl

abbrev FirstAxisWedge := AdjunctionSpace (innerGraphTip T v) (fun _ : BranchVertex T v 1 => ())
abbrev FirstCenterWedge := AdjunctionSpace (firstCenterGraphTip T v) (fun _ : BranchVertex T v 1 => ())

def firstAxisCoreCollapse : C(FirstGraphAdjunction T v,FirstAxisWedge T v) :=
  adjDesc (innerGraphTip T v) (firstConnectingTreeTip T v)
    (adjCell (innerGraphTip T v) (fun _ => ()))
    (ContinuousMap.const _ (adjunctionLower (i := innerGraphTip T v) (fun _ => ()) ()))
    (adjunction_coherence (innerGraphTip T v) (fun _ => ()))

def firstCenterCoreCollapse : C(FirstFilledGraphAdjunction T v,FirstCenterWedge T v) :=
  adjDesc (firstCenterGraphTip T v) (firstFilledParentCore T v)
    (adjCell (firstCenterGraphTip T v) (fun _ => ()))
    (ContinuousMap.const _ (adjunctionLower (i := firstCenterGraphTip T v) (fun _ => ()) ()))
    (adjunction_coherence (firstCenterGraphTip T v) (fun _ => ()))

end Poincare4D.ActualMitosis
