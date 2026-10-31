import SameGGlobalPushOffTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGGlobalPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualSameGPushOffCells ActualPlumbingCollisionClassification

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  (G : CompatiblePlumbingData cap S P)

/-- Solve the literal old plumbing step against normal zero. No successful
physical collision or model source-point formula is assumed. -/
theorem step_push_to_zero (u z delta : ℂ)
    (h : originalPlumbingStep G (u,delta) (z,0)) :
    ∃ i : P.representatives,u=i.val.val.1+leftOffset G i delta ∧ z=leftSource G i delta := by
  obtain ⟨i,_hu,_hz,he⟩ := h
  let L := (G.jets.left i).change
  let R := (G.jets.right i).change
  have hv : R.Lambda (z-i.val.val.2,0)=(L.Lambda (u-i.val.val.1,delta)).swap := by
    calc
      R.Lambda (z-i.val.val.2,0)=R.Lambda (plumbingTransition L R (u-i.val.val.1,delta)) :=
        congrArg R.Lambda he
      _=(L.Lambda (u-i.val.val.1,delta)).swap := by
        change R.Lambda (R.Lambda.symm ((L.Lambda (u-i.val.val.1,delta)).swap))=_
        exact R.Lambda.apply_symm_apply _
  rw [R.formula,L.formula] at hv
  simp only [map_zero,add_zero,Prod.swap_prod_mk] at hv
  have hu : u-i.val.val.1+L.A delta=0 := (congrArg Prod.snd hv).symm
  have huz : u-i.val.val.1= -(L.A delta) :=
    add_right_cancel (hu.trans (neg_add_cancel _).symm)
  have hz : z-i.val.val.2=L.B delta := congrArg Prod.fst hv
  refine ⟨i,?_,?_⟩
  · change u=i.val.val.1+ -(L.A delta)
    rw [←huz]
    abel
  · change z=i.val.val.2+L.B delta
    rw [←hz]
    abel

theorem step_zero_to_push (u z delta : ℂ)
    (h : originalPlumbingStep G (z,0) (u,delta)) :
    ∃ i : P.representatives,u=i.val.val.2+rightOffset G i delta ∧ z=rightSource G i delta := by
  obtain ⟨i,_hz,_hu,he⟩ := h
  let L := (G.jets.left i).change
  let R := (G.jets.right i).change
  have hv : R.Lambda (u-i.val.val.2,delta)=(L.Lambda (z-i.val.val.1,0)).swap := by
    calc
      R.Lambda (u-i.val.val.2,delta)=R.Lambda (plumbingTransition L R (z-i.val.val.1,0)) :=
        congrArg R.Lambda he
      _=(L.Lambda (z-i.val.val.1,0)).swap := by
        change R.Lambda (R.Lambda.symm ((L.Lambda (z-i.val.val.1,0)).swap))=_
        exact R.Lambda.apply_symm_apply _
  rw [R.formula,L.formula] at hv
  simp only [map_zero,add_zero,Prod.swap_prod_mk] at hv
  have hu : u-i.val.val.2+R.A delta=0 := congrArg Prod.fst hv
  have huz : u-i.val.val.2= -(R.A delta) :=
    add_right_cancel (hu.trans (neg_add_cancel _).symm)
  have hz : z-i.val.val.1=R.B delta := (congrArg Prod.snd hv).symm
  refine ⟨i,?_,?_⟩
  · change u=i.val.val.2+ -(R.A delta)
    rw [←huz]
    abel
  · change z=i.val.val.1+R.B delta
    rw [←hz]
    abel

end Poincare4D.ActualSameGGlobalPushOff
#print axioms Poincare4D.ActualSameGGlobalPushOff.step_push_to_zero
#print axioms Poincare4D.ActualSameGGlobalPushOff.step_zero_to_push
