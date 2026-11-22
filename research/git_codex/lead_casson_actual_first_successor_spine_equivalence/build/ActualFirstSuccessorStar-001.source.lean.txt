import ActualFirstSuccessorPointHEP

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv

section
variable {W G : Type} [TopologicalSpace W] [TopologicalSpace G]
  (i : C(W,G))

abbrev GraphStar := Span i (ContinuousMap.const W ())
abbrev BasedGraphWedge := AdjunctionSpace i (fun _ : W => ())

def starGraph (i : C(W,G)) : C(G,GraphStar i) :=
  HomotopicParentAttachment.child i (ContinuousMap.const W ())

def starPoint (i : C(W,G)) : GraphStar i :=
  lower i (ContinuousMap.const W ()) ()

def wedgeGraph (i : C(W,G)) : C(G,BasedGraphWedge i) :=
  ⟨adjunctionCell i (fun _ => ()),continuous_adjunctionCell i (fun _ => ())⟩

def wedgePoint (i : C(W,G)) : BasedGraphWedge i :=
  adjunctionLower (i := i) (fun _ => ()) ()

def starWedgeCollapse : C(GraphStar i,BasedGraphWedge i) := by
  let F := mappingCylinderDesc i (ContinuousMap.const (W × I) (wedgePoint i)) (wedgeGraph i)
    (fun w => (adjunction_coherence i (fun _ => ()) w).symm)
  exact ⟨Quot.lift (Sum.elim F (ContinuousMap.const Unit (wedgePoint i))) (by
    rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> rfl),
    continuous_adjunction_lift _ _ _ (F.continuous.sumElim continuous_const)⟩

theorem starWedgeCollapse_child (x : G) :
    starWedgeCollapse i (starGraph i x) = wedgeGraph i x := rfl

private def starTrack (i : C(W,G)) : C(I × W,GraphStar i) :=
  (HomotopicParentAttachment.cylinder i (ContinuousMap.const W ())).toContinuousMap

private theorem starTrack_zero (w : W) : starTrack i (0,w) = starGraph i (i w) :=
  (HomotopicParentAttachment.cylinder i (ContinuousMap.const W ())).apply_zero w

private theorem starTrack_one (w : W) : starTrack i (1,w) = starPoint i :=
  (HomotopicParentAttachment.cylinder i (ContinuousMap.const W ())).apply_one w

theorem starWedgeCollapse_equiv (hep : GraphTipHEP i) :
    ∃ e : GraphStar i ≃ₕ BasedGraphWedge i, e.toFun = starWedgeCollapse i := by
  let f := ContinuousMap.const W ()
  obtain ⟨E,hE₀,hE⟩ := hep (starGraph i) (starTrack i) (starTrack_zero i)
  let E₁ : C(G,GraphStar i) := E.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hE₁ (w) : E₁ (i w) = starPoint i := (hE 1 w).trans (starTrack_one i w)
  let R : C(BasedGraphWedge i,GraphStar i) :=
    ⟨Quot.lift (Sum.elim E₁ (ContinuousMap.const Unit (starPoint i))) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact hE₁ a
      · exact (hE₁ a).symm),
      continuous_adjunction_lift _ _ _ (E₁.continuous.sumElim continuous_const)⟩
  let Eprod : C(I × (W × I),GraphStar i) :=
    (starTrack i).comp ⟨fun p => (attachedIntervalTime p.1 p.2.2,p.2.1),
      (continuous_attachedIntervalTime.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd)⟩
  let Ecyl := ParametricAdjunction.desc (fun w : W => (w,(0:I))) i Eprod E
    (fun u w => by
      change starTrack i (attachedIntervalTime u 0,w) = E (u,i w)
      have ht : attachedIntervalTime u 0 = u := Subtype.ext (by
        change (1-(u:ℝ)) * 0 + u = (u:ℝ)
        ring)
      rw [ht,hE])
  let Ec := ParametricAdjunction.desc (freeEnd i) f Ecyl
    (ContinuousMap.const _ (starPoint i)) (fun u w => by
      change starTrack i (attachedIntervalTime u 1,w) = starPoint i
      rw [attachedIntervalTime_tip,starTrack_one])
  let Ew := ParametricAdjunction.desc i (fun _ : W => ())
    ((starWedgeCollapse i).comp E) (ContinuousMap.const _ (wedgePoint i)) (fun u w => by
      change starWedgeCollapse i (E (u,i w)) = _
      rw [hE]
      rfl)
  let HA : (ContinuousMap.id (GraphStar i)).Homotopy (R.comp (starWedgeCollapse i)) :=
    ⟨Ec,(by
      intro x
      induction x using Quot.ind with
      | mk x =>
        rcases x with x | x
        · induction x using Quot.ind with
          | mk x =>
            rcases x with ⟨w,t⟩ | x
            · change starTrack i (attachedIntervalTime 0 t,w) =
                cell i f (mappingCylinderProduct i (w,t))
              rw [attachedIntervalTime_zero]
              rfl
            · exact hE₀ x
        · cases x
          rfl),
      (by
        intro x
        induction x using Quot.ind with
        | mk x =>
          rcases x with x | x
          · induction x using Quot.ind with
            | mk x =>
              rcases x with ⟨w,t⟩ | x
              · change starTrack i (attachedIntervalTime 1 t,w) = starPoint i
                rw [attachedIntervalTime_one,starTrack_one]
              · rfl
          · cases x
            rfl)⟩
  let HB : (ContinuousMap.id (BasedGraphWedge i)).Homotopy ((starWedgeCollapse i).comp R) :=
    ⟨Ew,(by
      intro x
      induction x using Quot.ind with
      | mk x =>
        rcases x with x | x
        · exact congrArg (starWedgeCollapse i) (hE₀ x)
        · cases x
          rfl),
      (by
        intro x
        induction x using Quot.ind with
        | mk x => rcases x with x | ⟨⟩ <;> rfl)⟩
  exact ⟨⟨starWedgeCollapse i,R,⟨HA.symm⟩,⟨HB.symm⟩⟩,rfl⟩

end
end Poincare4D.ActualMitosis
