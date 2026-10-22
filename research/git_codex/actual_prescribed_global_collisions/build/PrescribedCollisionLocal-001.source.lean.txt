import PrescribedCollisionNative

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedGlobalCollisions
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

open ActualPrescribedGlobalCollisionNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

variable {P : IsolatedDoublePointPacket d S} {δ ρ : ℝ}
variable (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)

/-- The literal nonlinear step itself implies equality of the SAME original H. -/
theorem prescribed_step_equal {p q : Ambient}
    (hstep : prescribedPlumbingStep Tn P J p q) : Tn.H p=Tn.H q := by
  obtain ⟨i,hp,hq,hm,he⟩ := hstep
  have hh := ((J i).actual_collision _ hp _ hq).mpr ⟨hm,he⟩
  have hlc : i.val.val.1+(p.1-i.val.val.1)=p.1 := by abel
  have hrc : i.val.val.2+(q.1-i.val.val.2)=q.1 := by abel
  simpa only [centeredH,hlc,hrc,Prod.mk.eta] using hh

def left_collision_room (i : P.representatives) : Set Ambient :=
  {p | (p.1-i.val.val.1,p.2)∈(J i).left.target}
def right_collision_room (i : P.representatives) : Set Ambient :=
  {p | (p.1-i.val.val.2,p.2)∈(J i).right.target}

theorem left_collision_room_open (i : P.representatives) :
    IsOpen (left_collision_room Tn J i) := (J i).left.open_target.preimage (by fun_prop)

theorem right_collision_room_open (i : P.representatives) :
    IsOpen (right_collision_room Tn J i) := (J i).right.open_target.preimage (by fun_prop)

theorem left_collision_room_center (hδ : 0<δ) (hρ : 0<ρ) (i : P.representatives) :
    (i.val.val.1,0)∈left_collision_room Tn J i := by
  have hs : ((0:ℂ),(0:ℂ))∈(J i).left.source :=
    (J i).left_domain ⟨mem_ball_self hδ,mem_ball_self hρ⟩
  have he := (J i).left_axis 0 (mem_ball_self hδ)
  have ht := (J i).left.toPartialEquiv.map_source hs
  change (J i).left (0,0)∈(J i).left.target at ht
  rw [he] at ht
  simpa only [left_collision_room,mem_setOf_eq,sub_self] using ht

theorem right_collision_room_center (hδ : 0<δ) (hρ : 0<ρ) (i : P.representatives) :
    (i.val.val.2,0)∈right_collision_room Tn J i := by
  have hs : ((0:ℂ),(0:ℂ))∈(J i).right.source :=
    (J i).right_domain ⟨mem_ball_self hδ,mem_ball_self hρ⟩
  have he := (J i).right_axis 0 (mem_ball_self hδ)
  have ht := (J i).right.toPartialEquiv.map_source hs
  change (J i).right (0,0)∈(J i).right.target at ht
  rw [he] at ht
  simpa only [right_collision_room,mem_setOf_eq,sub_self] using ht

/-- Both genuine partial target memberships and the intermediate source test
remain in the nonlinear step. No linear-jet substitution is made. -/
theorem local_collision_iff (i : P.representatives) {p q : Ambient}
    (hp : p∈left_collision_room Tn J i) (hq : q∈right_collision_room Tn J i) :
    Tn.H p=Tn.H q ↔ prescribedPlumbingStep Tn P J p q := by
  refine ⟨?_,prescribed_step_equal Tn J⟩
  intro he
  have hlc : i.val.val.1+(p.1-i.val.val.1)=p.1 := by abel
  have hrc : i.val.val.2+(q.1-i.val.val.2)=q.1 := by abel
  have hlocal : centeredH Tn.H i.val.val.1 (p.1-i.val.val.1,p.2)=
      centeredH Tn.H i.val.val.2 (q.1-i.val.val.2,q.2) := by
    simpa only [centeredH,hlc,hrc,Prod.mk.eta] using he
  exact ⟨i,hp,hq,((J i).actual_collision _ hp _ hq).mp hlocal⟩

end Poincare4D.ActualPrescribedGlobalCollisions
