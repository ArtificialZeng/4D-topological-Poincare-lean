import B7ScaleActual

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree childCount)
open PlacementContract (negativeFace)
open PlacementContractR3 (GeometricTower)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms)
open B7Parent (NormalDisk)
open DifferentialGeometry.Topology

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E)

theorem scale_fixed_on_mark (c : ℝ) (j : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q j))) :
    scaleFun A c (rootAttach Q j p) = (replacement (rootRooms Q)).scale (rootAttach Q j p) := by
  by_cases h : j = k
  · subst j
    obtain ⟨τ,z,hz,_,_,he⟩ := B7AngularRepair.rootAttach_coordinates k p
    let y : NormalDisk (E.rooms.radius k) :=
      ⟨z.val,mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.property).trans E.larger.le)⟩
    have hy : ‖y.val‖ ≤ R k := mem_closedBall_zero_iff.mp z.property
    have hpoint : point E.rooms k ((τ : loopCircle),y) = rootAttach Q k p :=
      (extended_agrees k E τ y hy).trans he.symm
    rw [← hpoint]
    exact scale_off_band A c _ (Or.inl (hz.trans (support_above_mark A).le))
  · apply scale_off A c
    intro hk
    exact disjoint_left.mp (disjoint_carrier E.rooms h) (attaching_mem_carrier E.rooms j p) hk

theorem scale_fixed_on_negative (c : ℝ) (p : RootPositive Q) (hp : p.val ∈ negativeFace (RootSign Q)) :
    scaleFun A c p = (replacement (rootRooms Q)).scale p :=
  scale_off A c (fun hm => avoids_negative E.rooms k hm hp)

theorem scale_fixed_off_identityRoom (c : ℝ) (p : RootPositive Q) (hp : p ∉ identityRoom W k) :
    scaleFun A c p = (replacement (rootRooms Q)).scale p := by
  by_cases h : p ∈ carrier E.rooms k
  · let q := coords E.rooms k ⟨p,h⟩
    have he : point E.rooms k q = p := point_coords E.rooms k ⟨p,h⟩
    have hh : ‖q.2.val‖ ≤ R k-2*A.width := by
      by_contra! hn
      apply hp
      rw [← he]
      exact extended_identity k E W q (A.lower.trans hn)
    rw [← he]
    exact scale_off_band A c q (Or.inl hh)
  · exact scale_off A c h

theorem root_fixed_off_identityRoom {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval)
    (hp : p ∉ identityRoom W k) :
    rootMap A hc hc' G (cylinderPoint G p t) = B7OuterCollar.rootMap W G (cylinderPoint G p t) := by
  let b := ((motion W).move (t,p)).2
  have hb : b ∉ identityRoom W k := by
    intro h
    have htime : ((motion W).move (t,p)).1 = t := (motion W).time _
    have he : (motion W).move (t,p) = (t,b) := Prod.ext htime rfl
    have hh := move_eq_id_on_room W k t h
    have hEq : (t,p) = (t,b) := (motion W).move.injective (he.trans hh.symm)
    have heq : p = b := congrArg Prod.snd hEq
    exact hp (by rw [heq]; exact h)
  exact root_agrees_where_scale A hc hc' G p t (scale_fixed_off_identityRoom A c b hb)

end Poincare4D.B7IdentityScale
