import B7OuterTiles

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace Poincare4D.B7OuterCollar

open FiniteBranchingPlumbingTower (LevelTree childCount rootVertex)
open B7Thinning B7Theorem42Actual B7RetainedScale
open B7Parent (NormalDisk)
open SmoothStageLead.SeamCompression
open DifferentialGeometry.Topology

/- Use the finite fold and its support lemmas from the accepted root motion. -/
open Lean in
local macro "rootFold" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList"))

open Lean in
local macro "rootFoldOn" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList_on"))

open Lean in
local macro "rootFoldOff" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList_off"))

open B7AngularRepair (Rooms port_delta_pos linearTime)

variable {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I)

private def assembledMove : (unitInterval × RootPositive Q) ≃ₜ (unitInterval × RootPositive Q) := by
  classical
  exact rootFold (tile W) (Finset.univ.toList : List (RootPort Q))

private theorem assembledMove_tile {p : unitInterval × RootPositive Q} {k : RootPort Q}
    (hp : p.2 ∈ carrier (rootRooms Q) k) : assembledMove W p = tile W k p := by
  classical
  let K (k : RootPort Q) := Prod.snd (α := unitInterval) ⁻¹' carrier (rootRooms Q) k
  have hd : Pairwise (fun i j => Disjoint (K i) (K j)) := fun _ _ hij =>
    (disjoint_carrier (rootRooms Q) hij).preimage Prod.snd
  exact rootFoldOn (tile W) K (fun k _ hp => tile_off W k hp) hd _
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ k)) hp

private theorem assembledMove_off {p : unitInterval × RootPositive Q}
    (hp : ∀ k, p.2 ∉ carrier (rootRooms Q) k) : assembledMove W p = p := by
  classical
  let K (k : RootPort Q) := Prod.snd (α := unitInterval) ⁻¹' carrier (rootRooms Q) k
  exact rootFoldOff (tile W) K (fun k _ hp => tile_off W k hp) _ p (fun k _ => hp k)

private theorem assembledMove_point (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    assembledMove W (u,point (rootRooms Q) k q) =
      (u,point (rootRooms Q) k (q.1,newDisk W k u q.2)) := by
  rw [assembledMove_tile W (p := (u,point (rootRooms Q) k q)) (k := k) (point_mem (rootRooms Q) k q)]
  exact tile_point W k u q

private theorem assembledMove_time (p : unitInterval × RootPositive Q) : (assembledMove W p).1 = p.1 := by
  by_cases h : ∃ k, p.2 ∈ carrier (rootRooms Q) k
  · obtain ⟨k,hk⟩ := h
    rw [assembledMove_tile W hk]
    rfl
  · rw [assembledMove_off W (fun k hk => h ⟨k,hk⟩)]

theorem disk_agrees (k : RootPort Q) (u : unitInterval)
    (z : NormalDisk ((rootRooms Q).radius k)) (hz : ‖z.val‖ ≤ (rootRooms Q).radius k - (W k).value) :
    newDisk W k u z = B7AngularRepair.newDisk I k u z :=
  Subtype.ext (normal_agrees (W k).pos hz)

private theorem assembledMove_agrees (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : ‖q.2.val‖ ≤ (rootRooms Q).radius k - (W k).value) :
    assembledMove W (u,point (rootRooms Q) k q) =
      (B7AngularRepair.repairedMotion I).move (u,point (rootRooms Q) k q) := by
  rw [assembledMove_point W k u q, B7AngularRepair.move_point I k u q,disk_agrees W k u q.2 hq]

private theorem assembledMove_attach (u : unitInterval) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    assembledMove W (u,rootAttach Q k p) =
      (B7AngularRepair.repairedMotion I).move (u,rootAttach Q k p) := by
  obtain ⟨τ,z,hz,_,_,hp⟩ := B7AngularRepair.rootAttach_coordinates k p
  rw [hp]
  exact assembledMove_agrees W k u _ (hz.trans (by linarith [(W k).separate,(I k).pos]))

def motion : RootMotion Q (half Q) (half_pos Q) (half_lt_one Q) := by
  refine ⟨assembledMove W,assembledMove_time W,?_,?_,?_,?_⟩
  · intro p
    by_cases h : ∃ k, p ∈ carrier (rootRooms Q) k
    · obtain ⟨k,hk⟩ := h
      let a := coords (rootRooms Q) k ⟨p,hk⟩
      have hread : point (rootRooms Q) k a = p := point_coords (rootRooms Q) k ⟨p,hk⟩
      rw [← hread,assembledMove_point W k 0 a]
      exact congrArg (fun z => (0,point (rootRooms Q) k (a.1,z)))
        (Subtype.ext (normal_zero_time _ _ _ _ _ _))
    · exact assembledMove_off W (fun k hk => h ⟨k,hk⟩)
  · intro u a ha
    exact assembledMove_off W (fun k hk => avoids_negative (rootRooms Q) k hk ha)
  · intro k p
    exact (assembledMove_attach W 1 k p).trans ((B7AngularRepair.repairedMotion I).mark k p)
  · intro u k p hz
    exact (assembledMove_attach W u k p).trans ((B7AngularRepair.repairedMotion I).normal_zero u k p hz)

theorem move_point (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    (motion W).move (u,point (rootRooms Q) k q) =
      (u,point (rootRooms Q) k (q.1,newDisk W k u q.2)) :=
  assembledMove_point W k u q

theorem move_identity (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : (rootRooms Q).radius k - (W k).value/2 ≤ ‖q.2.val‖) :
    (motion W).move (u,point (rootRooms Q) k q) = (u,point (rootRooms Q) k q) := by
  rw [move_point]
  rcases q with ⟨τ,z⟩
  change (u,point (rootRooms Q) k (τ,newDisk W k u z)) = _
  rw [show newDisk W k u z = z from disk_identity (port_delta_pos Q k) ((rootRooms Q).lower k)
    (I k) (W k) (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)).le u z hq]

theorem move_off (u : unitInterval) (p : RootPositive Q)
    (hp : ∀ k, p ∉ carrier (rootRooms Q) k) :
    (motion W).move (u,p) = (u,p) :=
  assembledMove_off W hp

theorem move_agrees_on_mark (u : unitInterval) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    (motion W).move (u,rootAttach Q k p) =
      (B7AngularRepair.repairedMotion I).move (u,rootAttach Q k p) :=
  assembledMove_attach W u k p

theorem move_agrees_below (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : ‖q.2.val‖ ≤ (rootRooms Q).radius k - (W k).value) :
    (motion W).move (u,point (rootRooms Q) k q) =
      (B7AngularRepair.repairedMotion I).move (u,point (rootRooms Q) k q) :=
  assembledMove_agrees W k u q hq

theorem move_agrees_boundary (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) (hq : ‖q.2.val‖ = (rootRooms Q).radius k) :
    (motion W).move (u,point (rootRooms Q) k q) =
      (B7AngularRepair.repairedMotion I).move (u,point (rootRooms Q) k q) :=
  (move_identity W k u q (by rw [hq]; linarith [(W k).pos])).trans
    (B7AngularRepair.move_at_outer I k u q hq).symm

theorem retained_preimage (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    ((motion W).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q ↔
      ‖q.2.val‖ ≤ seamRadius Q k / linearTime (half Q (rootPort Q k)) u.val := by
  let D := rootRooms Q
  let L := linearTime (half Q (rootPort Q k)) u.val
  let cut := seamRadius Q k / L
  have hc : cut ≤ delta Q k := (B7AngularRepair.retained_preimage I k u q).1
  have hb : cut ≤ D.radius k - (W k).value := by linarith [(W k).separate,(I k).pos]
  have hL : 0 < L :=
    (B7AngularRepair.time_bounds (half_pos Q _) (half_lt_one Q _).le u.property).1
  have hr : radius (delta Q k) (D.radius k) (I k).value (W k).value
      (half Q (rootPort Q k)) (u.val,cut) = seamRadius Q k := by
    rw [radius_agrees (W k).pos hb,B7AngularRepair.radius_left (I k).pos hc]
    change L * (seamRadius Q k / L) = seamRadius Q k
    field_simp
  rw [move_point,point_retained_iff]
  change ‖normal (delta Q k) (D.radius k) (I k).value (W k).value
    (half Q (rootPort Q k)) (u.val,q.2.val)‖ ≤ seamRadius Q k ↔ ‖q.2.val‖ ≤ cut
  rw [norm_normal (port_delta_pos Q k) (D.lower k) (I k).pos (W k).pos (W k).separate
    (half_pos Q _) (half_lt_one Q _).le u.property (mem_closedBall_zero_iff.mp q.2.property),← hr]
  exact (radius_strictMono (port_delta_pos Q k) (D.lower k) (I k).pos (W k).pos (W k).separate
    (half_pos Q _) (half_lt_one Q _).le u.property).le_iff_le

end Poincare4D.B7OuterCollar
