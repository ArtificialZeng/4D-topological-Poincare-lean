import B7BendTiles

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace Poincare4D.B7AngularRepair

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

variable {Q : LevelTree} (W : Rooms Q)

private def repairedMove : (unitInterval × RootPositive Q) ≃ₜ (unitInterval × RootPositive Q) := by
  classical
  exact rootFold (tile W) (Finset.univ.toList : List (RootPort Q))

private theorem repairedMove_tile {p : unitInterval × RootPositive Q} {k : RootPort Q}
    (hp : p.2 ∈ carrier (rootRooms Q) k) : repairedMove W p = tile W k p := by
  classical
  let K (k : RootPort Q) := Prod.snd (α := unitInterval) ⁻¹' carrier (rootRooms Q) k
  have hd : Pairwise (fun i j => Disjoint (K i) (K j)) := fun _ _ hij =>
    (disjoint_carrier (rootRooms Q) hij).preimage Prod.snd
  exact rootFoldOn (tile W) K (fun k _ hp => tile_off W k hp) hd _
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ k)) hp

private theorem repairedMove_off {p : unitInterval × RootPositive Q}
    (hp : ∀ k, p.2 ∉ carrier (rootRooms Q) k) : repairedMove W p = p := by
  classical
  let K (k : RootPort Q) := Prod.snd (α := unitInterval) ⁻¹' carrier (rootRooms Q) k
  exact rootFoldOff (tile W) K (fun k _ hp => tile_off W k hp) _ p (fun k _ => hp k)

private theorem repairedMove_point (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    repairedMove W (u,point (rootRooms Q) k q) =
      (u,point (rootRooms Q) k (q.1,newDisk W k u q.2)) := by
  rw [repairedMove_tile W (p := (u,point (rootRooms Q) k q)) (k := k) (point_mem (rootRooms Q) k q)]
  exact tile_point W k u q

private theorem repairedMove_time (p : unitInterval × RootPositive Q) : (repairedMove W p).1 = p.1 := by
  by_cases h : ∃ k, p.2 ∈ carrier (rootRooms Q) k
  · obtain ⟨k,hk⟩ := h
    rw [repairedMove_tile W hk]
    rfl
  · rw [repairedMove_off W (fun k hk => h ⟨k,hk⟩)]

theorem rootAttach_coordinates (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    ∃ (τ : ℝ) (z : NormalDisk ((rootRooms Q).radius k)), ‖z.val‖ ≤ delta Q k ∧
      (τ : loopCircle) = FiniteOuterCoordinates.circleCoordinate (childCount Q 0 (rootPort Q k)) p.1 ∧
      z.val = (delta Q k / GlobalSelfPlumbing.normalRadius) • (p.2 : ℂ) ∧
      rootAttach Q k p = point (rootRooms Q) k ((τ : loopCircle),z) := by
  obtain ⟨τ,hphase,hz,he⟩ := B7Parent.exists_zeroRead_mark (collar Q k) p
  let z : NormalDisk ((rootRooms Q).radius k) := ⟨_,mem_closedBall_zero_iff.mpr
    (hz.trans ((rootRooms Q).lower k).le)⟩
  refine ⟨τ,z,hz,hphase,rfl,Subtype.ext ((Thm51Rows34.blockIn_injective Q 3 0 (Nat.zero_le 3) (rootVertex Q)) ?_)⟩
  change rootIn Q (rootAttach Q k p).val = rootIn Q (point (rootRooms Q) k ((τ : loopCircle),z)).val
  rw [point_stage,rootAttach_stage]
  exact he.symm

theorem rootAttach_reaches_bend (k : RootPort Q) :
    ∃ p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k)),
      ∃ (τ : ℝ) (z : NormalDisk ((rootRooms Q).radius k)),
        ‖z.val‖ = delta Q k ∧ rootAttach Q k p = point (rootRooms Q) k ((τ : loopCircle),z) := by
  let n := childCount Q 0 (rootPort Q k)
  let m := GlobalSelfPlumbing.normalRadius
  have hm : 0 < m := by norm_num [m,GlobalSelfPlumbing.normalRadius]
  have hnorm : ‖(m : ℂ)‖ = m := by rw [Complex.norm_real,Real.norm_eq_abs, abs_of_pos hm]
  let p : FiniteKinkPorts.OuterTorus n :=
    ((FiniteOuterCoordinates.circleCoordinate n).symm 0,⟨(m : ℂ),
      mem_closedBall_zero_iff.mpr hnorm.le⟩)
  obtain ⟨τ,z,_,_,he,hr⟩ := rootAttach_coordinates k p
  refine ⟨p,τ,z,?_,hr⟩
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (port_delta_pos Q k) hm)]
  change delta Q k / m * ‖(m : ℂ)‖ = _
  rw [hnorm,div_mul_cancel₀ _ hm.ne']

private theorem disk_eq_old (k : RootPort Q) (u : unitInterval)
    (z : NormalDisk ((rootRooms Q).radius k))
    (hz : ‖z.val‖ ≤ delta Q k ∨ delta Q k + (W k).value ≤ ‖z.val‖) :
    newDisk W k u z = movedNormal k u z := by
  apply Subtype.ext
  change normal (delta Q k) ((rootRooms Q).radius k) (W k).value
    (half Q (rootPort Q k)) (u.val,z.val) = _
  rcases hz with hz | hz
  · exact (normal_left (W k).pos hz).trans (movedNormal_inner k u z hz).symm
  · exact normal_right (W k).pos hz

private theorem repairedMove_agrees (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hz : ‖q.2.val‖ ≤ delta Q k ∨ delta Q k + (W k).value ≤ ‖q.2.val‖) :
    repairedMove W (u,point (rootRooms Q) k q) =
      (B7OffSeam.cylinderMotion (Q := Q)).move (u,point (rootRooms Q) k q) := by
  rw [repairedMove_point W k u q, disk_eq_old W k u q.2 hz]
  exact Prod.ext ((B7OffSeam.cylinderMotion (Q := Q)).time (u,point (rootRooms Q) k q)).symm
    (motion_point k u q).symm

private theorem repairedMove_attach (u : unitInterval) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    repairedMove W (u,rootAttach Q k p) = (B7OffSeam.cylinderMotion (Q := Q)).move
      (u,rootAttach Q k p) := by
  obtain ⟨τ,z,hz,_,_,he⟩ := rootAttach_coordinates k p
  rw [he]
  exact repairedMove_agrees W k u _ (Or.inl hz)

/-- The original root motion contract on the same positive face and marks. -/
def repairedMotion : RootMotion Q (half Q) (half_pos Q) (half_lt_one Q) := by
  refine ⟨repairedMove W,repairedMove_time W,?_,?_,?_,?_⟩
  · intro p
    by_cases h : ∃ k, p ∈ carrier (rootRooms Q) k
    · obtain ⟨k,hk⟩ := h
      let a := coords (rootRooms Q) k ⟨p,hk⟩
      have he : point (rootRooms Q) k a = p := point_coords (rootRooms Q) k ⟨p,hk⟩
      rw [← he,repairedMove_point W k 0 a]
      exact congrArg (fun z => (0,point (rootRooms Q) k (a.1,z)))
        (Subtype.ext (normal_zero_time _ _ _ _ _))
    · exact repairedMove_off W (fun k hk => h ⟨k,hk⟩)
  · intro u a ha
    exact repairedMove_off W (fun k hk => avoids_negative (rootRooms Q) k hk ha)
  · intro k p
    exact (repairedMove_attach W 1 k p).trans ((B7OffSeam.cylinderMotion (Q := Q)).mark k p)
  · intro u k p hz
    exact (repairedMove_attach W u k p).trans ((B7OffSeam.cylinderMotion (Q := Q)).normal_zero u k p hz)

theorem move_point (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    (repairedMotion W).move (u,point (rootRooms Q) k q) =
      (u,point (rootRooms Q) k (q.1,newDisk W k u q.2)) :=
  repairedMove_point W k u q

theorem move_agrees (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hz : ‖q.2.val‖ ≤ delta Q k ∨ delta Q k + (W k).value ≤ ‖q.2.val‖) :
    (repairedMotion W).move (u,point (rootRooms Q) k q) =
      (B7OffSeam.cylinderMotion (Q := Q)).move (u,point (rootRooms Q) k q) :=
  repairedMove_agrees W k u q hz

theorem move_agrees_on_mark (u : unitInterval) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    (repairedMotion W).move (u,rootAttach Q k p) = (B7OffSeam.cylinderMotion (Q := Q)).move
      (u,rootAttach Q k p) := repairedMove_attach W u k p

theorem move_agrees_off_ports (p : unitInterval × RootPositive Q)
    (hp : ∀ k, p.2 ∉ carrier (rootRooms Q) k) :
    (repairedMotion W).move p = (B7OffSeam.cylinderMotion (Q := Q)).move p := by
  classical
  change repairedMove W p = _
  rw [repairedMove_off W hp]
  let D := acceptedTiles Q
  have hOff : rootFold D.move (Finset.univ.toList : List (RootPort Q)) (p.1,positiveIn Q p.2) =
      (p.1,positiveIn Q p.2) :=
    rootFoldOff D.move D.support D.outside _ _ (fun k _ h => hp k (by
      rwa [acceptedTiles_support] at h))
  have hRead :
      positiveIn Q ((B7OffSeam.cylinderMotion (Q := Q)).move p).2 =
        (rootFold D.move (Finset.univ.toList : List (RootPort Q)) (p.1,positiveIn Q p.2)).2 := rfl
  refine Prod.ext ((B7OffSeam.cylinderMotion (Q := Q)).time p).symm ?_
  apply Subtype.ext
  exact congrArg (fun b : RootBoundary Q => b.val) (hRead.trans (congrArg Prod.snd hOff)).symm

/-- The complete preimage of the retained disk stays in the preserved
linear part, with the terminal preimage reaching the old bend. -/
theorem retained_preimage (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    let L := linearTime (half Q (rootPort Q k)) u.val
    let cut := seamRadius Q k / L
    cut ≤ delta Q k ∧
      (((repairedMotion W).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q ↔ ‖q.2.val‖ ≤ cut) ∧
      (u = 1 → cut = delta Q k) := by
  dsimp only
  let L := linearTime (half Q (rootPort Q k)) u.val
  let cut := seamRadius Q k / L
  have hδ := port_delta_pos Q k
  have hhalf : (1 : ℝ)/2 ≤ L := by
    unfold L linearTime half
    linarith [u.property.2]
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hhalf
  have hc : cut ≤ delta Q k := by
    apply (div_le_iff₀ hL).2
    change delta Q k / 2 ≤ delta Q k * L
    nlinarith [mul_le_mul_of_nonneg_left hhalf hδ.le]
  have he : radius (delta Q k) ((rootRooms Q).radius k) (W k).value
      (half Q (rootPort Q k)) (u.val,cut) = seamRadius Q k := by
    rw [radius_left (W k).pos hc]
    change L * (seamRadius Q k / L) = seamRadius Q k
    field_simp
  refine ⟨hc,?_,?_⟩
  · rw [move_point W k u q,point_retained_iff]
    change ‖normal (delta Q k) ((rootRooms Q).radius k) (W k).value
      (half Q (rootPort Q k)) (u.val,q.2.val)‖ ≤ seamRadius Q k ↔ ‖q.2.val‖ ≤ cut
    rw [norm_normal hδ ((rootRooms Q).lower k) (W k).pos
      (half_pos Q _) (half_lt_one Q _).le u.property, ← he]
    exact (radius_strictMono hδ ((rootRooms Q).lower k) (W k).pos
      (half_pos Q _) (half_lt_one Q _).le u.property).le_iff_le
  · intro h
    subst u
    change delta Q k / 2 / (linearTime (half Q (rootPort Q k)) 1) = delta Q k
    norm_num [linearTime,half]
    ring

end Poincare4D.B7AngularRepair
