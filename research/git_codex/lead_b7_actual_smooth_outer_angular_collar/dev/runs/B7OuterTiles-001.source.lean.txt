import B7OuterDisk
import Lean

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContinuousMap
namespace Poincare4D.B7OuterCollar

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContract (negativeFace positiveFace)
open B7Thinning B7Theorem42Actual B7RetainedScale
open B7Parent (NormalDisk patchCoordinates)
open DifferentialGeometry.Topology
open SmoothStageLead.SeamCompression

variable {Q : LevelTree}

open B7AngularRepair (Rooms port_delta_pos)

abbrev OuterRooms {Q : LevelTree} (I : Rooms Q) := (k : RootPort Q) → Width (I k)

def chooseOuter {I : Rooms Q} {η : ℝ} (hη : 0 < η) : OuterRooms I := fun k =>
  let D := rootRooms Q
  let gap := D.radius k - (delta Q k + (I k).value)
  ⟨min (η/2) (min (gap/2) ((D.radius k - delta Q k)/6)),
    lt_min (by positivity) (lt_min (by dsimp [gap]; linarith [(I k).fits])
      (by dsimp [D]; linarith [(rootRooms Q).lower k])),
    by
      have hc := (min_le_right (η/2) (min (gap/2) ((D.radius k - delta Q k)/6))).trans
        (min_le_left (gap/2) ((D.radius k - delta Q k)/6))
      dsimp [gap,D] at hc
      linarith [(I k).fits]⟩

theorem chooseOuter_lt {I : Rooms Q} {η : ℝ} (hη : 0 < η) (k : RootPort Q) :
    (chooseOuter (I := I) hη k).value < η := (min_le_left _ _).trans_lt (by linarith)

theorem chooseOuter_metric {I : Rooms Q} {η : ℝ} (hη : 0 < η) (k : RootPort Q) :
    B7RetainedScale.outerRadius (rootRooms Q) k < (rootRooms Q).radius k - (chooseOuter (I := I) hη k).value := by
  let D := rootRooms Q
  unfold B7RetainedScale.outerRadius
  change _ < D.radius k - min (η/2)
    (min ((D.radius k - (delta Q k + (I k).value))/2) ((D.radius k - delta Q k)/6))
  have h := (min_le_right (η/2) (min ((D.radius k - (delta Q k + (I k).value))/2)
    ((D.radius k - delta Q k)/6))).trans
      (min_le_right ((D.radius k - (delta Q k + (I k).value))/2) ((D.radius k - delta Q k)/6))
  linarith [D.lower k]

def newDisk {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q) :=
  disk (port_delta_pos Q k) ((rootRooms Q).lower k) (I k) (W k)
    (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)).le

private theorem continuous_point (k : RootPort Q) :
    Continuous (point (rootRooms Q) k) :=
  (continuous_subtype_val.comp ((seamToRoot Q k).continuous.comp
    (continuous_subtype_val.comp (patchCoordinates (collar Q k) ((rootRooms Q).upper k)).continuous))).subtype_mk _

variable {I : Rooms Q} (W : OuterRooms I) (k : RootPort Q)

private def portMap (p : unitInterval × RootPositive Q) : RootPositive Q := by
  classical
  exact if h : p.2 ∈ carrier (rootRooms Q) k then
    let a := coords (rootRooms Q) k ⟨p.2,h⟩
    point (rootRooms Q) k (a.1,newDisk W k p.1 a.2)
  else p.2

private theorem portMap_on (u : unitInterval) (p : carrier (rootRooms Q) k) :
    portMap W k (u,p.val) =
      point (rootRooms Q) k ((coords (rootRooms Q) k p).1,
        newDisk W k u (coords (rootRooms Q) k p).2) :=
  dite_eq_left p.property

private theorem portMap_point (u : unitInterval) (a : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    portMap W k (u,point (rootRooms Q) k a) = point (rootRooms Q) k (a.1,newDisk W k u a.2) := by
  rw [portMap_on W k u ⟨_,point_mem (rootRooms Q) k a⟩,coords_point]

private theorem portMap_off {u : unitInterval} {p : RootPositive Q}
    (hp : p ∉ carrier (rootRooms Q) k) : portMap W k (u,p) = p :=
  dite_eq_right hp

private theorem portMap_boundary (u : unitInterval) (p : RootPositive Q)
    (hp : p ∉ openCarrier (rootRooms Q) k) : portMap W k (u,p) = p := by
  let D := rootRooms Q
  by_cases hc : p ∈ carrier D k
  · let a := coords D k ⟨p,hc⟩
    have he : point D k a = p := point_coords D k ⟨p,hc⟩
    have hn : ‖a.2.val‖ = D.radius k := by
      apply le_antisymm (mem_closedBall_zero_iff.mp a.2.property) (le_of_not_gt ?_)
      exact fun h => hp (he ▸ (point_open_iff D k a).2 h)
    rw [← he,portMap_point W k u a]
    rw [newDisk,disk_identity (port_delta_pos Q k) (D.lower k) (I k) (W k)
      (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)).le u a.2
      (by rw [hn]; linarith [(W k).pos])]
  · exact portMap_off W k hc

private theorem portMap_continuous : Continuous (portMap W k) := by
  let D := rootRooms Q
  let A := Prod.snd (α := unitInterval) ⁻¹' carrier D k
  let B := Prod.snd (α := unitInterval) ⁻¹' (openCarrier D k)ᶜ
  have hA : IsClosed A := (closed_carrier D k).preimage continuous_snd
  have hB : IsClosed B := (open_openCarrier D k).isClosed_compl.preimage continuous_snd
  have hf : ContinuousOn (portMap W k) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let read (p : A) := coords D k ⟨p.val.2,p.property⟩
    have hc : Continuous read :=
      (continuous_coords D k).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have ht : Continuous (fun p : A => p.val.1) := continuous_fst.comp continuous_subtype_val
    have hd := (disk_continuous (port_delta_pos Q k) (D.lower k) (I k) (W k)
      (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)).le).comp (ht.prodMk hc.snd)
    convert (continuous_point k).comp (hc.fst.prodMk hd) using 1
    funext p
    exact portMap_on W k p.val.1 ⟨p.val.2,p.property⟩
  have hg : ContinuousOn (portMap W k) B :=
    continuous_snd.continuousOn.congr (fun p hp => portMap_boundary W k p.1 p.2 hp)
  refine continuousOn_univ.mp ((hf.union_of_isClosed hg hA hB).mono ?_)
  intro p _
  by_cases hp : p.2 ∈ openCarrier D k
  · exact Or.inl (openCarrier_subset D k hp)
  · exact Or.inr hp

private theorem portMap_bijective (u : unitInterval) :
    Bijective (fun p : RootPositive Q => portMap W k (u,p)) := by
  let D := rootRooms Q
  have hd := disk_bijective (port_delta_pos Q k) (D.lower k) (I k) (W k)
    (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)).le u
  have hk (p : RootPositive Q) : portMap W k (u,p) ∈ carrier D k ↔ p ∈ carrier D k := by
    by_cases hp : p ∈ carrier D k
    · rw [portMap_on W k u ⟨p,hp⟩]
      exact iff_of_true (point_mem D k _) hp
    · rw [portMap_off W k hp]
  constructor
  · intro p q he
    change portMap W k (u,p) = portMap W k (u,q) at he
    have hmem : p ∈ carrier D k ↔ q ∈ carrier D k := by rw [← hk p,he,hk]
    by_cases hp : p ∈ carrier D k
    · let p' : carrier D k := ⟨p,hp⟩
      let q' : carrier D k := ⟨q,hmem.mp hp⟩
      rw [portMap_on W k u p',portMap_on W k u q'] at he
      have hh := congrArg (fun p : carrier D k => coords D k p)
        (Subtype.ext he : (⟨_,point_mem D k _⟩ : carrier D k) = ⟨_,point_mem D k _⟩)
      rw [coords_point,coords_point] at hh
      have hs := congrArg (fun a : loopCircle × NormalDisk (D.radius k) => a.1) hh
      have hn := congrArg (fun a : loopCircle × NormalDisk (D.radius k) => a.2) hh
      have hr : coords D k p' = coords D k q' := Prod.ext hs (hd.injective hn)
      exact (point_coords D k p').symm.trans ((congrArg (point D k) hr).trans (point_coords D k q'))
    · rw [portMap_off W k hp,portMap_off W k (fun hq => hp (hmem.mpr hq))] at he
      exact he
  · intro q
    by_cases hq : q ∈ carrier D k
    · let a := coords D k ⟨q,hq⟩
      obtain ⟨z,hz⟩ := hd.surjective a.2
      refine ⟨point D k (a.1,z),?_⟩
      change portMap W k (u,point D k (a.1,z)) = q
      rw [portMap_point W k u,show newDisk W k u z = a.2 from hz]
      exact point_coords D k ⟨q,hq⟩
    · exact ⟨q,portMap_off W k hq⟩

def tile : (unitInterval × RootPositive Q) ≃ₜ (unitInterval × RootPositive Q) := by
  let : CompactSpace (RootPositive Q) := isCompact_iff_compactSpace.mp
    (isClosed_closure.isCompact : IsCompact (positiveFace (RootSign Q)))
  let F := fun p : unitInterval × RootPositive Q => (p.1,portMap W k p)
  have hb : Bijective F := by
    constructor
    · rintro ⟨u,p⟩ ⟨v,q⟩ he
      have hu : u = v := congrArg Prod.fst he
      subst v
      exact Prod.ext rfl ((portMap_bijective W k u).injective (congrArg Prod.snd he))
    · rintro ⟨u,q⟩
      obtain ⟨p,hp⟩ := (portMap_bijective W k u).surjective q
      exact ⟨(u,p),Prod.ext rfl hp⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb)
    (continuous_fst.prodMk (portMap_continuous W k))

theorem tile_point (u : unitInterval) (a : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    tile W k (u,point (rootRooms Q) k a) =
      (u,point (rootRooms Q) k (a.1,newDisk W k u a.2)) :=
  Prod.ext rfl (portMap_point W k u a)

theorem tile_off {p : unitInterval × RootPositive Q} (hp : p.2 ∉ carrier (rootRooms Q) k) :
    tile W k p = p :=
  Prod.ext rfl (portMap_off W k hp)

end Poincare4D.B7OuterCollar
