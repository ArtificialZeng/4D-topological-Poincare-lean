import R3CB4PatchMove

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34.R2 (Plane)

/-- Over a compact time interval a compactly supported homotopy of a
proper map is jointly proper. The same compact enclosure works at every time. -/
theorem proper_homotopy_of_compact_support {A X : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    {f g : C(A,X)} (H : f.Homotopy g) (hf : IsProperMap f)
    {K : Set A} (hK : IsCompact K) (hfixed : ∀ t z, z ∉ K → H (t,z) = f z) :
    IsProperMap H := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨H.continuous,fun L hL => ?_⟩
  apply (isCompact_univ.prod ((hf.isCompact_preimage hL).union hK)).of_isClosed_subset
    (hL.isClosed.preimage H.continuous)
  rintro ⟨t,z⟩ hz
  refine ⟨mem_univ _,?_⟩
  by_cases h : z ∈ K
  · exact Or.inr h
  · apply Or.inl
    change f z ∈ L
    rw [← hfixed t z h]
    exact hz

theorem SupportedCoreHomotopy.proper_track {Q : LevelTree} {f g : C(Plane,Complement Q)}
    (H : SupportedCoreHomotopy f g) (hf : IsProperMap f) :
    IsProperMap H.track :=
  proper_homotopy_of_compact_support H.track hf H.compact H.fixed

theorem MovedCores.track_proper {Q : LevelTree} {E : Row3Geometry Q}
    (M : MovedCores E) (a : PortIndex Q 1) : IsProperMap (M.track a) := by
  let H : (E.core a).Homotopy (M.core a) := ⟨M.track a,M.track_zero a,M.track_one a⟩
  exact proper_homotopy_of_compact_support H (E.core_proper a)
    (M.support_compact a) (M.track_fixed a)

theorem B4Model.compactPatchModel_jointlyProper :
    IsProperMap B4Model.compactPatchModel.gluedTrack :=
  proper_homotopy_of_compact_support B4Model.compactPatchModel.homotopy isProperMap_id
    B4Model.compactPatchModel.support_compact
    (fun t _ h => B4Model.compactPatchModel.gluedTrack_outside t h)

end Poincare4D.Row34R3
