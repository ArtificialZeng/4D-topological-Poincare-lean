import B7RestrictedRoofData

/-! Zero-depth trace of the deleted image on the old torus and expanded parent patch. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage rootMark)
open Thm51Rows34.R2 (BlockPin)
open B7Parent (closedImage zeroRead closedImage_delta)
open B7RoofCover (seam torus closedPatch_subset_face face_branch_overlap torus_subset_patch
  patchStageCoordinates_eq patchStageCoordinates_mem_torus seam_delta_pos)
open Row4Design (theorem41Strong branchSet)
open SmoothStageLead SeamCompression
open B7Thinning B7Theorem42Actual B7WholeExterior
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "E" => outside h41 G pin

private theorem root_image_excluded {x : Stage Q 3} (hx : x ∈ range (rootMap G (certifiedCollars Q))) :
    x ∉ E :=
  fun ho => ho ((Set.ext_iff.mp (actualPlacement h41 G pin).whole_image x).2 (Or.inl hx))

theorem inner_zero_excluded (a : PortIndex Q 0) (r : ℝ) (z : ℂ)
    (hn : ‖z‖ ≤ (1 / 2 : ℝ) * (seam Q a).val.delta) :
    zeroRead ((coverInput G pin).collar a) (r,z) ∉ E := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q k
  let s := (seam Q a).val
  let C := (coverInput G pin).collar a
  let h := (D).h a
  let w : ℂ × ℂ := ((r : ℂ),(2 : ℝ) • z)
  have hw : ‖w.2‖ ≤ s.delta := by
    change ‖(2 : ℝ) • z‖ ≤ s.delta
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith
  have hW : compressCoord h (half Q a) w = ((r : ℂ),z) := by
    refine Prod.ext (show (compressCoord h (half Q a) w).1 = (r : ℂ) from rfl) ?_
    change scale h (half Q a) (r : ℂ).im • ((2 : ℝ) • z) = z
    rw [Complex.ofReal_im, B7Exterior.scale_at_zero, smul_smul]
    simp [half]
  obtain ⟨b,c,_,_,hphase,hnormal,_,hc,_⟩ :=
    depthZero_read C h (half_pos Q a) (half_lt_one Q a) (q := w) (Complex.ofReal_im r) hw
  have hcb : c = compressMark (half Q a) (half_pos Q a) (half_lt_one Q a) b :=
    Prod.ext hphase (Subtype.ext hnormal)
  have hz : zeroRead C (r,z) ∈ newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k := by
    refine ⟨b, (rootAttach_stage Q k _).trans ?_⟩
    rw [hW,hcb] at hc
    exact hc.symm
  rw [← (thinnedRoot G (certifiedCollars Q)).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k] at hz
  exact root_image_excluded h41 G pin hz.1

theorem zero_torus_outside_iff (a : PortIndex Q 0) (r : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ (seam Q a).val.delta) :
    zeroRead ((coverInput G pin).collar a) (r,z) ∈ E ↔
      (1 / 2 : ℝ) * (seam Q a).val.delta < ‖z‖ := by
  constructor
  · exact fun he => lt_of_not_ge (fun hn => inner_zero_excluded h41 G pin a r z hn he)
  · intro hn
    have hq : ((r : ℂ), z) ∈ strip (seam Q a).val.delta ((D).h a) :=
      ⟨by simp, by simpa using ((D).h_pos a).le, hz⟩
    have hc := canonical_gamma_iff h41 G pin a hq
    change zeroRead ((coverInput G pin).collar a) (r,z) ∈ canonicalRange h41 G pin a ↔ _ at hc
    rw [Complex.ofReal_im, B7Exterior.scale_at_zero] at hc
    have hb : zeroRead ((coverInput G pin).collar a) (r,z) ∈ torus Q a := by
      change _ ∈ closedSeam Q 3 _
      rw [← closedImage_delta ((coverInput G pin).collar a)]
      exact ⟨(r,z),hz,rfl⟩
    have hB : zeroRead ((coverInput G pin).collar a) (r,z) ∈ branchSet Q 2 a :=
      ((Set.ext_iff.mp (face_branch_overlap D a) _).2 hb).2
    exact branch_outside_of_noncanonical h41 G pin a hB (fun hh => hn.not_ge (hc.1 hh))

theorem face_outside_noncanonical {x : Stage Q 3} (hf : x ∈ B7Roof.positiveFace Q)
    (hx : x ∈ E) (a : PortIndex Q 0) : x ∉ canonicalRange h41 G pin a := by
  intro hc
  have ht : x ∈ torus Q a :=
    (Set.ext_iff.mp (face_branch_overlap D a) x).1
      ⟨hf, canonical_subset_branch h41 G pin a hc⟩
  change x ∈ closedSeam Q 3 _ at ht
  rw [← closedImage_delta ((coverInput G pin).collar a)] at ht
  obtain ⟨⟨r,z⟩,hn,rfl⟩ := ht
  have hs : ((r : ℂ), z) ∈ strip (seam Q a).val.delta ((D).h a) :=
    ⟨by simp, by simpa using ((D).h_pos a).le, hn⟩
  have hh := (canonical_gamma_iff h41 G pin a hs).1 hc
  rw [Complex.ofReal_im, B7Exterior.scale_at_zero] at hh
  exact inner_zero_excluded h41 G pin a r z hh hx

theorem closed_patch_off_corner (a : PortIndex Q 0) :
    Disjoint (closedImage ((coverInput G pin).collar a) ((D).R a)) (negativeCorner Q) := by
  apply ((D).away a).mono_right
  rintro x ⟨b,⟨_,hb⟩,rfl⟩
  obtain ⟨p,hp⟩ := hb
  exact ⟨p,congrArg (B7Roof.rootBlock Q) hp⟩

theorem patch_outside_of_off_torus (a : PortIndex Q 0) {x : Stage Q 3}
    (hx : x ∈ closedImage ((coverInput G pin).collar a) ((D).R a)) (ht : x ∉ torus Q a) :
    x ∈ E := by
  have hf := closedPatch_subset_face D a hx
  have hp : x ∈ positiveExterior Q := by
    refine ⟨hf,?_⟩
    rintro (hm | hc)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hm
      let b := rootPort Q k
      have ho : x ∈ oldAttach Q k := by
        obtain ⟨p,rfl⟩ := hk
        exact mem_range_self _
      have hb : x ∈ branchSet Q 2 b :=
        ((Set.ext_iff.mp (original_root_branch_overlap k) x).2 ho).2
      have htb := (Set.ext_iff.mp (face_branch_overlap D b) x).1 ⟨hf,hb⟩
      by_cases hab : a = b
      · exact ht (hab ▸ htb)
      · exact (disjoint_left.mp ((D).disjoint hab)) hx
          (B7RoofCover.patch_subset_closed D b (torus_subset_patch D b htb))
    · exact (disjoint_left.mp (closed_patch_off_corner h41 G pin a)) hx hc
  exact ((Set.ext_iff.mp (positiveExterior_eq h41 G pin) x).1 hp).2

theorem zero_patch_outside_iff (a : PortIndex Q 0) (r : ℝ) {z : ℂ} (hz : ‖z‖ ≤ (D).R a) :
    zeroRead ((coverInput G pin).collar a) (r,z) ∈ E ↔
      (1 / 2 : ℝ) * (seam Q a).val.delta < ‖z‖ := by
  constructor
  · exact fun he => lt_of_not_ge (fun hn => inner_zero_excluded h41 G pin a r z hn he)
  · intro he
    by_cases hn : ‖z‖ ≤ (seam Q a).val.delta
    · exact (zero_torus_outside_iff h41 G pin a r hn).2 he
    · apply patch_outside_of_off_torus h41 G pin a ⟨(r,z),hz,rfl⟩
      let w : B7Parent.NormalDisk ((D).R a) := ⟨z,mem_closedBall_zero_iff.mpr hz⟩
      rw [← patchStageCoordinates_eq D a r w, patchStageCoordinates_mem_torus]
      exact hn

def annulus (a : PortIndex Q 0) : Set (Stage Q 3) := torus Q a ∩ E

theorem annulus_coords (a : PortIndex Q 0) :
    annulus h41 G pin a = (fun p : ℝ × ℂ => zeroRead ((coverInput G pin).collar a) p) ''
      {p | (1 / 2 : ℝ) * (seam Q a).val.delta < ‖p.2‖ ∧ ‖p.2‖ ≤ (seam Q a).val.delta} := by
  have ht : torus Q a = closedImage ((coverInput G pin).collar a) (seam Q a).val.delta :=
    (closedImage_delta ((coverInput G pin).collar a)).symm
  unfold annulus
  rw [ht]
  ext x
  constructor
  · rintro ⟨⟨⟨r,z⟩,hz,rfl⟩,he⟩
    exact ⟨(r,z),⟨(zero_torus_outside_iff h41 G pin a r hz).1 he,hz⟩,rfl⟩
  · rintro ⟨⟨r,z⟩,⟨hn,hz⟩,rfl⟩
    exact ⟨⟨(r,z),hz,rfl⟩,(zero_torus_outside_iff h41 G pin a r hz).2 hn⟩

end Poincare4D.B7RestrictedRoof
