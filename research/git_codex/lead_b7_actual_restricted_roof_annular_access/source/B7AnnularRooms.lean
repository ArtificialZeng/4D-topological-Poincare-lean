import B7RestrictedRoofPhase

/-! Closed marked tubes and their relative open interiors on the literal positive face. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Function
namespace Poincare4D.B7AnnularAccess
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof (radii coverInput outside zero_torus_outside_iff closed_patch_off_corner)
open B7RoofCover (seam patchStageCoordinates patchStageCoordinates_eq face_subset_boundary_range
  closedPatch_subset_face seam_delta_pos)
open B7Parent (zeroRead closedImage openImage boundaryIn)
open B7WholeExterior (negativeCorner positiveExterior positiveExterior_eq)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "J" => coverInput G pin

abbrev closedTube (a : PortIndex Q 0) (r : ℝ) : Set (Stage Q 3) := closedImage ((J).collar a) r

abbrev openTube (a : PortIndex Q 0) (r : ℝ) : Set (Stage Q 3) := openImage ((J).collar a) r

theorem closedTube_mono (a : PortIndex Q 0) {r R : ℝ} (h : r ≤ R) :
    closedTube G pin a r ⊆ closedTube G pin a R := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,(show ‖w.2‖ ≤ r from hw).trans h,rfl⟩

theorem openTube_subset_closed (a : PortIndex Q 0) (r : ℝ) :
    openTube G pin a r ⊆ closedTube G pin a r := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,(show ‖w.2‖ < r from hw).le,rfl⟩

private theorem tube_in_old (a : PortIndex Q 0) {r : ℝ} (hr : r ≤ (seam Q a).val.delta) :
    closedTube G pin a r ⊆ closedTube G pin a ((D).R a) :=
  closedTube_mono G pin a (hr.trans ((D).delta_lt a).le)

include h41 in
theorem closedTube_safe_corner (a : PortIndex Q 0) {r : ℝ} (hr : r ≤ (seam Q a).val.delta) :
    closedTube G pin a r ⊆ B7Roof.positiveFace Q \ negativeCorner Q := by
  intro x hx
  have h := tube_in_old h41 G pin a hr hx
  exact ⟨closedPatch_subset_face D a h,fun hn =>
    disjoint_left.mp (closed_patch_off_corner h41 G pin a) h hn⟩

theorem closedTube_isClosed (a : PortIndex Q 0) {r : ℝ} (hr : r ≤ (seam Q a).val.delta) :
    IsClosed (closedTube G pin a r) :=
  (B7Parent.isCompact_closedImage ((J).collar a) (hr.trans_lt
    (lt_add_of_pos_right _ ((J).collar a).ε_pos))).isClosed

include h41 in
theorem closedTube_disjoint (r : PortIndex Q 0 → ℝ) (hr : ∀ a, r a ≤ (seam Q a).val.delta) :
    Pairwise fun a b => Disjoint (closedTube G pin a (r a)) (closedTube G pin b (r b)) :=
  fun a b hab => ((D).disjoint hab).mono
    (tube_in_old h41 G pin a (hr a)) (tube_in_old h41 G pin b (hr b))

theorem openTube_trace (a : PortIndex Q 0) {r : ℝ} (hr : r ≤ (seam Q a).val.delta) :
    ∃ V : Set (Stage Q 3), IsOpen V ∧ openTube G pin a r ∩ B7Roof.positiveFace Q =
      V ∩ B7Roof.positiveFace Q := by
  obtain ⟨V,hV,he⟩ := (B7Parent.isEmbedding_boundaryIn (seam Q a).val).isInducing.isOpen_iff.mp
    (B7Parent.isOpen_openPatch ((J).collar a) (hr.trans (le_add_of_nonneg_right ((J).collar a).ε_pos.le)))
  refine ⟨V,hV,?_⟩
  ext x
  obtain hsub := face_subset_boundary_range (Q := Q) a
  constructor
  · rintro ⟨ho,hx⟩
    obtain ⟨b,rfl⟩ := hsub hx
    have ht : b ∈ boundaryIn (seam Q a).val ⁻¹' V := he.symm ▸ ho
    exact ⟨ht,hx⟩
  · rintro ⟨hv,hx⟩
    obtain ⟨b,rfl⟩ := hsub hx
    have ht : b ∈ B7Parent.openPatch ((J).collar a) r :=
      he ▸ (show b ∈ boundaryIn (seam Q a).val ⁻¹' V from hv)
    exact ⟨ht,hx⟩

private theorem zeroRead_normal_eq (a : PortIndex Q 0) {t u : ℝ} {z w : ℂ}
    (hz : ‖z‖ < (seam Q a).val.delta + ((J).collar a).ε)
    (hw : ‖w‖ < (seam Q a).val.delta + ((J).collar a).ε)
    (h : zeroRead ((J).collar a) (t,z) = zeroRead ((J).collar a) (u,w)) : w = z :=
  (((J).collar a).inj _ (B7Parent.zeroCoord_mem_model _ hz) _ (B7Parent.zeroCoord_mem_model _ hw) h).1

theorem zeroRead_mem_closed_iff (a : PortIndex Q 0) {r : ℝ} (hr : r ≤ (seam Q a).val.delta)
    (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ (seam Q a).val.delta) :
    zeroRead ((J).collar a) (t,z) ∈ closedTube G pin a r ↔ ‖z‖ ≤ r := by
  have hε := lt_add_of_pos_right (seam Q a).val.delta ((J).collar a).ε_pos
  constructor
  · rintro ⟨⟨u,w⟩,hn,he⟩
    have he' := zeroRead_normal_eq G pin a (hz.trans_lt hε)
      ((show ‖w‖ ≤ r from hn).trans_lt (hr.trans_lt hε)) he.symm
    exact he' ▸ (show ‖w‖ ≤ r from hn)
  · exact fun h => ⟨(t,z),h,rfl⟩

theorem zeroRead_mem_open_iff (a : PortIndex Q 0) {r : ℝ} (hr : r ≤ (seam Q a).val.delta)
    (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ (seam Q a).val.delta) :
    zeroRead ((J).collar a) (t,z) ∈ openTube G pin a r ↔ ‖z‖ < r := by
  have hε := lt_add_of_pos_right (seam Q a).val.delta ((J).collar a).ε_pos
  constructor
  · rintro ⟨⟨u,w⟩,hn,he⟩
    have he' := zeroRead_normal_eq G pin a (hz.trans_lt hε)
      ((show ‖w‖ < r from hn).trans (hr.trans_lt hε)) he.symm
    exact he' ▸ (show ‖w‖ < r from hn)
  · exact fun h => ⟨(t,z),h,rfl⟩

include h41 in
/-- The coordinate sphere has its entire range in the literal tube boundary. -/
theorem tube_boundary_pathConnected (a : PortIndex Q 0) {r : ℝ} (hr : 0 < r)
    (hδ : r ≤ (seam Q a).val.delta) :
    IsPathConnected (closedTube G pin a r \ openTube G pin a r) := by
  let f (p : loopCircle × sphere (0 : ℂ) r) : Stage Q 3 :=
    (patchStageCoordinates D a (p.1,⟨p.2.val,mem_closedBall_zero_iff.mpr
      ((mem_sphere_zero_iff_norm.mp p.2.property).le.trans (hδ.trans ((D).delta_lt a).le))⟩)).val
  have hf : Continuous f := continuous_subtype_val.comp ((patchStageCoordinates D a).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  have hs : Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  have he : range f = closedTube G pin a r \ openTube G pin a r := by
    ext x
    constructor
    · rintro ⟨⟨θ,z⟩,rfl⟩
      obtain ⟨t,rfl⟩ := hs θ
      have hz := mem_sphere_zero_iff_norm.mp z.property
      have hn : ‖z.val‖ ≤ (seam Q a).val.delta := hz.le.trans hδ
      change ((patchStageCoordinates D a) ((t : loopCircle),_)).val ∈ _
      rw [patchStageCoordinates_eq]
      exact ⟨(zeroRead_mem_closed_iff G pin a hδ t hn).2 hz.le,
        fun ho => hz.not_lt ((zeroRead_mem_open_iff G pin a hδ t hn).1 ho)⟩
    · rintro ⟨⟨⟨t,z⟩,hn,rfl⟩,ho⟩
      have hnδ : ‖z‖ ≤ (seam Q a).val.delta := (show ‖z‖ ≤ r from hn).trans hδ
      have he : ‖z‖ = r := le_antisymm hn
        (not_lt.mp (fun hz => ho ((zeroRead_mem_open_iff G pin a hδ t hnδ).2 hz)))
      refine ⟨((t : loopCircle),⟨z,mem_sphere_zero_iff_norm.mpr he⟩),?_⟩
      exact patchStageCoordinates_eq D a t _
  rw [← he]
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  let : PathConnectedSpace ↥(sphere (0 : ℂ) r) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hd _ hr.le)
  exact isPathConnected_range hf

private theorem single_endpoint_room (a : PortIndex Q 0) {x : Stage Q 3}
    (hx : x ∈ outside h41 G pin) :
    ∃ r : ℝ, (1 / 2 : ℝ) * (seam Q a).val.delta < r ∧
      r < (seam Q a).val.delta ∧ x ∉ closedTube G pin a r := by
  let δ := (seam Q a).val.delta
  have hδ : 0 < δ := seam_delta_pos J a
  by_cases hm : x ∈ closedTube G pin a δ
  · obtain ⟨⟨t,z⟩,hz,rfl⟩ := hm
    obtain ⟨r,hr,hn⟩ := exists_between ((zero_torus_outside_iff h41 G pin a t hz).1 hx)
    have hrδ : r < δ := hn.trans_le hz
    exact ⟨r,hr,hrδ,fun hc => hn.not_ge ((zeroRead_mem_closed_iff G pin a hrδ.le t hz).1 hc)⟩
  · refine ⟨(3 / 4 : ℝ) * δ,by linarith,by linarith,?_⟩
    exact fun hz => hm (closedTube_mono G pin a (by linarith : (3 / 4 : ℝ) * δ ≤ δ) hz)

/-- Pick deleted rooms with strict radial margin around both actual exterior endpoints. -/
theorem simultaneous_endpoint_rooms {x y : Stage Q 3}
    (hx : x ∈ outside h41 G pin) (hy : y ∈ outside h41 G pin) :
    ∃ r : PortIndex Q 0 → ℝ, ∀ a,
      (1 / 2 : ℝ) * (seam Q a).val.delta < r a ∧ r a < (seam Q a).val.delta ∧
        x ∉ closedTube G pin a (r a) ∧ y ∉ closedTube G pin a (r a) := by
  choose r hr using fun a => single_endpoint_room h41 G pin a hx
  choose R hR using fun a => single_endpoint_room h41 G pin a hy
  refine ⟨fun a => min (r a) (R a),fun a => ⟨lt_min (hr a).1 (hR a).1,
    (min_le_left _ _).trans_lt (hr a).2.1, ?_, ?_⟩⟩
  · exact fun hx' => (hr a).2.2 (closedTube_mono G pin a (min_le_left _ _) hx')
  · exact fun hy' => (hR a).2.2 (closedTube_mono G pin a (min_le_right _ _) hy')

end Poincare4D.B7AnnularAccess
