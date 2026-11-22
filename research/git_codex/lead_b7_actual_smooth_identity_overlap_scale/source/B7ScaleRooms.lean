import B7OuterChart
import B7OffSeamChart
import Lean

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage rootMark)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms port_delta_pos)
open DifferentialGeometry.Topology
open B7Parent (NormalDisk closedImage zeroRead)

variable {Q : LevelTree}

/- The accepted radial thickening estimate applies to any positive radius. -/
open Lean in
local macro "diskThickening" : term =>
  pure (mkIdent (((`_private.B7ParentPatches).num 0 |>.str "Poincare4D" |>.str "B7Parent").str
    "fundamental_subset_thickening"))

private theorem extend_image (k : RootPort Q) (r : ℝ) (hr : 0 < r)
    (hupper : r < delta Q k + (collar Q k).ε)
    {U : Set (Stage Q 3)} (ho : IsOpen U) (hU : closedImage (collar Q k) r ⊆ U) :
    ∃ s, r < s ∧ s < delta Q k + (collar Q k).ε ∧ closedImage (collar Q k) s ⊆ U := by
  let C := collar Q k
  let V := {p : ℝ × ℂ | ‖p.2‖ < delta Q k + C.ε} ∩ zeroRead C ⁻¹' U
  let K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r
  have hv : IsOpen V := (B7Parent.continuousOn_zeroRead C).isOpen_inter_preimage
    (isOpen_lt continuous_snd.norm continuous_const) ho
  have hk : K ⊆ V := by
    rintro p ⟨_,hp⟩
    have hn := mem_closedBall_zero_iff.mp hp
    exact ⟨hn.trans_lt hupper,hU ⟨p,hn,rfl⟩⟩
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨e,he,hev⟩ := hc.exists_thickening_subset_open hv hk
  let a := min ((delta Q k + C.ε - r)/2) (e/2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hle : a < e := (min_le_right _ _).trans_lt (by linarith)
  have hs : r + a < delta Q k + C.ε := by
    have h := min_le_left ((delta Q k + C.ε - r)/2) (e/2)
    linarith
  refine ⟨r+a,lt_add_of_pos_right _ ha,hs,?_⟩
  rw [B7Parent.closedImage_eq_fundamental C _ hs]
  rintro _ ⟨p,hp,rfl⟩
  exact (hev (diskThickening hr he hle hp)).2

/-- Enlarge only the selected original room, keeping its literal collar
and every other room radius. -/
structure Extension (Q : LevelTree) (k : RootPort Q) where
  rooms : RootRooms Q
  larger : (rootRooms Q).radius k < rooms.radius k
  others : ∀ j, j ≠ k → rooms.radius j = (rootRooms Q).radius j

def extendRoom (k : RootPort Q) : Extension Q k := by
  classical
  let D := rootRooms Q
  let C := collar Q k
  let bad := range (rootMark Q 3) ∪ ⋃ j : {j : RootPort Q // j ≠ k}, closedImage (collar Q j.val) (D.radius j.val)
  have hc : IsClosed bad := by
    have hmark : IsClosed (range (rootMark Q 3)) :=
      (isCompact_range (rootMark Q 3).continuous).isClosed
    have hother : IsClosed (⋃ j : {j : RootPort Q // j ≠ k}, closedImage (collar Q j.val) (D.radius j.val)) :=
      isClosed_iUnion_of_finite (ι := {j : RootPort Q // j ≠ k})
        (fun j => (B7Parent.isCompact_closedImage (collar Q j.val) (D.upper j.val)).isClosed)
    exact hmark.union hother
  have hu : closedImage C (D.radius k) ⊆ badᶜ := by
    intro x hx hb
    rcases hb with hb | hb
    · exact disjoint_left.mp (D.away k) hx hb
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp (D.disjoint j.property) hj hx
  let h := extend_image k (D.radius k) ((port_delta_pos Q k).trans (D.lower k))
    (D.upper k) hc.isOpen_compl hu
  let s := h.choose
  have hs := h.choose_spec
  let f (j : RootPort Q) := if j = k then s else D.radius j
  have hk : f k = s := ite_eq_left rfl
  have hj (j : RootPort Q) (hn : j ≠ k) : f j = D.radius j := ite_eq_right hn
  have ha : ∀ j, Disjoint (closedImage (collar Q j) (f j)) (range (rootMark Q 3)) := by
    intro j
    by_cases hn : j = k
    · subst j
      rw [hk,disjoint_left]
      exact fun _ hx hy => (hs.2.2 hx) (Or.inl hy)
    · rw [hj j hn]
      exact D.away j
  have hb (j : RootPort Q) (hn : j ≠ k) :
      Disjoint (closedImage C (f k)) (closedImage (collar Q j) (f j)) := by
    rw [hk,hj j hn,disjoint_left]
    exact fun _ hx hy => (hs.2.2 hx) (Or.inr (mem_iUnion.mpr ⟨⟨j,hn⟩,hy⟩))
  have hlarge : D.radius k < f k := by rw [hk]; exact hs.1
  refine ⟨⟨f,?_,?_,ha,?_⟩,hlarge,hj⟩
  · intro j
    by_cases hn : j = k
    · subst j
      rw [hk]
      exact (D.lower k).trans hs.1
    · rw [hj j hn]
      exact D.lower j
  · intro j
    by_cases hn : j = k
    · subst j
      rw [hk]
      exact hs.2.1
    · rw [hj j hn]
      exact D.upper j
  · intro i j hij
    by_cases hi : i = k
    · subst i
      exact hb j hij.symm
    · by_cases hj' : j = k
      · subst j
        exact (hb i hi).symm
      · rw [hj i hi,hj j hj']
        exact D.disjoint hij

theorem extended_carrier_iff (k : RootPort Q) (E : Extension Q k)
    (q : loopCircle × NormalDisk (E.rooms.radius k)) :
    point E.rooms k q ∈ carrier (rootRooms Q) k ↔ ‖q.2.val‖ ≤ (rootRooms Q).radius k := by
  obtain ⟨τ,hτ⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) q.1
  obtain ⟨θ,z⟩ := q
  change (τ : loopCircle) = θ at hτ
  subst θ
  change rootIn Q (point E.rooms k ((τ : loopCircle),z)).val ∈ closedImage (collar Q k) _ ↔ _
  rw [point_stage]
  constructor
  · rintro ⟨⟨t,w⟩,hw,he⟩
    have hw' := B7Parent.zeroCoord_mem_model (collar Q k) (hw.trans_lt ((rootRooms Q).upper k)) (t := t)
    have hz' := B7Parent.zeroCoord_mem_model (collar Q k)
      ((mem_closedBall_zero_iff.mp z.property).trans_lt (E.rooms.upper k)) (t := τ)
    have heq := ((collar Q k).inj _ hw' _ hz' he).1
    change z.val = w at heq
    change ‖z.val‖ ≤ (rootRooms Q).radius k
    rwa [heq]
  · intro hz
    exact ⟨(τ,z.val),hz,rfl⟩

theorem extended_agrees (k : RootPort Q) (E : Extension Q k) (τ : ℝ)
    (z : NormalDisk (E.rooms.radius k)) (hz : ‖z.val‖ ≤ (rootRooms Q).radius k) :
    point E.rooms k ((τ : loopCircle),z) =
      point (rootRooms Q) k ((τ : loopCircle),⟨z.val,mem_closedBall_zero_iff.mpr hz⟩) := by
  apply Subtype.ext
  apply Thm51Rows34.blockIn_injective Q 3 0 (Nat.zero_le 3) (FiniteBranchingPlumbingTower.rootVertex Q)
  change rootIn Q _ = rootIn Q _
  rw [point_stage,point_stage]

theorem extended_identity (k : RootPort Q) (E : Extension Q k) {I : Rooms Q} (W : OuterRooms I)
    (q : loopCircle × NormalDisk (E.rooms.radius k))
    (hq : (rootRooms Q).radius k - (W k).value/2 < ‖q.2.val‖) :
    point E.rooms k q ∈ identityRoom W k := by
  let D := rootRooms Q
  let p := point E.rooms k q
  have hav (j : RootPort Q) (hj : j ≠ k) : p ∉ carrier D j := by
    intro hp
    have hp' : p ∈ carrier E.rooms j := by simpa only [carrier,E.others j hj] using hp
    exact disjoint_left.mp (disjoint_carrier E.rooms hj) hp' (point_mem E.rooms k q)
  by_cases h : ‖q.2.val‖ ≤ D.radius k
  · obtain ⟨τ,hτ⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) q.1
    obtain ⟨θ,z⟩ := q
    change (τ : loopCircle) = θ at hτ
    subst θ
    rw [extended_agrees k E τ z h]
    exact point_mem_identityRoom W k _ hq
  · have hn : p ∉ carrier D k := fun hp => h ((extended_carrier_iff k E q).1 hp)
    intro hp
    rcases hp with ⟨b,_,he⟩ | hb
    · have hx : point E.rooms k q ∈ carrier D k := by rw [← he]; exact b.property
      exact hn hx
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
      exact hav j.val j.property hj

end Poincare4D.B7IdentityScale
