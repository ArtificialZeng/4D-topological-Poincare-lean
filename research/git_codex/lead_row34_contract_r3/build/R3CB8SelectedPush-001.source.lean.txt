import R3CB8ContactInStage

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle)
open Row34R3 (actualCollarTorusPush radialTorusTrack radialTorusTrack_initial last_torus_avoids_innerTower)

/-- Read the radius chosen by the actual compact-tube certificate. All
phases of the selected push at this radius are in the open exterior. -/
theorem selectedPush_read {Q T : LevelTree} (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) :
    ∃ t : unitInterval, 0 < t.val ∧
      ∀ p : S1 × S1, (actualCollarTorusPush S I a).inward p =
        radialTorusTrack Q 3 3 le_rfl a (by norm_num : 0 < (1/2 : ℝ)) (by norm_num) (t,p) ∧
        (actualCollarTorusPush S I a).inward p ∉ range I.into := by
  let hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  let hhalf' : (1 / 2 : ℝ) < 1 := by norm_num
  let f := radialTorusTrack Q 3 3 le_rfl a hhalf hhalf'
  let V : Set (unitInterval × (S1 × S1)) := f ⁻¹' (range I.into)ᶜ
  have hV : IsOpen V := (isCompact_range I.into.continuous).isClosed.isOpen_compl.preimage f.continuous
  have hf : ({0} : Set unitInterval) ×ˢ (univ : Set (S1 × S1)) ⊆ V := by
    rintro ⟨t,p⟩ ⟨ht,_⟩
    have ht' : t = 0 := ht
    subst t
    change f (0,p) ∉ range I.into
    rw [radialTorusTrack_initial]
    exact last_torus_avoids_innerTower I a p
  let rooms := generalized_tube_lemma isCompact_singleton isCompact_univ hV hf
  let U := rooms.choose
  let W := rooms.choose_spec.choose
  have hU : IsOpen U := rooms.choose_spec.choose_spec.1
  have h0 : (0 : unitInterval) ∈ U := rooms.choose_spec.choose_spec.2.2.1 (mem_singleton 0)
  have hall : (univ : Set (S1 × S1)) ⊆ W := rooms.choose_spec.choose_spec.2.2.2.1
  have hug : U ×ˢ W ⊆ V := rooms.choose_spec.choose_spec.2.2.2.2
  let width := Metric.isOpen_iff.mp hU 0 h0
  let r := width.choose
  have hr : 0 < r := width.choose_spec.1
  have hball : ball (0 : unitInterval) r ⊆ U := width.choose_spec.2
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  let k : unitInterval := ⟨δ * (1 : ℝ),by simpa only [mul_one] using hδ.le,
    by simpa only [mul_one] using hδ'⟩
  refine ⟨k,mul_pos hδ zero_lt_one,fun p => ?_⟩
  have hread : (actualCollarTorusPush S I a).inward p = f (k,p) := rfl
  refine ⟨hread,?_⟩
  rw [hread]
  have hk : k ∈ ball (0 : unitInterval) r := by
    change |δ * (1 : ℝ) - 0| < r
    rw [mul_one,sub_zero,abs_of_pos hδ]
    have hle : δ ≤ r / 2 := min_le_left _ _
    linarith
  exact hug (show (k,p) ∈ U ×ˢ W from ⟨hball hk,hall (mem_univ p)⟩)

theorem terminalRay_hits_selectedPush {Q T : LevelTree} (S : SmoothStage Q 3)
    (I : InternalTower Q 3 T 3) (a : PortIndex Q 3) :
    ∃ (z : AnnulusCircle Q a) (u : unitInterval) (p : S1 × S1),
      0 < u.val ∧ u.val < 1 ∧
      shadowRay Q a (z,u) = (actualCollarTorusPush S I a).inward p ∧
      shadowRay Q a (z,u) ∉ range I.into := by
  obtain ⟨t,ht,hr⟩ := selectedPush_read S I a
  obtain ⟨z,u,p,_,hu,hlt,he⟩ := shadowRay_meets_pushedTorus Q a
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num) t ht
  have h := he.trans (hr p).1.symm
  exact ⟨z,u,p,hu,hlt,h,h ▸ (hr p).2⟩

end Poincare4D.Row34R31
