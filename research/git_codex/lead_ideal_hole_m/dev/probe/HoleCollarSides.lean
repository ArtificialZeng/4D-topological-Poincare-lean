import HolePlanarCollar
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.IdealDesign.HoleFibre

/-- An explicit middle-of-arc sample for deciding which side is the disk. -/
def middleAngle : Real.Angle := ((Real.pi - 3 / 16 : ℝ) : Real.Angle)

theorem kappa_middle (r : Set.Ioo (-3 : ℝ) 3) :
    kappa (middleAngle, r) = (Real.pi, 1 - (r.val : ℝ) / 64) := by
  let z : ℝ := Real.pi - 3 / 16
  have h0 : sW4 < z := by dsimp [z, sW4]; linarith [pi_gt']
  have h1 : z < sW1 := by dsimp [z, sW1]; linarith [pi_gt']
  have hTheta : ΘI z = Real.pi := by dsimp [z, ΘI]; ring
  have hW : ‖WI Real.pi‖ = 1 / 4 := by
    rw [WI_of_ge (by linarith [pi_gt'])]
    norm_num [lq]
  let S : ℝ → ℝ := fun _ => ΘI z
  let T : ℝ → ℝ := fun a => 1 - wtr * a / ‖WI (ΘI z)‖
  have hc := collar_arcI (by norm_num : (0 : ℝ) ≤ 2) le_rfl h0 h1 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  have hp : (S 2, T 2) ∈ collarSet 2 := Or.inl (Or.inl (Or.inl (by simpa [S, T] using hc.1)))
  have hm : spanMap (S 2, T 2) = tubeChart (middleAngle, (2 : ℂ) * collarNormal middleAngle) := by
    simpa [S, T, strip3, spanMap_apply, middleAngle, z] using (FF_arcI_collar h0 h1 2 0).symm
  let P : NormalProfile middleAngle :=
    ⟨S, T, continuous_const, by dsimp [T]; fun_prop, edge_point_unique hp hm,
      fun a _ n => by simpa [S, T, middleAngle, z] using FF_arcI_collar h0 h1 a n⟩
  rw [kappa_profile _ P]
  dsimp [P, S, T]
  rw [hTheta, hW]
  norm_num [wtr]
  ring

theorem middle_lower_outside : kappa (middleAngle, ⟨1, by norm_num⟩) ∉ truncDisk 2 := by
  rw [kappa_middle]
  intro h
  have hp : spanA < Real.pi := by unfold spanA; linarith [pi_gt']
  have hq : Real.pi < spanB := by unfold spanB; linarith [pi_gt']
  have hh := (mem_truncDisk_iff (by norm_num : (0 : ℝ) ≤ 2) le_rfl).mp h
  have ht := hh.2.2
  rw [truncHalf_of_mem hp hq, WI_of_ge (by linarith [pi_gt'])] at ht
  norm_num [wtr, lq] at ht

theorem middle_upper_inside : kappa (middleAngle, ⟨5 / 2, by norm_num⟩) ∈ interior (truncDisk 2) := by
  rw [kappa_middle, interior_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl]
  have hp : spanA < Real.pi := by unfold spanA; linarith [pi_gt']
  have hq : Real.pi < spanB := by unfold spanB; linarith [pi_gt']
  refine ⟨lt_of_le_of_lt (truncLeft_le_spanA (by norm_num : (2 : ℝ) ≤ 2)) hp,
    lt_of_lt_of_le hq (spanB_le_truncRight (by norm_num : (2 : ℝ) ≤ 2)), ?_⟩
  rw [truncHalf_of_mem hp hq, WI_of_ge (by linarith [pi_gt'])]
  norm_num [wtr, lq]

theorem kappa_not_frontier {p : CollarDomain} (hp : p.2.val ≠ 2) :
    kappa p ∉ frontier (truncDisk 2) := by
  intro hf
  rw [frontier_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl,
    truncEdge_eq (by norm_num : (0 : ℝ) < 2) le_rfl, ← range_innerCircleMap] at hf
  obtain ⟨u, hu⟩ := hf
  have he := injective_kappa (hu.symm.trans (kappa_edge u).symm)
  exact hp (congrArg (fun q : CollarDomain => q.2.val) he)

/-- Connectedness cannot cross the frontier without meeting it. -/
theorem side_cover {A : Type*} [TopologicalSpace A] {f : A → ℝ × ℝ}
    (hf : ∀ a, f a ∉ frontier (truncDisk 2)) :
    range f ⊆ interior (truncDisk 2) ∪ (truncDisk 2)ᶜ := by
  rintro _ ⟨a, rfl⟩
  by_cases h : f a ∈ truncDisk 2
  · left
    by_contra hi
    exact hf a ⟨subset_closure h, hi⟩
  · exact Or.inr h

abbrev LowerParams := Real.Angle × Set.Ioo (-3 : ℝ) 2
abbrev UpperParams := Real.Angle × Set.Ioo (2 : ℝ) 3

def lowerMap (p : LowerParams) : ℝ × ℝ :=
  kappa (p.1, ⟨p.2.val, p.2.property.1, lt_trans p.2.property.2 (by norm_num)⟩)
def upperMap (p : UpperParams) : ℝ × ℝ :=
  kappa (p.1, ⟨p.2.val, lt_trans (by norm_num) p.2.property.1, p.2.property.2⟩)

theorem continuous_lowerMap : Continuous lowerMap := by
  apply continuous_kappa.comp
  apply Continuous.prodMk continuous_fst
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_snd

theorem continuous_upperMap : Continuous upperMap := by
  apply continuous_kappa.comp
  apply Continuous.prodMk continuous_fst
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_snd

theorem lowerMap_outside (p : LowerParams) : lowerMap p ∉ truncDisk 2 := by
  letI : PreconnectedSpace (Set.Ioo (-3 : ℝ) 2) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hc := isPreconnected_range continuous_lowerMap
  have hf : ∀ a : LowerParams, lowerMap a ∉ frontier (truncDisk 2) := by
    intro a
    exact kappa_not_frontier (ne_of_lt a.2.property.2)
  have hs := hc.subset_right_of_subset_union isOpen_interior
    (isCompact_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl).isClosed.isOpen_compl
    (Set.disjoint_left.mpr (fun x hx hxc => hxc (interior_subset hx))) (side_cover hf)
    ⟨lowerMap (middleAngle, ⟨1, by norm_num⟩), ⟨_, rfl⟩, middle_lower_outside⟩
  exact hs ⟨p, rfl⟩

theorem upperMap_inside (p : UpperParams) : upperMap p ∈ interior (truncDisk 2) := by
  letI : PreconnectedSpace (Set.Ioo (2 : ℝ) 3) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hc := isPreconnected_range continuous_upperMap
  have hf : ∀ a : UpperParams, upperMap a ∉ frontier (truncDisk 2) := by
    intro a
    exact kappa_not_frontier (ne_of_gt a.2.property.1)
  have hs := hc.subset_left_of_subset_union isOpen_interior
    (isCompact_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl).isClosed.isOpen_compl
    (Set.disjoint_left.mpr (fun x hx hxc => hxc (interior_subset hx))) (side_cover hf)
    ⟨upperMap (middleAngle, ⟨5 / 2, by norm_num⟩), ⟨_, rfl⟩, middle_upper_inside⟩
  exact hs ⟨p, rfl⟩

end Poincare4D.IdealDesign.HoleParam
