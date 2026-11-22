import Mathlib.Topology.Order.IntermediateValue
import H3XTwoHitReference

/-! In a clean band, every new intersection is carried by one of the two
surviving pieces. Transverse determinant tracks preserve their signs. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContinuousMap
namespace Poincare4D.H3X

theorem band_intersections_eq {X : Type*} {D L R W A : Set X}
    (hD : D = L ∪ R ∪ W) (hWall : Disjoint W A) :
    D ∩ A = (L ∩ A) ∪ (R ∩ A) := by
  rw [hD]
  ext x
  constructor
  · rintro ⟨(hl | hr) | hw, ha⟩
    · exact Or.inl ⟨hl,ha⟩
    · exact Or.inr ⟨hr,ha⟩
    · exact (Set.disjoint_left.mp hWall hw ha).elim
  · rintro (⟨hl,ha⟩ | ⟨hr,ha⟩)
    · exact ⟨Or.inl (Or.inl hl),ha⟩
    · exact ⟨Or.inl (Or.inr hr),ha⟩

def band_point_hit_split {X : Type*} {D L R W A : Set X}
    (hD : D = L ∪ R ∪ W) (hWall : Disjoint W A) (hSep : Disjoint L R) :
    ↥(D ∩ A) ≃ ↥(L ∩ A) ⊕ ↥(R ∩ A) := by
  classical
  have hd : Disjoint (L ∩ A) (R ∩ A) :=
    hSep.mono (inter_subset_left) (inter_subset_left)
  exact (Equiv.cast (congrArg (fun S : Set X => ↥S) (band_intersections_eq hD hWall))).trans (Equiv.Set.union hd)

/-- No intermediate creation or loss of transversality occurs on this matched
hit track. The endpoint determinant signs must agree. -/
theorem endpoint_sign_of_nonzero_det (d : ℝ → ℝ)
    (hd : ContinuousOn d (Icc (0:ℝ) 1)) (h : ∀ x ∈ Icc (0:ℝ) 1, d x ≠ 0) :
    (0 < d 0 ↔ 0 < d 1) := by
  constructor
  · intro h0
    by_contra! h1
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hd
      (show (0:ℝ) ∈ Icc (d 1) (d 0) from ⟨h1,h0.le⟩)
    exact h x hx he
  · intro h1
    by_contra! h0
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hd
      (show (0:ℝ) ∈ Icc (d 0) (d 1) from ⟨h0,h1.le⟩)
    exact h x hx he

/-- The sign arithmetic has a genuine nonconstant determinant track. -/
theorem nonconstant_det_track_reference :
    (0 < (0:ℝ)+1 ↔ 0 < (1:ℝ)+1) ∧ (0:ℝ)+1 ≠ (1:ℝ)+1 := by
  refine ⟨endpoint_sign_of_nonzero_det (fun x : ℝ => x + 1)
    ((continuous_id.add continuous_const).continuousOn) ?_, by norm_num⟩
  intro x hx
  exact ne_of_gt (by linarith [hx.1])

#print axioms band_point_hit_split
#print axioms endpoint_sign_of_nonzero_det
#print axioms nonconstant_det_track_reference
end Poincare4D.H3X
