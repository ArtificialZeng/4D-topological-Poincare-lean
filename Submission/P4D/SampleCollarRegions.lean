import Submission.P4D.Port436
import Submission.P4D.CollarDisplacement

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Metric Poincare4D LashofHandleContract

namespace LashofInitialPatch

private theorem continuous_radius : Continuous (fun x : Euclidean4 => |x 0|) :=
  (PiLp.continuous_apply 2 _ 0).abs

def M₁ : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | |x 0| < 3 / 2 ∧ ‖transverse x‖ < 5 / 4},
    (isOpen_lt continuous_radius continuous_const).inter
      (isOpen_lt continuous_transverse.norm continuous_const)⟩

def D₂ : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | 5 / 8 < |x 0| ∧ |x 0| < 7 / 4 ∧ ‖transverse x‖ < 3 / 2},
    (isOpen_lt continuous_const continuous_radius).inter
      ((isOpen_lt continuous_radius continuous_const).inter
        (isOpen_lt continuous_transverse.norm continuous_const))⟩

def Qband : Set Euclidean4 :=
  {x | 11 / 16 ≤ |x 0| ∧ |x 0| ≤ 13 / 16 ∧ ‖transverse x‖ ≤ 5 / 4}

def innerAnnulus : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | 3 / 4 < |x 0| ∧ x ∈ M₁},
    (isOpen_lt continuous_const continuous_radius).inter M₁.isOpen⟩

private def splitCoordinates : Euclidean4 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0, transverse x)
  invFun z := WithLp.toLp 2 (Fin.cons z.1 z.2)
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by
    apply Prod.ext
    · rfl
    · ext i
      rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk continuous_transverse
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private theorem isCompact_rectangle (a b : ℝ) :
    IsCompact {x : Euclidean4 | |x 0| ≤ a ∧ ‖transverse x‖ ≤ b} := by
  have hc := (isCompact_Icc : IsCompact (Icc (-a) a)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) b)
  have he : splitCoordinates.symm ''
      (Icc (-a) a ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) b) =
      {x : Euclidean4 | |x 0| ≤ a ∧ ‖transverse x‖ ≤ b} := by
    ext x
    constructor
    · rintro ⟨⟨r,y⟩, ⟨hr,hy⟩, rfl⟩
      have ht : transverse (splitCoordinates.symm (r,y)) = y := by
        ext i
        rfl
      refine ⟨abs_le.mpr hr, ?_⟩
      rw [ht]
      simpa only [mem_closedBall, dist_zero_right] using hy
    · intro hx
      refine ⟨splitCoordinates x, ⟨abs_le.mp hx.1, ?_⟩,
        splitCoordinates.symm_apply_apply x⟩
      change dist (transverse x) 0 ≤ b
      simpa only [dist_zero_right] using hx.2
  rw [← he]
  exact hc.image splitCoordinates.symm.continuous

private theorem closure_D₂_bounds {x : Euclidean4} (hx : x ∈ closure (D₂ : Set Euclidean4)) :
    5 / 8 ≤ |x 0| ∧ |x 0| ≤ 7 / 4 ∧ ‖transverse x‖ ≤ 3 / 2 := by
  have hc : IsClosed {x : Euclidean4 |
      5 / 8 ≤ |x 0| ∧ |x 0| ≤ 7 / 4 ∧ ‖transverse x‖ ≤ 3 / 2} :=
    (isClosed_le continuous_const continuous_radius).inter
      ((isClosed_le continuous_radius continuous_const).inter
        (isClosed_le continuous_transverse.norm continuous_const))
  have hs : (D₂ : Set Euclidean4) ⊆ {x : Euclidean4 |
      5 / 8 ≤ |x 0| ∧ |x 0| ≤ 7 / 4 ∧ ‖transverse x‖ ≤ 3 / 2} := by
    intro y hy
    exact ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  exact closure_minimal hs hc hx

theorem isCompact_closure_D₂ : IsCompact (closure (D₂ : Set Euclidean4)) :=
  (isCompact_rectangle (7 / 4) (3 / 2)).of_isClosed_subset isClosed_closure
    (fun _ hx => ⟨(closure_D₂_bounds hx).2.1, (closure_D₂_bounds hx).2.2⟩)

theorem closure_D₂_subset_collar : closure (D₂ : Set Euclidean4) ⊆ collar := by
  intro x hx
  have hb := closure_D₂_bounds hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hb.1, hb.2.1, hb.2.2]

theorem D₂_subset_collar : D₂ ≤ collar :=
  fun _ hx => closure_D₂_subset_collar (subset_closure hx)

theorem isCompact_Qband : IsCompact Qband := by
  have hc : IsClosed Qband :=
    (isClosed_le continuous_const continuous_radius).inter
      ((isClosed_le continuous_radius continuous_const).inter
        (isClosed_le continuous_transverse.norm continuous_const))
  exact (isCompact_rectangle (13 / 16) (5 / 4)).of_isClosed_subset hc
    (fun _ hx => ⟨hx.2.1, hx.2.2⟩)

theorem Qband_subset_D₂ : Qband ⊆ D₂ := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2]

theorem isCompact_attaching : IsCompact attaching := by
  have hc : IsClosed attaching :=
    (isClosed_eq continuous_radius continuous_const).inter
      (isClosed_le continuous_transverse.norm continuous_const)
  exact (isCompact_rectangle 1 1).of_isClosed_subset hc
    (fun _ hx => ⟨hx.1.le,hx.2⟩)

theorem attaching_subset_D₂ : attaching ⊆ D₂ := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

theorem attaching_subset_M₁ : attaching ⊆ M₁ := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem innerAnnulus_subset_D₂ : innerAnnulus ≤ D₂ := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2]

theorem innerAnnulus_subset_collar : innerAnnulus ≤ collar :=
  innerAnnulus_subset_D₂.trans D₂_subset_collar

/-- On the actual M₁, exclusion of the concrete closed band forces one of the
actual radial regions on which the original q producer is pointwise fixed. -/
theorem radial_fixed_of_not_mem_Qband (x : M₁) (hx : x.val ∉ Qband) :
    |x.val 0| ≤ 11 / 16 ∨ 13 / 16 ≤ |x.val 0| := by
  by_cases hi : |x.val 0| ≤ 11 / 16
  · exact Or.inl hi
  by_cases ho : 13 / 16 ≤ |x.val 0|
  · exact Or.inr ho
  exact False.elim (hx ⟨(lt_of_not_ge hi).le, (lt_of_not_ge ho).le, x.property.2.le⟩)

end LashofInitialPatch
