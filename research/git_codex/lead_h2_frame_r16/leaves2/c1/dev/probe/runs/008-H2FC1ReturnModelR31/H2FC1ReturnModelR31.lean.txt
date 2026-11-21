import H2FC1ReturnR31

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace

namespace Poincare4D.H2F
open DifferentialGeometry.Topology

private def endpoints : Set ℝ := {-1,1}
private def supportBand : Set ℝ := Icc (-1) 1
private def shellBand : Set ℝ := Ioo (-2) 2

private def clampModel : C(ℝ,ℝ) :=
  ⟨fun x => (Set.projIcc (-1 : ℝ) 1 (by norm_num) x).val,
    continuous_subtype_val.comp (continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1)))⟩

/-- Actual deformation with a proper shell and two distinct relative
endpoints. This tests the support excision on an inhabited pair. -/
theorem real_return_model_R31 : RelativeReturnR31 endpoints supportBand := by
  refine ⟨clampModel,?_,?_,?_⟩
  · refine ⟨{toContinuousMap := ⟨fun q => (1-q.1.val) * clampModel q.2 + q.1.val*q.2, ?_⟩
             map_zero_left := fun x => by simp
             map_one_left := fun x => by simp}⟩
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (clampModel.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  · intro x hx
    have hh : x ∈ Icc (-1 : ℝ) 1 := by
      rcases (show x = -1 ∨ x = 1 from hx) with rfl | rfl <;> norm_num
    change (Set.projIcc (-1 : ℝ) 1 (by norm_num) x).val = x
    rw [Set.projIcc_of_mem _ hh]
  · intro x
    exact Or.inl (Set.projIcc (-1 : ℝ) 1 (by norm_num) x).property

theorem real_pair_shell_lifts_R31 (d : ℕ) :
    Surjective (integralRelativeHomologyMap d (singularSubspaceInclusion shellBand)
      (show MapsTo (singularSubspaceInclusion shellBand) (Subtype.val ⁻¹' endpoints) endpoints from fun _ h => h)) := by
  apply relativeMap_surjective_of_return_R31 endpoints supportBand shellBand isClosed_Icc
  · unfold supportBand shellBand
    rw [isOpen_Ioo.interior_eq]
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · exact real_return_model_R31

end Poincare4D.H2F
