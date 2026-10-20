import CommonFiniteIteration
import AllCommonValueBuffers

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
variable (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
  (C : ∀i : valueIndex F, CommonCrossing F (value F i) (buffer F hends i))

/-- Original actual cut bands fit the genuine ordered numerical buffers. -/
theorem chosen_cuts_inside (i : valueIndex F) : u<(C i).lowerCut ∧ (C i).upperCut<v := by
  have hL := buffer_lower hends i
  have hU := buffer_upper hends i
  have hb := (C i).width_le
  have hp := (C i).scales.positive
  change u<value F i-(C i).scales.b/4 ∧ value F i+(C i).scales.b/4<v
  constructor <;> linarith

theorem chosen_cuts_ordered {i j : valueIndex F} (hij : i<j) :
    (C i).upperCut<(C j).lowerCut := by
  have hs := buffer_separated hends hij
  have hi := (C i).width_le
  have hj := (C j).width_le
  have hpi := (C i).scales.positive
  have hpj := (C j).scales.positive
  change value F i+(C i).scales.b/4<value F j-(C j).scales.b/4
  linarith

theorem chosen_cut_values (i : valueIndex F) :
    (C i).lowerCut<value F i ∧ value F i<(C i).upperCut := by
  change value F i-(C i).scales.b/4<value F i ∧ value F i<value F i+(C i).scales.b/4
  constructor <;> linarith [(C i).scales.positive]

theorem chosen_gap_positive (huv : u<v) (k : Fin ((allCriticalValues F).card+1)) :
    commonGapStart u C k<commonGapEnd v C k := by
  by_cases hz : k.val=0
  · rw [commonGapStart,dite_eq_left hz]
    by_cases hn : k.val<(allCriticalValues F).card
    · rw [commonGapEnd,dite_eq_left hn]
      exact (chosen_cuts_inside hends C _).1
    · rw [commonGapEnd,dite_eq_right hn]
      exact huv
  · rw [commonGapStart,dite_eq_right hz]
    by_cases hn : k.val<(allCriticalValues F).card
    · rw [commonGapEnd,dite_eq_left hn]
      exact chosen_cuts_ordered hends C (by change k.val-1<k.val; omega)
    · rw [commonGapEnd,dite_eq_right hn]
      exact (chosen_cuts_inside hends C _).2

theorem chosen_gap_subset (k : Fin ((allCriticalValues F).card+1)) :
    Icc (commonGapStart u C k) (commonGapEnd v C k)⊆Icc u v := by
  have hstart : u≤commonGapStart u C k := by
    unfold commonGapStart
    split
    · exact le_rfl
    · exact ((chosen_cuts_inside hends C _).1.trans
        ((chosen_cut_values hends C _).1.trans (chosen_cut_values hends C _).2)).le
  have hend : commonGapEnd v C k≤v := by
    unfold commonGapEnd
    split
    · exact (((chosen_cut_values hends C _).1.trans (chosen_cut_values hends C _).2).trans
        (chosen_cuts_inside hends C _).2).le
    · exact le_rfl
  exact fun _ hx => ⟨hstart.trans hx.1,hx.2.trans hend⟩

/-- Every value from the complete all-strata set lies strictly outside each
closed actual regular gap, including the initial/final gaps and zero-value case. -/
theorem chosen_gap_no_value (k : Fin ((allCriticalValues F).card+1)) (d : ℝ)
    (hd : d∈allCriticalValues F)
    (hb : d∈Icc (commonGapStart u C k) (commonGapEnd v C k)) : False := by
  obtain ⟨i,rfl⟩ := value_exhaustive F hd
  by_cases hik : i.val<k.val
  · have hk : k.val≠0 := by omega
    have hj : k.val-1<(allCriticalValues F).card := by have h:=k.isLt; omega
    have hv : value F i≤value F ⟨k.val-1,hj⟩ :=
      (value_strictMono F).monotone (by change i.val≤k.val-1; omega)
    rw [commonGapStart,dite_eq_right hk] at hb
    exact (not_lt_of_ge hb.1) (hv.trans_lt (chosen_cut_values hends C ⟨k.val-1,hj⟩).2)
  · have hk : k.val<(allCriticalValues F).card := by have h:=i.isLt; omega
    have hv : value F ⟨k.val,hk⟩≤value F i :=
      (value_strictMono F).monotone (by change k.val ≤ i.val; omega)
    rw [commonGapEnd,dite_eq_left hk] at hb
    exact (not_lt_of_ge hb.2) ((chosen_cut_values hends C ⟨k.val,hk⟩).1.trans_le hv)

/-- Genuine regularity of ALL THREE original strata, not the old interior-
only gap condition or whole-interval absence of endpoint critical points. -/
theorem chosen_gap_regular (k : Fin ((allCriticalValues F).card+1)) :
    (∀x, g x∈Icc (commonGapStart u C k) (commonGapEnd v C k) →
      ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) ∧
    (∀x, f₀ x∈Icc (commonGapStart u C k) (commonGapEnd v C k) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) ∧
    (∀x, f₁ x∈Icc (commonGapStart u C k) (commonGapEnd v C k) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx hcrit
    exact chosen_gap_no_value hends C k (g x)
      ((exact_membership_checkpoint F (g x)).mpr (Or.inl ⟨x,chosen_gap_subset hends C k hx,hcrit,rfl⟩)) hx
  · intro x hx hcrit
    exact chosen_gap_no_value hends C k (f₀ x)
      ((exact_membership_checkpoint F (f₀ x)).mpr (Or.inr (Or.inl ⟨x,chosen_gap_subset hends C k hx,hcrit,rfl⟩))) hx
  · intro x hx hcrit
    exact chosen_gap_no_value hends C k (f₁ x)
      ((exact_membership_checkpoint F (f₁ x)).mpr (Or.inr (Or.inr ⟨x,chosen_gap_subset hends C k hx,hcrit,rfl⟩))) hx
end Poincare4D.FiniteCommonCriticalAttachments
