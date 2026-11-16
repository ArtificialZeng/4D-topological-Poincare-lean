import B2SReduce
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open Section10Skeleton
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z}

theorem changes_refl (S : MorseState D) : Changes S S := by
  refine ⟨∅,?_,?_,?_⟩
  · simp [InteriorSupport]
  · intro x _
    rfl
  · intro x _
    rfl

theorem allowed_empty (S : MorseState D) (h : Crit S = ∅) (A : Set ℕ) : Allowed S A := by
  intro x hx
  rw [h] at hx
  exact False.elim hx

theorem ordered_empty (S : MorseState D) (h : Crit S = ∅) : Ordered S := by
  intro x hx
  rw [h] at hx
  exact False.elim hx

/-- B2S1 and the relative B2 output instantiated on an existing zero-critical state. -/
theorem empty_seed (S : MorseState D) (h : Crit S = ∅) : B2S1 D ∧ RelativeMorse23 D :=
  ⟨⟨S⟩,S,allowed_empty S h _,ordered_empty S h⟩

/-- The B2S2 operation is identity in its zero-critical case. -/
theorem empty_order (S : MorseState D) (h : Crit S = ∅) :
    ∃ T : MorseState D, Changes S T ∧ Ordered T ∧ Crit T = Crit S ∧
      (∀ x ∈ Crit T, Index T x = Index S x) :=
  ⟨S,changes_refl S,ordered_empty S h,rfl,fun _ _ => rfl⟩

/-- B2S3, B2S6 and B2S8 elimination conclusions all admit the unchanged state. -/
theorem empty_elimination (S : MorseState D) (h : Crit S = ∅) :
    Changes S S ∧ Allowed S {k | 1 ≤ k} ∧ Allowed S {k | 2 ≤ k} ∧ Allowed S {2,3} ∧
    countIndex S 3 = countIndex S 3 + countIndex S 1 := by
  refine ⟨changes_refl S,allowed_empty S h _,allowed_empty S h _,allowed_empty S h _,?_⟩
  simp [countIndex,h]

/-- There is no geometric cancellation input in the zero-critical case (B2S7). -/
theorem empty_no_pair (S : MorseState D) (h : Crit S = ∅) (C : NativePair S) : False := by
  have hc := C.pcrit
  rw [h] at hc
  exact hc

/-- Genuine trivial ambient-extension instance: the boundary circle is already
standard. This does not prove the generic disk or isotopy producer. -/
def standardAmbient (D : DiskInput E4)
    (hF : ∀ z : Circle, D.F z.val = (z.val,0)) : AmbientCircle D where
  H := fun _ => Diffeomorph.refl 𝓘(ℝ,E4) E4 ∞
  forward := by change ContMDiff _ _ ∞ (fun p : ℝ × E4 => p.2); exact contMDiff_snd
  inverse := by change ContMDiff _ _ ∞ (fun p : ℝ × E4 => p.2); exact contMDiff_snd
  initial := fun _ => rfl
  K := ∅
  compact := isCompact_empty
  support_in := empty_subset _
  fixed := fun _ _ _ => rfl
  chart := OpenPartialHomeomorph.refl E4
  chart_smooth := by change ContMDiffOn _ _ ∞ (fun x : E4 => x) univ; exact contMDiff_id.contMDiffOn
  inverse_smooth := by change ContMDiffOn _ _ ∞ (fun x : E4 => x) univ; exact contMDiff_id.contMDiffOn
  radius := 1
  positive := zero_lt_one
  circle_in := by intro z; trivial
  terminal := by intro z; simpa using (hF z).symm
end Poincare4D.B2S
