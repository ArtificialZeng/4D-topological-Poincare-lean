import I5XCollarLocalAvoidance

noncomputable section
set_option autoImplicit false

open Set Function Filter Metric MeasureTheory Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

/-- The four free coordinates in a scalar level chart. -/
def levelCoords (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))

/-- A translation supported in the hyperplane on which the scalar is fixed. -/
def levelTranslation (i : Fin 5) : (Fin 4 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.insertNth i 0 (fun j => (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ)))

@[simp] theorem levelTranslation_scalar (i : Fin 5) (p : Fin 4 → ℝ) :
    levelTranslation i p i = 0 := by
  change (Fin.insertNth (α := fun _ : Fin 5 => (Fin 4 → ℝ) →L[ℝ] ℝ) i 0
    (fun j => ContinuousLinearMap.proj j) i) p = 0
  rw [Fin.insertNth_apply_same]
  rfl

@[simp] theorem levelCoords_levelTranslation (i : Fin 5) (p : Fin 4 → ℝ) :
    levelCoords i (levelTranslation i p) = p := by
  funext j
  change (Fin.insertNth (α := fun _ : Fin 5 => (Fin 4 → ℝ) →L[ℝ] ℝ) i 0
    (fun j => ContinuousLinearMap.proj j) (i.succAbove j)) p = p j
  rw [Fin.insertNth_apply_succAbove]
  rfl

/-- The bad translations against finitely many smooth arc reads have
Hausdorff dimension at most two. The parameter may lie in any neighborhood
of zero, which allows compact protection conditions to be imposed first. -/
theorem choose_level_translation_avoiding {k : ℕ} {S : Set ℝ} {T : Fin k → Set ℝ}
    {f : ℝ → (Fin 4 → ℝ)} {g : Fin k → ℝ → (Fin 4 → ℝ)}
    (hf : DifferentiableOn ℝ f S) (hg : ∀ j, DifferentiableOn ℝ (g j) (T j))
    {V : Set (Fin 4 → ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ a ∈ V, ∀ (j : Fin k), ∀ x ∈ S, ∀ y ∈ T j, f x + a ≠ g j y := by
  let Δ (j : Fin k) (z : ℝ × ℝ) := g j z.2 - f z.1
  let E (j : Fin k) := Δ j '' (S ×ˢ T j)
  have hDiff (j : Fin k) : DifferentiableOn ℝ (Δ j) (S ×ˢ T j) :=
    ((hg j).comp differentiableOn_snd (fun _ hz => hz.2)).sub
      (hf.comp differentiableOn_fst (fun _ hz => hz.1))
  have hBound (j : Fin k) : dimH (E j) ≤ 2 := by
    refine (hDiff j).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank]
    norm_num [Module.finrank_prod]
  have hdim : dimH (⋃ j, E j) ≤ 2 := by
    rw [dimH_iUnion]
    exact iSup_le hBound
  have hDense : Dense (⋃ j, E j)ᶜ := dense_compl_of_dimH_lt_finrank
    (hdim.trans_lt (by norm_num))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨a,ha,hU⟩ := hDense.inter_open_nonempty (ball 0 δ) isOpen_ball ⟨0,mem_ball_self hδ⟩
  refine ⟨a,hsub ha,?_⟩
  intro j x hx y hy he
  apply hU
  apply mem_iUnion.mpr
  refine ⟨j,(x,y),⟨hx,hy⟩,?_⟩
  change g j y - f x = a
  rw [← he]
  abel

end Poincare4D.H1.Handle.I5X
