import I5XCollarGermEquivalent
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Baire.Lemmas

noncomputable section
set_option autoImplicit false

open Set Function Metric MeasureTheory Topology

namespace Poincare4D.H1.Handle.I5X

/-- A curve segment in a four-dimensional level coordinate chart can be
translated by an arbitrarily small amount to miss finitely many compact
smooth curve segments. The input curves are allowed to coincide. -/
theorem small_level_translation_avoids_finite_curves {k : ℕ} {S : Set ℝ} {T : Fin k → Set ℝ}
    (hS : IsCompact S) (hT : ∀ j, IsCompact (T j))
    {f : ℝ → (Fin 4 → ℝ)} {g : Fin k → ℝ → (Fin 4 → ℝ)}
    (hf : DifferentiableOn ℝ f S) (hg : ∀ j, DifferentiableOn ℝ (g j) (T j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin 4 → ℝ, ‖a‖ < ε ∧
      ∀ (j : Fin k), ∀ x ∈ S, ∀ y ∈ T j, f x + a ≠ g j y := by
  let Δ (j : Fin k) (z : ℝ × ℝ) := g j z.2 - f z.1
  let A (j : Fin k) := Δ j '' (S ×ˢ T j)
  have hDiff (j : Fin k) : DifferentiableOn ℝ (Δ j) (S ×ˢ T j) :=
    ((hg j).comp differentiableOn_snd (fun _ hz => hz.2)).sub
      (hf.comp differentiableOn_fst (fun _ hz => hz.1))
  have hOpen (j : Fin k) : IsOpen (A j)ᶜ :=
    ((hS.prod (hT j)).image_of_continuousOn (hDiff j).continuousOn).isClosed.isOpen_compl
  have hDense (j : Fin k) : Dense (A j)ᶜ := by
    apply (hDiff j).dense_compl_image_of_dimH_lt_finrank
    have h := dimH_mono (subset_univ (S ×ˢ T j))
    rw [Real.dimH_univ_eq_finrank] at h
    have hn : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
      simp [Module.finrank_prod]
    exact h.trans_lt (by exact_mod_cast hn)
  have hAll : Dense (⋂ j, (A j)ᶜ) := dense_iInter_of_isOpen hOpen hDense
  obtain ⟨a,ha,hA⟩ := hAll.inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0,mem_ball_self hε⟩
  refine ⟨a,mem_ball_zero_iff.mp ha,?_⟩
  intro j x hx y hy he
  apply mem_iInter.mp hA j
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  change g j y - f x = a
  rw [← he]
  abel

/-- Two coincident nonempty obstacle segments can both be avoided. -/
theorem small_level_translation_avoids_coincident_segments {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin 4 → ℝ, ‖a‖ < ε ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      x • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) + a ≠
        y • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) := by
  let f (x : ℝ) : Fin 4 → ℝ := x • (Pi.single 0 (1 : ℝ))
  have hf : DifferentiableOn ℝ f (Icc 0 1) :=
    ((differentiable_id : Differentiable ℝ (id : ℝ → ℝ)).smul_const
      (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)).differentiableOn
  obtain ⟨a,ha,havoids⟩ := small_level_translation_avoids_finite_curves
    (k := 2) (T := fun _ => Icc 0 1) isCompact_Icc (fun _ => isCompact_Icc)
    (f := f) (g := fun _ => f) hf (fun _ => hf) hε
  exact ⟨a,ha,havoids 0⟩

end Poincare4D.H1.Handle.I5X
