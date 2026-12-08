import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_75_VerticalGuardAudit4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Abstract lens obstruction: compact interior contacts may surround
an isolated hit, even when the hit and whole attaching boundary are clear.
This theorem does NOT assert realizability as an actual Sub2.4 guard contact. -/
theorem cdx24_abstract_lens_margin_blocks_all_guiding_arcs :
    ∃ G : Set (Euc 2),
      IsCompact G ∧ G ⊆ parabLensInt2D ∧ (0 : Euc 2) ∉ G ∧
      ∀ c : ℝ, ∃ τ ∈ Icc (0 : ℝ) 1,
        parabGuidingArcDiffeo 0 0 c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∈ G := by
  refine ⟨Metric.sphere 0 (1/4),isCompact_sphere _ _,?_,?_,?_⟩
  · intro p hp
    have hn : ‖p‖ = 1/4 := mem_sphere_zero_iff_norm.mp hp
    have h0 : |p 0| ≤ 1/4 := by
      simpa [Real.norm_eq_abs,hn] using PiLp.norm_apply_le p (0 : Fin 2)
    have h1 : |p 1| ≤ 1/4 := by
      simpa [Real.norm_eq_abs,hn] using PiLp.norm_apply_le p (1 : Fin 2)
    have hsq : (p 0)^2 ≤ (1/4 : ℝ)^2 := by nlinarith [sq_abs (p 0),abs_nonneg (p 0)]
    exact ⟨by linarith,by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h1).2]⟩
  · simp
  · intro c
    let β := fun τ : ℝ => parabGuidingArcDiffeo 0 0 c (WithLp.toLp 2 ![(0 : ℝ),τ])
    have hβ : Continuous β := (parabGuidingArcDiffeo_contDiff 0 0 c).continuous.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))
    have hβ1 : β 1 = 0 := by ext i; fin_cases i <;> simp [β,parabGuidingArcDiffeo]
    have hβ0 : β 0 = WithLp.toLp 2 ![c,c^2-1] := by
      ext i; fin_cases i <;> simp [β,parabGuidingArcDiffeo]
    have hn0 : (1/4 : ℝ) ≤ ‖β 0‖ := by
      have hsq : ‖β 0‖^2 = c^2 + (c^2-1)^2 := by
        rw [hβ0,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
        simp [Real.norm_eq_abs,sq_abs]
      nlinarith [sq_nonneg (c^2-1/2),norm_nonneg (β 0)]
    have hconn := (convex_Icc (0:ℝ) 1).isPreconnected.image (fun t => ‖β t‖) hβ.norm.continuousOn
    have hmem0 : (0 : ℝ) ∈ (fun t => ‖β t‖) '' Icc (0:ℝ) 1 :=
      ⟨1,⟨zero_le_one,le_rfl⟩,by change ‖β 1‖ = 0; rw [hβ1,norm_zero]⟩
    have hmem1 : ‖β 0‖ ∈ (fun t => ‖β t‖) '' Icc (0:ℝ) 1 :=
      ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
    obtain ⟨τ,hτ,he⟩ := hconn.Icc_subset hmem0 hmem1 ⟨by norm_num,hn0⟩
    exact ⟨τ,hτ,mem_sphere_zero_iff_norm.mpr he⟩

#print axioms cdx24_abstract_lens_margin_blocks_all_guiding_arcs
end Poincare4DModern.Core
