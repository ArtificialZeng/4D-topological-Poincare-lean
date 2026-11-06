import BoundedPlanarArcLiteral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Function Metric Topology
open scoped ContDiff

/-- Compactness supplies a single bending window for the entire closed source
interval. The target disk and both endpoints remain the caller's originals. -/
theorem original_ball_bending_window (R : ℝ) (p q : ℂ)
    (hp : p ∈ ball (0 : ℂ) R) (hq : q ∈ ball (0 : ℂ) R) :
    ∃ d : ℝ, 0 < d ∧ ∀ c ∈ Ioo (-d) d, ∀ t ∈ Icc (0 : ℝ) 1,
      WhitneyArcHints.arc p q c t ∈ ball (0 : ℂ) R := by
  let F : ℝ × ℝ → ℂ := fun z => WhitneyArcHints.arc p q z.1 z.2
  have hF : Continuous F := by
    unfold F WhitneyArcHints.arc WhitneyArcHints.coefficient
    fun_prop
  let O : Set (ℝ × ℝ) := F ⁻¹' ball (0 : ℂ) R
  have hO : IsOpen O := isOpen_ball.preimage hF
  have hZero : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨c,t⟩ ⟨hc,ht⟩
    have hc0 : c = 0 := mem_singleton_iff.mp hc
    subst c
    change WhitneyArcHints.arc p q 0 t ∈ ball (0 : ℂ) R
    have hseg := (convex_ball (0 : ℂ) R) hp hq
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1 : ℝ) t)
    convert hseg using 1
    simp only [WhitneyArcHints.arc, WhitneyArcHints.coefficient,
      zero_mul, Complex.ofReal_zero, add_zero, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  obtain ⟨W,V,hW,_,hW0,hVI,hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hZero
  obtain ⟨d,hd,hdW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (hW0 (mem_singleton 0)))
  refine ⟨d,hd,?_⟩
  intro c hc t ht
  have hcball : c ∈ ball (0 : ℝ) d := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hc
  change (c,t) ∈ O
  exact hWV ⟨hdW hcball, hVI ht⟩

/-- A regular finite-avoidance arc in the same original disk, including both
endpoints. Reuses the existing polynomial arc and its bad-parameter theorem. -/
theorem boundedPlanarArcTarget_holds : boundedPlanarArcTarget := by
  intro R _hR p q hp hq hpq B hB hpB hqB
  obtain ⟨d,hd,hwindow⟩ := original_ball_bending_window R p q hp hq
  obtain ⟨c,hc,hbad⟩ := (Ioo_infinite (show -d < d by linarith)).exists_notMem_finite
    (hB.image (WhitneyArcHints.badParameter p q))
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  refine ⟨WhitneyArcHints.arc p q c,
    WhitneyArcHints.arc_zero p q c, WhitneyArcHints.arc_one p q c,
    WhitneyArcHints.arc_injective hqp c,
    RegularSphereArcsTakeover.contDiff_arc p q c,
    (fun t => RegularSphereArcsTakeover.deriv_arc_ne_zero hpq c t), ?_⟩
  intro t ht
  refine ⟨hwindow c hc t ht, ?_⟩
  intro hhit
  by_cases ht0 : t = 0
  · exact hpB (by simpa [ht0] using hhit)
  by_cases ht1 : t = 1
  · exact hqB (by simpa [ht1] using hhit)
  apply hbad
  exact ⟨WhitneyArcHints.arc p q c t, hhit,
    (WhitneyArcHints.bend_eq_bad_of_hit hqp
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ rfl).symm⟩

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.original_ball_bending_window
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArcTarget_holds
