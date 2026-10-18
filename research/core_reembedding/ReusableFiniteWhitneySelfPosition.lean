import WhitneySelfPosition
import CompactSelfIntersections
import Applications

/-! This actual four-dimensional consumer uses the new Mathlib-only generic
foundations for uniform immersion separation and finite exceptional fibres.
The relative self-transverse perturbation is constructed by WhitneySelfPosition.
No finite exceptional set or already generic final map is supplied as input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.ReusableFiniteWhitneySelfPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition WhitneySelfPosition
open scoped ContDiff

/-- Arbitrarily small relative self-position on the entire compact disk,
including a genuinely finite set of all non-unique source fibres. Only the
fully protected pairs must initially be transverse. -/
theorem exists_relative_finite_self_position
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ) (R : ℝ)
    {W : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ closedBall (0 : ℂ) R)
    (himm : ∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ δ z))
    (hprotected : ∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
      p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → p.1 ∉ W → p.2 ∉ W →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
        p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ closedBall (0 : ℂ) R ∧
        ∀ z ∈ closedBall (0 : ℂ) R \ E, ∀ w ∈ closedBall (0 : ℂ) R,
          g w = g z → w = z) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η,hη,r,hr,hstable⟩ :=
    FoundationApplications.exists_uniform_self_separation δ (hδ.of_le (by simp)) R himm
  let S := closedBall (0 : ℂ) R
  let T : Set Ambient := (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hT : IsCompact T := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hne : ∀ p ∈ T, p.1 ≠ p.2 := by
    intro p hp he
    have hpr : r ≤ dist p.1 p.2 := hp.2
    rw [he,dist_self] at hpr
    exact hr.not_ge hpr
  obtain ⟨g,hg,hgimm,hgsmall,hgD,hgtrans,C,hC,hCW,hgfixed⟩ :=
    exists_relative_self_position_on_compact_pairs δ hδ hW hWS himm hT hne
      (fun p hp => hprotected p hp.1.1 hp.1.2 (hne p hp)) (lt_min hε hη)
  have hsep := (hstable g (hg.of_le (by simp)) (fun z _ => (hgD z).trans_le (min_le_right _ _))).2
  have hfull : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      g p.1 = g p.2 → Function.Bijective (fderiv ℝ (difference g g) p) := by
    intro p hp₁ hp₂ hpne he
    exact hgtrans p ⟨⟨hp₁,hp₂⟩,hsep p.1 hp₁ p.2 hp₂ hpne he⟩ he
  refine ⟨g,hg,hgimm,fun z => (hgsmall z).trans_le (min_le_left _ _),
    fun z => (hgD z).trans_le (min_le_left _ _),hfull,?_,C,hC,hCW,hgfixed⟩
  exact (isCompact_closedBall (0 : ℂ) R)
    |>.exists_finite_exceptionalSet_of_injective_fderiv_difference (hg.of_le (by simp))
      hgimm (fun p hp₁ hp₂ hne he => (hfull p hp₁ hp₂ hne he).1)

end Poincare4D.CoreReembedding.ReusableFiniteWhitneySelfPosition
