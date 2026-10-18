import WhitneySelfPosition
import CompactSelfIntersections
import RelativeSelfSeparation

/-! Relative finite self-position on an actual compact source. This is used
before the half-disk parameter map introduces the protected corner points.
The background and final maps are globally smooth. No convexity of the
compact source and no finite exceptional set are supplied as input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Poincare4D.CoreReembedding.CompactWhitneySelfPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition WhitneySelfPosition
open scoped ContDiff

/-- Uniform derivative control on the whole plane preserves immersion on an
arbitrary compact source and gives a uniform separation radius for every
distinct coincident source pair. A compact regular buffer is constructed from
openness of injectivity of the derivative; the compact source need not be convex. -/
theorem exists_uniform_self_separation
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ 1 δ)
    {S : Set ℂ} (hS : IsCompact S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z)) :
    ∃ η > 0, ∃ r > 0, ∀ g : ℂ → Ambient, ContDiff ℝ 1 g →
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < η) →
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x = g y → r ≤ dist x y := by
  have hD : Continuous (fderiv ℝ δ) := hδ.continuous_fderiv one_ne_zero
  let O : Set ℂ := {z | Function.Injective (fderiv ℝ δ z)}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hD
  obtain ⟨a, ha, hbuffer⟩ := hS.exists_cthickening_subset_open hO himm
  let B : Set ℂ := cthickening a S
  have hB : IsCompact B := hS.cthickening
  have hSB : S ⊆ interior B :=
    (self_subset_thickening ha S).trans (thickening_subset_interior_cthickening a S)
  obtain ⟨η₀, hη₀, himmstable⟩ :=
    hS.exists_pos_forall_injective_of_norm_sub_lt hD.continuousOn himm
  obtain ⟨η₁, hη₁, r, hr, hsep⟩ :=
    hS.exists_pos_self_separation_of_eqOn_protected hB isOpen_empty
      (fun z hz => Or.inr (hSB hz))
      (by intro z hz; exact False.elim hz.2)
      hD.continuousOn (fun z hz => hbuffer hz)
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, r, hr, ?_⟩
  intro g hg hclose
  refine ⟨himmstable (fderiv ℝ g) (fun z _ =>
    (hclose z).trans_le (min_le_left _ _)), ?_⟩
  exact hsep g (by intro z hz; exact False.elim hz.2)
    (fun z _ => hg.differentiable one_ne_zero z)
    (fun z _ => (hclose z).trans_le (min_le_right _ _))

/-- The finite self-position producer for a compact source, including all
non-unique fibres on that source. Only fully protected pairs are required to
be initially transverse; the actual perturbation, support and exceptional set
are constructed. The support is compactly contained in the allowed open set. -/
theorem exists_relative_finite_self_position
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S W : Set ℂ} (hS : IsCompact S) (hW : IsOpen W) (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hprotected : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      p.1 ∉ W → p.2 ∉ W → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        ∀ z ∈ S \ E, ∀ w ∈ S, g w = g z → w = z) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η, hη, r, hr, hstable⟩ :=
    exists_uniform_self_separation δ (hδ.of_le (by simp)) hS himm
  let T : Set Ambient := (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hT : IsCompact T := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hne : ∀ p ∈ T, p.1 ≠ p.2 := by
    intro p hp he
    have hpr : r ≤ dist p.1 p.2 := hp.2
    rw [he, dist_self] at hpr
    exact hr.not_ge hpr
  obtain ⟨g, hg, hgimm, hgsmall, hgD, hgtrans, C, hC, hCW, hgfixed⟩ :=
    exists_relative_self_position_on_compact_pairs δ hδ hW hWS himm hT hne
      (fun p hp => hprotected p hp.1.1 hp.1.2 (hne p hp)) (lt_min hε hη)
  have hsep := (hstable g (hg.of_le (by simp))
    (fun z => (hgD z).trans_le (min_le_right _ _))).2
  have hfull : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      g p.1 = g p.2 → Function.Bijective (fderiv ℝ (difference g g) p) := by
    intro p hp₁ hp₂ hpne he
    exact hgtrans p ⟨⟨hp₁, hp₂⟩, hsep p.1 hp₁ p.2 hp₂ hpne he⟩ he
  refine ⟨g, hg, hgimm, fun z => (hgsmall z).trans_le (min_le_left _ _),
    fun z => (hgD z).trans_le (min_le_left _ _), hfull, ?_, C, hC, hCW, hgfixed⟩
  exact hS.exists_finite_exceptionalSet_of_injective_fderiv_difference
    (hg.of_le (by simp)) hgimm (fun p hp₁ hp₂ hne he => (hfull p hp₁ hp₂ hne he).1)

end Poincare4D.CoreReembedding.CompactWhitneySelfPosition
