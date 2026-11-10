import HoleCAlternatives
import RelLevelPair

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus levelSet levelTube)

/-- The six geometric obligations used to apply the level criterion to a C factor map. -/
def HoleCLevelCriterion {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm]
    (a : Xc → Xm) (C : Set Xc) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient Xc) (s : ℝ), 0 < s ∧
    (∀ m, solidTorus 1 ⊆ (φ m).source) ∧
    (Pairwise fun m m' => Disjoint (φ m '' solidTorus 1) (φ m' '' solidTorus 1)) ∧
    (∀ m, Disjoint (φ m '' solidTorus 1) (frontier C)) ∧
    (∀ m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1, p.1 = q.1 → p.2.2 = q.2.2 →
      |p.2.1 - q.2.1| ≤ 2 * s → dist (φ m p) (φ m q) < ε) ∧
    (∀ m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1, |p.2.1 - q.2.1| ≤ s →
      dist (a (φ m p)) (a (φ m q)) < ε) ∧
    ∀ y : Xm, (a ⁻¹' {y}).Nontrivial →
      (∃ m, ∃ t : ℝ, |t| ≤ 1 / 2 ∧ a ⁻¹' {y} ⊆ φ m '' levelSet (levelTube (1 / 64)) t) ∨
      (∃ m, ∃ S : Set Ambient, S ⊆ solidTorus 1 ∧ a ⁻¹' {y} ⊆ φ m '' S ∧
        ∀ p ∈ solidTorus 1, ∀ p' ∈ solidTorus 1, (∃ z ∈ S, |p.2.1 - z.2.1| ≤ s) →
          (∃ z ∈ S, |p'.2.1 - z.2.1| ≤ s) → dist (φ m p) (φ m p') < ε) ∨
      ((∀ m, Disjoint (a ⁻¹' {y}) (φ m '' solidTorus 1)) ∧
        ∀ x ∈ a ⁻¹' {y}, ∀ x' ∈ a ⁻¹' {y}, dist x x' < ε)

/-- The factor map gives the required homeomorphism of pairs once its six chart obligations are supplied.
The unconditional assembly is `idealHoleC_holds` below. -/
theorem holeC_pair_of_levelCriterion
    {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {lam₁ : ℝ}
    {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm]
    (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc)
    (qm : ↥coreK → Xm) (hqm : IsHoleModQuotient P θ e p lam₁ qm)
    (a : Xc → Xm) (ha : Continuous a) (hsurj : Function.Surjective a)
    (haq : ∀ x, a (qc x) = qm x)
    (hcharts : HoleCLevelCriterion a (qc '' holeSet e p)) :
    ∃ a' : Xc ≃ₜ Xm, a' '' (qc '' holeSet e p) = qm '' holeSet e p := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  letI : CompactSpace Xc := ⟨by rw [← hqc.2.1.range_eq]; exact isCompact_range hqc.1⟩
  letI : CompactSpace Xm := ⟨by rw [← hqm.2.1.range_eq]; exact isCompact_range hqm.1⟩
  obtain ⟨a', -, -, hpairs⟩ := Poincare4D.RelLevelStages.relLevelPair_holds ha hsurj
    (frontier (qc '' holeSet e p)) (qc '' holeSet e p) (isClosed_holeCImage qc hqc) (Subset.refl _)
    hcharts 1 (by norm_num)
  refine ⟨a', hpairs.trans ?_⟩
  rw [← image_comp]
  congr 1
  funext x
  exact haq x

/-- All six level-criterion hypotheses for the fixed quotient factor. -/
theorem holeC_levelCriterion
    {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
    {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {lam₁ : ℝ}
    {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
    (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < DS045CantorGapIntervals.rightEndpoint e - DS045CantorGapIntervals.leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e)
    (hqc : IsHoleCQuotient P θ e p qc) (hqm : IsHoleModQuotient P θ e p lam₁ qm)
    (B : HoleCBase P θ e p lam₁ qc qm) : HoleCLevelCriterion B.a (qc '' holeSet e p) := by
  intro tol htol
  obtain ⟨D⟩ := exists_holeCData hP hne hF hp hqc hqm B htol
  let E := D.finEquiv hP hp
  refine ⟨Nat.card D.Idx,fun i => D.chart (E i),D.s,D.s_pos,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => D.chart_source hP hp (E i)
  · intro i j hij
    exact D.chart_disjoint hP hp hqc (fun hh => hij (E.injective hh))
  · exact fun i => D.chart_frontier_disjoint hP hne hρ hF hp hqc (E i)
  · intro i q hq q' hq' ha hw ht
    exact D.vertical hP hp (E i) hq hq' ha hw ht
  · intro i q hq q' hq' ht
    exact D.slab hP hp (E i) hq hq' ht
  · intro y hy
    rcases D.fibre_alternatives hP hne hF hp hqc hqm hy with h | h | h
    · obtain ⟨i,t,ht,hcover⟩ := h
      left
      refine ⟨E.symm i,t,ht,?_⟩
      simpa only [Equiv.apply_symm_apply] using hcover
    · obtain ⟨i,S,hS,hcover,hsmall⟩ := h
      right; left
      refine ⟨E.symm i,S,hS,?_,?_⟩
      · simpa only [Equiv.apply_symm_apply] using hcover
      · simpa only [Equiv.apply_symm_apply] using hsmall
    · exact Or.inr (Or.inr ⟨fun i => h.1 (E i),h.2⟩)

/-- **(C′)**: the given C and model quotients are homeomorphic as pairs with their hole images. -/
theorem idealHoleC_holds : idealHoleCTarget := by
  intro P hP hne ρ ε κ W θ hρ hF e p hp
  obtain ⟨L₀,hL₀,hB⟩ := exists_holeCBase hP hne hρ hF hp
  refine ⟨L₀,hL₀,?_⟩
  intro lam₁ h1 hlt Xc _ qc hqc Xm _ qm hqm
  obtain ⟨B⟩ := hB lam₁ h1 hlt qc qm hqc hqm
  exact holeC_pair_of_levelCriterion qc hqc qm hqm B.a B.a_cont B.a_surj B.aq
    (holeC_levelCriterion hP hne hρ hF hp hqc hqm B)

end Poincare4D.IdealDesign
