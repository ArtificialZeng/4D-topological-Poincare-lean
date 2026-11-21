import GPLRegular
import DifferentialGeometry.Analysis.Calculus.Sard

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric MeasureTheory
open scoped ContDiff ENNReal

namespace Poincare4D.H1.Handle.I3C

abbrev FiveSpace := EuclideanSpace ℝ (Fin 5)
abbrev TripleParameter := FiveSpace × FiveSpace × FiveSpace
private abbrev parameterHaar : Measure TripleParameter := (Module.finBasis ℝ TripleParameter).addHaar

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [SecondCountableTopology A]

private def solvedParameter
    (a b c : A → ℝ) (q : A → FiveSpace) (x : A × FiveSpace × FiveSpace) : TripleParameter :=
  ((a x.1)⁻¹ • (q x.1 - b x.1 • x.2.1 - c x.1 • x.2.2),x.2.1,x.2.2)

private theorem solvedParameter_smooth
    {a b c : A → ℝ} {q : A → FiveSpace}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
    (hq : ContDiff ℝ 1 q) :
    ContDiffOn ℝ 1 (solvedParameter a b c q) {x | a x.1 ≠ 0} := by
  have hainv : ContDiffOn ℝ 1 (fun x : A × FiveSpace × FiveSpace => (a x.1)⁻¹)
      {x | a x.1 ≠ 0} :=
    (ha.comp contDiff_fst).contDiffOn.inv (fun _ hx => hx)
  exact (hainv.smul
    (((hq.comp contDiff_fst).contDiffOn.sub
      ((hb.comp contDiff_fst).contDiffOn.smul (contDiff_fst.comp contDiff_snd).contDiffOn)).sub
      ((hc.comp contDiff_fst).contDiffOn.smul (contDiff_snd.comp contDiff_snd).contDiffOn))).prodMk
    (contDiff_snd.contDiffOn)

private theorem null_of_solvedParameter
    {a b c : A → ℝ} {q : A → FiveSpace}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
    (hq : ContDiff ℝ 1 q) (hA : Module.finrank ℝ A < 5)
    (σ : TripleParameter → TripleParameter) (hσ : ContDiff ℝ 1 σ) :
    parameterHaar ((σ ∘ solvedParameter a b c q) '' {x | a x.1 ≠ 0}) = 0 := by
  apply ContDiffOn.addHaar_image_eq_zero_of_finrank_lt parameterHaar
  · exact isOpen_ne_fun (ha.continuous.comp continuous_fst) continuous_const
  · exact hσ.comp_contDiffOn (solvedParameter_smooth ha hb hc hq)
  · simpa [Module.finrank_prod] using Nat.add_lt_add_right hA 10

private theorem solvedParameter_exact {a b c : A → ℝ} {q : A → FiveSpace}
    (x : A) (p : TripleParameter) (ha : a x ≠ 0)
    (h : a x • p.1 + b x • p.2.1 + c x • p.2.2 = q x) :
    solvedParameter a b c q (x,p.2.1,p.2.2) = p := by
  have h₀ : q x - b x • p.2.1 - c x • p.2.2 = a x • p.1 := by
    rw [← h]
    abel
  apply Prod.ext
  · change (a x)⁻¹ • (q x - b x • p.2.1 - c x • p.2.2) = p.1
    rw [h₀, smul_smul, inv_mul_cancel₀ ha, one_smul]
  · rfl

/-- One nonzero scalar coefficient eliminates five coordinates of a bad
parameter. The source of the elimination has dimension strictly below fifteen. -/
theorem null_linear_bad_parameters
    {a b c : A → ℝ} {q : A → FiveSpace}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
    (hq : ContDiff ℝ 1 q) (hA : Module.finrank ℝ A < 5) :
    parameterHaar {p : TripleParameter | ∃ x : A, (a x ≠ 0 ∨ b x ≠ 0 ∨ c x ≠ 0) ∧
      a x • p.1 + b x • p.2.1 + c x • p.2.2 = q x} = 0 := by
  let σ (p : TripleParameter) : TripleParameter := (p.2.1,p.1,p.2.2)
  let τ (p : TripleParameter) : TripleParameter := (p.2.2,p.2.1,p.1)
  let S₁ := (id ∘ solvedParameter a b c q) '' {x | a x.1 ≠ 0}
  let S₂ := (σ ∘ solvedParameter b a c q) '' {x | b x.1 ≠ 0}
  let S₃ := (τ ∘ solvedParameter c b a q) '' {x | c x.1 ≠ 0}
  have h₁ : parameterHaar S₁ = 0 := null_of_solvedParameter ha hb hc hq hA id contDiff_id
  have h₂ : parameterHaar S₂ = 0 := null_of_solvedParameter hb ha hc hq hA σ (by
    change ContDiff ℝ 1 (fun p : TripleParameter => (p.2.1,p.1,p.2.2))
    fun_prop)
  have h₃ : parameterHaar S₃ = 0 := null_of_solvedParameter hc hb ha hq hA τ (by
    change ContDiff ℝ 1 (fun p : TripleParameter => (p.2.2,p.2.1,p.1))
    fun_prop)
  apply measure_mono_null (t := S₁ ∪ S₂ ∪ S₃) _ (measure_union_null (measure_union_null h₁ h₂) h₃)
  rintro p ⟨x, hx, h⟩
  rcases hx with hxa | hxb | hxc
  · exact Or.inl (Or.inl ⟨(x,p.2.1,p.2.2),hxa,solvedParameter_exact x p hxa h⟩)
  · let p' := σ p
    have hp' : b x • p'.1 + a x • p'.2.1 + c x • p'.2.2 = q x := by
      change b x • p.2.1 + a x • p.1 + c x • p.2.2 = q x
      rw [add_comm (b x • p.2.1), h]
    refine Or.inl (Or.inr ⟨(x,p'.2.1,p'.2.2),hxb,?_⟩)
    exact (congrArg σ (solvedParameter_exact x p' hxb hp')).trans rfl
  · let p' := τ p
    have hp' : c x • p'.1 + b x • p'.2.1 + a x • p'.2.2 = q x := by
      change c x • p.2.2 + b x • p.2.1 + a x • p.1 = q x
      rw [← h]
      abel
    refine Or.inr ⟨(x,p'.2.1,p'.2.2),hxc,?_⟩
    exact (congrArg τ (solvedParameter_exact x p' hxc hp')).trans rfl

/-- Avoid every bad parameter in a finite or countable collection, with one
arbitrarily small triple. This is the dimension-drop chart step in dimension 5. -/
theorem exists_small_good_triple {ι : Type} [Countable ι]
    (a b c : ι → A → ℝ) (q : ι → A → FiveSpace)
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (hq : ∀ i, ContDiff ℝ 1 (q i))
    (hA : Module.finrank ℝ A < 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TripleParameter, ‖p‖ < ε ∧
      ∀ i x, a i x ≠ 0 ∨ b i x ≠ 0 ∨ c i x ≠ 0 →
        a i x • p.1 + b i x • p.2.1 + c i x • p.2.2 ≠ q i x := by
  let bad (i : ι) : Set TripleParameter := {p | ∃ x,
    (a i x ≠ 0 ∨ b i x ≠ 0 ∨ c i x ≠ 0) ∧ a i x • p.1 + b i x • p.2.1 + c i x • p.2.2 = q i x}
  have hn : parameterHaar (⋃ i, bad i) = 0 :=
    measure_iUnion_null (fun i => null_linear_bad_parameters (ha i) (hb i) (hc i) (hq i) hA)
  have he : ∃ p : TripleParameter, p ∈ ball 0 ε ∧ p ∉ ⋃ i, bad i := by
    by_contra h
    have hsub : ball (0 : TripleParameter) ε ⊆ ⋃ i, bad i := by
      intro p hp
      by_contra hnp
      exact h ⟨p,hp,hnp⟩
    have hz := measure_mono_null hsub hn
    exact (ne_of_gt (isOpen_ball.measure_pos parameterHaar ⟨0,mem_ball_self hε⟩)) hz
  obtain ⟨p,hp,hgood⟩ := he
  refine ⟨p,mem_ball_zero_iff.mp hp,fun i x hx h => hgood ?_⟩
  exact mem_iUnion.mpr ⟨i,x,hx,h⟩

end
end Poincare4D.H1.Handle.I3C
