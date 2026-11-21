import I3CChartJet
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory Topology
open scoped MeasureTheory ContDiff

namespace Poincare4D.H1.Handle.DGP
open I3C

private abbrev A := ℂ × ℂ
private abbrev μ : Measure TripleParameter :=
  μH[(Module.finrank ℝ TripleParameter : ℝ)]

private def solve (a b c : A → ℝ) (q : A → FiveSpace) (x : A × FiveSpace × FiveSpace) :
    TripleParameter :=
  ((a x.1)⁻¹ • (q x.1 - b x.1 • x.2.1 - c x.1 • x.2.2),x.2.1,x.2.2)

private theorem solve_differentiableOn {T : Set A} {a b c : A → ℝ} {q : A → FiveSpace}
    (ha : DifferentiableOn ℝ a T) (hb : DifferentiableOn ℝ b T)
    (hc : DifferentiableOn ℝ c T) (hq : DifferentiableOn ℝ q T) :
    DifferentiableOn ℝ (solve a b c q) {x | x.1 ∈ T ∧ a x.1 ≠ 0} := by
  let S : Set (A × FiveSpace × FiveSpace) := {x | x.1 ∈ T ∧ a x.1 ≠ 0}
  have hS : MapsTo (Prod.fst : A × FiveSpace × FiveSpace → A) S T := fun _ hx => hx.1
  have hInv : DifferentiableOn ℝ (fun x : A × FiveSpace × FiveSpace => (a x.1)⁻¹) S :=
    (ha.comp differentiableOn_fst hS).inv (fun _ hx => hx.2)
  exact (hInv.smul
    (((hq.comp differentiableOn_fst hS).sub
      ((hb.comp differentiableOn_fst hS).smul (differentiableOn_fst.comp differentiableOn_snd
        (mapsTo_univ _ _)))).sub
      ((hc.comp differentiableOn_fst hS).smul (differentiableOn_snd.comp differentiableOn_snd
        (mapsTo_univ _ _))))).prodMk differentiableOn_snd

private theorem solve_exact {a b c : A → ℝ} {q : A → FiveSpace}
    (x : A) (p : TripleParameter) (ha : a x ≠ 0)
    (h : a x • p.1 + b x • p.2.1 + c x • p.2.2 = q x) :
    solve a b c q (x,p.2.1,p.2.2) = p := by
  have h₀ : q x - b x • p.2.1 - c x • p.2.2 = a x • p.1 := by rw [← h]; abel
  apply Prod.ext
  · change (a x)⁻¹ • (q x - b x • p.2.1 - c x • p.2.2) = p.1
    rw [h₀,smul_smul,inv_mul_cancel₀ ha,one_smul]
  · rfl

private theorem null_solve {T : Set A} {a b c : A → ℝ} {q : A → FiveSpace}
    (ha : DifferentiableOn ℝ a T) (hb : DifferentiableOn ℝ b T)
    (hc : DifferentiableOn ℝ c T) (hq : DifferentiableOn ℝ q T)
    (σ : TripleParameter → TripleParameter) (hσ : Differentiable ℝ σ) :
    μ ((σ ∘ solve a b c q) '' {x | x.1 ∈ T ∧ a x.1 ≠ 0}) = 0 := by
  have hd := hσ.comp_differentiableOn (solve_differentiableOn ha hb hc hq)
  apply hd.hausdorffMeasure_image_eq_zero (by positivity)
  have hz : (μH[(Module.finrank ℝ TripleParameter : ℝ)] :
      Measure (A × FiveSpace × FiveSpace)) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by norm_num [Module.finrank_prod,A,TripleParameter,FiveSpace])
  rw [hz] <;> rfl

theorem null_linear_bad_parameters_on {T : Set A} {a b c : A → ℝ} {q : A → FiveSpace}
    (ha : DifferentiableOn ℝ a T) (hb : DifferentiableOn ℝ b T)
    (hc : DifferentiableOn ℝ c T) (hq : DifferentiableOn ℝ q T) :
    μ {p : TripleParameter | ∃ x ∈ T, (a x ≠ 0 ∨ b x ≠ 0 ∨ c x ≠ 0) ∧
      a x • p.1 + b x • p.2.1 + c x • p.2.2 = q x} = 0 := by
  let σ (p : TripleParameter) : TripleParameter := (p.2.1,p.1,p.2.2)
  let τ (p : TripleParameter) : TripleParameter := (p.2.2,p.2.1,p.1)
  let S₁ := (id ∘ solve a b c q) '' {x | x.1 ∈ T ∧ a x.1 ≠ 0}
  let S₂ := (σ ∘ solve b a c q) '' {x | x.1 ∈ T ∧ b x.1 ≠ 0}
  let S₃ := (τ ∘ solve c b a q) '' {x | x.1 ∈ T ∧ c x.1 ≠ 0}
  have h₁ : μ S₁ = 0 := null_solve ha hb hc hq id differentiable_id
  have h₂ : μ S₂ = 0 := null_solve hb ha hc hq σ (by unfold σ; fun_prop)
  have h₃ : μ S₃ = 0 := null_solve hc hb ha hq τ (by unfold τ; fun_prop)
  apply measure_mono_null (t := S₁ ∪ S₂ ∪ S₃) _ (measure_union_null (measure_union_null h₁ h₂) h₃)
  rintro p ⟨x,hx,hN,h⟩
  rcases hN with hxa | hxb | hxc
  · exact Or.inl (Or.inl ⟨(x,p.2.1,p.2.2),⟨hx,hxa⟩,solve_exact x p hxa h⟩)
  · let p' := σ p
    have hp' : b x • p'.1 + a x • p'.2.1 + c x • p'.2.2 = q x := by
      change b x • p.2.1 + a x • p.1 + c x • p.2.2 = q x
      rw [add_comm (b x • p.2.1),h]
    exact Or.inl (Or.inr ⟨(x,p'.2.1,p'.2.2),⟨hx,hxb⟩,
      (congrArg σ (solve_exact x p' hxb hp')).trans rfl⟩)
  · let p' := τ p
    have hp' : c x • p'.1 + b x • p'.2.1 + a x • p'.2.2 = q x := by
      change c x • p.2.2 + b x • p.2.1 + a x • p.1 = q x
      rw [← h]; abel
    exact Or.inr ⟨(x,p'.2.1,p'.2.2),⟨hx,hxc⟩,
      (congrArg τ (solve_exact x p' hxc hp')).trans rfl⟩

theorem exists_small_good_triple_on {ι : Type} [Countable ι] (T : ι → Set A)
    (a b c : ι → A → ℝ) (q : ι → A → FiveSpace)
    (ha : ∀ i, DifferentiableOn ℝ (a i) (T i)) (hb : ∀ i, DifferentiableOn ℝ (b i) (T i))
    (hc : ∀ i, DifferentiableOn ℝ (c i) (T i)) (hq : ∀ i, DifferentiableOn ℝ (q i) (T i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TripleParameter, ‖p‖ < ε ∧
      ∀ i x, x ∈ T i → a i x ≠ 0 ∨ b i x ≠ 0 ∨ c i x ≠ 0 →
        a i x • p.1 + b i x • p.2.1 + c i x • p.2.2 ≠ q i x := by
  let bad (i : ι) : Set TripleParameter := {p | ∃ x ∈ T i,
    (a i x ≠ 0 ∨ b i x ≠ 0 ∨ c i x ≠ 0) ∧ a i x • p.1 + b i x • p.2.1 + c i x • p.2.2 = q i x}
  have hn : μ (⋃ i, bad i) = 0 :=
    measure_iUnion_null (fun i => null_linear_bad_parameters_on (ha i) (hb i) (hc i) (hq i))
  have he : ∃ p : TripleParameter, p ∈ ball 0 ε ∧ p ∉ ⋃ i, bad i := by
    by_contra! h
    have hz := measure_mono_null (s := ball (0 : TripleParameter) ε) h hn
    exact ((isOpen_ball.measure_pos μ ⟨0,mem_ball_self hε⟩).ne') hz
  obtain ⟨p,hp,hNot⟩ := he
  exact ⟨p,mem_ball_zero_iff.mp hp,fun i x hx hs heq =>
    hNot (mem_iUnion.mpr ⟨i,x,hx,hs,heq⟩)⟩

end Poincare4D.H1.Handle.DGP
