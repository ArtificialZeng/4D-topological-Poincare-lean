import RelativeBing

/-!
# Facts 7.1 and 7.2 with relative control

Freedman 1982, §7, pp. 421–422 (Facts 7.1, 7.2) and §8 (Stages 1–4, Addenda C/E): the three-stage
factoring `α = α₃ ∘ α₂ ∘ α₁` is combined with relative control ("the approximations may be taken to be the
identity on …", Corollary 7.1). In the compact constant-`ε` setting with the agreement form of relative
control (`NearHomeomorphismRel`, CL-003-RELATIVE) the two Facts keep the control:

* composition (Fact 7.1): if `f` is approximable rel `A` and `g` rel `f '' A`, then `g ∘ f` is approximable
  rel `A`;
* Fact 7.2: if `p` and `q = r ∘ p` are approximable rel `A`, then `r` is approximable rel `p '' A`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- **Fact 7.1 with relative control (compact `Y`).** -/
theorem NearHomeomorphismRel.comp [CompactSpace Y] {f : X → Y} {g : Y → Z} {A : Set X}
    (hg : NearHomeomorphismRel g (f '' A)) (hf : NearHomeomorphismRel f A) :
    NearHomeomorphismRel (g ∘ f) A := by
  intro ε hε
  obtain ⟨e, he, heA⟩ := hg (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (ε / 2) (by positivity)
  obtain ⟨e', he', he'A⟩ := hf δ hδ
  refine ⟨e'.trans e, fun x => ?_, fun x hx => ?_⟩
  · show dist (g (f x)) (e (e' x)) < ε
    calc dist (g (f x)) (e (e' x)) ≤ dist (g (f x)) (e (f x)) + dist (e (f x)) (e (e' x)) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (he (f x)) (hδ' (he' x))
      _ = ε := by ring
  · show e (e' x) = g (f x)
    rw [he'A x hx, heA (f x) ⟨x, hx, rfl⟩]

/-- **Fact 7.2 with relative control (compact `Y`).** If `p : X → Y` and `q = r ∘ p` are approximable by
homeomorphisms agreeing with them on `A`, and `r` is continuous, then `r` is approximable by
homeomorphisms agreeing with `r` on `p '' A`. -/
theorem nearHomeomorphismRel_of_comp_eq [CompactSpace Y] {p : X → Y} {q : X → Z} {r : Y → Z}
    {A : Set X} (hr : Continuous r) (hq : q = r ∘ p) (hp : NearHomeomorphismRel p A)
    (hqn : NearHomeomorphismRel q A) : NearHomeomorphismRel r (p '' A) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hr) (ε / 2) (by positivity)
  obtain ⟨p', hp', hp'A⟩ := hp δ hδ
  obtain ⟨q', hq', hq'A⟩ := hqn (ε / 2) (by positivity)
  refine ⟨p'.symm.trans q', fun y => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply]
    have hy : p' (p'.symm y) = y := p'.apply_symm_apply y
    calc dist (r y) (q' (p'.symm y))
        ≤ dist (r y) (r (p (p'.symm y))) + dist (r (p (p'.symm y))) (q' (p'.symm y)) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add ?_ ?_
          · apply hδ'
            have := hp' (p'.symm y)
            rw [hy] at this
            rw [dist_comm]
            exact this
          · have := hq' (p'.symm y)
            rw [hq] at this
            exact this
      _ = ε := by ring
  · rintro y ⟨a, ha, rfl⟩
    simp only [Homeomorph.trans_apply]
    have h1 : p'.symm (p a) = a := by
      rw [← hp'A a ha]
      exact p'.symm_apply_apply a
    rw [h1, hq'A a ha, hq]
    rfl

end Poincare4D.BingShrinking

end
