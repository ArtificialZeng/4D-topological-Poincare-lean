import ControlledTubeAmbient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality

variable {ι X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
variable (Ψ : ι→ℝ→X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X)

/-- Literal finite composition of the actual local ambient time maps. -/
def finiteAmbientCompose (l : List ι) (t : ℝ) : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X :=
  l.rec (Diffeomorph.refl (𝓡∂ 4) X ∞) (fun i _tail rest=>(Ψ i t).trans rest)

theorem finiteAmbientCompose_joint_smooth
    (hsm : ∀i,ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>Ψ i p.2 p.1)) (l : List ι) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>finiteAmbientCompose Ψ l p.2 p.1) := by
  induction l with
  | nil=>exact contMDiff_fst
  | cons i l ih=>exact ih.comp ((hsm i).prodMk contMDiff_snd)

theorem finiteAmbientCompose_zero
    (hzero : ∀i x,Ψ i 0 x=x) (l : List ι) (x : X) :
    finiteAmbientCompose Ψ l 0 x=x := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    change finiteAmbientCompose Ψ l 0 (Ψ i 0 x)=x
    rw [hzero,ih]

/-- A bijective actual map fixed off K genuinely preserves K. -/
theorem ambient_preserves_core (e : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X) (K : Set X)
    (hoff : ∀x,x∉K→e x=x) (x : X) (hx : x∈K) : e x∈K := by
  by_contra hn
  have hs := hoff (e x) hn
  have heq : e x=x := e.injective hs
  exact hn (heq.symm ▸ hx)

theorem finiteAmbientCompose_stationary (K : ι→Set X)
    (hoff : ∀i t x,x∉K i→Ψ i t x=x) (l : List ι) (t : ℝ) (x : X)
    (hx : ∀i∈l,x∉K i) : finiteAmbientCompose Ψ l t x=x := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    change finiteAmbientCompose Ψ l t (Ψ i t x)=x
    rw [hoff i t x (hx i (by simp))]
    exact ih (fun j hj=>hx j (by simp [hj]))

/-- One shared finite composition has EXACTLY its own local map on every
original disjoint core. Every other local map fixes that whole core. -/
theorem finiteAmbientCompose_on_core (K : ι→Set X)
    (hpair : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (hoff : ∀i t x,x∉K i→Ψ i t x=x)
    (l : List ι) (hn : l.Nodup) (i : ι) (hi : i∈l)
    (t : ℝ) (x : X) (hx : x∈K i) :
    finiteAmbientCompose Ψ l t x=Ψ i t x := by
  induction l with
  | nil=>simp only [List.not_mem_nil] at hi
  | cons j l ih=>
    have hnj := List.nodup_cons.mp hn
    by_cases hji : j=i
    · subst j
      change finiteAmbientCompose Ψ l t (Ψ i t x)=Ψ i t x
      apply finiteAmbientCompose_stationary Ψ K hoff l t (Ψ i t x)
      have hy : Ψ i t x∈K i := ambient_preserves_core (Ψ i t) (K i) (hoff i t) x hx
      intro k hk hmem
      have hik : i≠k := by
        intro heq
        exact hnj.1 (heq.symm ▸ hk)
      exact disjoint_left.mp (hpair hik) hy hmem
    · have hil : i∈l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      have hfix : Ψ j t x=x := hoff j t x (by
        intro hmem
        exact disjoint_left.mp (hpair hji) hmem hx)
      change finiteAmbientCompose Ψ l t (Ψ j t x)=Ψ i t x
      rw [hfix]
      exact ih hnj.2 hil

end Poincare4D.SimultaneousFiniteAmbientTransversality
