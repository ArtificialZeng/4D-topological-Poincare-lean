import I5XStatements
import H1I2FiniteComponents

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

/-- Finitely many compact frontier components need just one finite list.
This keeps the actual basepoint and path representative of each mark. -/
theorem nonempty_loopFamily_of_finitely_generated_basepoints
    {A : Type} [TopologicalSpace A] [CompactSpace A] [LocallyPathConnectedSpace A]
    (hFG : ∀ x : A, ∃ s : Finset (FundamentalGroup A x),
      Subgroup.closure (s : Set (FundamentalGroup A x)) = ⊤) :
    Nonempty (LoopFamily A) := by
  classical
  obtain ⟨c, hc⟩ := H1I2.finite_components_meeting_compact (K := (univ : Set A)) isCompact_univ
  choose s hs using fun a : c => hFG a.val
  let J := Σ a : c, (s a : Set (FundamentalGroup A a.val))
  let : Fintype J := Fintype.ofFinite _
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let base : Fin (Fintype.card J) → A := fun i => (e i).1.val
  have hrep (i : Fin (Fintype.card J)) : ∃ p : Path (base i) (base i),
      Path.Homotopic.Quotient.mk p = (e i).2.val.toPath :=
    Quotient.exists_rep _
  choose loops hloops using hrep
  refine ⟨⟨Fintype.card J, base, loops, ?_⟩⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := hc x (mem_univ x)
  obtain ⟨p⟩ := (connectedComponent_eq_iff_joined y x).mp hxy.symm
  let a : c := ⟨y, hy⟩
  let p' : Path a.val x := p
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath p'
  let K := Subgroup.normalClosure (transportedLoops base
    (fun i => FundamentalGroup.fromPath (.mk (loops i))) x)
  change K = ⊤
  have hsub : (s a : Set (FundamentalGroup A a.val)) ⊆ K.comap E.toMonoidHom := by
    intro g hg
    let j : J := ⟨a, ⟨g, hg⟩⟩
    let i := e.symm j
    have hji : e i = j := e.apply_symm_apply j
    have hbi : base i = a.val := congrArg (fun d : J => d.1.val) hji
    change E g ∈ K
    apply Subgroup.subset_normalClosure
    refine ⟨i, p'.cast hbi rfl, ?_⟩
    have hmark (j' : J) (hj' : j' = j) (η : Path j'.1.val j'.1.val)
        (hη : Path.Homotopic.Quotient.mk η = j'.2.val.toPath) :
        FundamentalGroup.fundamentalGroupMulEquivOfPath
          (p'.cast (congrArg (fun d : J => d.1.val) hj') rfl)
          (FundamentalGroup.fromPath (.mk η)) = E g := by
      subst j'
      have heq := congrArg FundamentalGroup.fromPath hη
      change FundamentalGroup.fromPath (.mk η) = g at heq
      change E (FundamentalGroup.fromPath (.mk η)) = E g
      rw [heq]
    exact hmark (e i) hji (loops i) (hloops i)

  have htop : (⊤ : Subgroup (FundamentalGroup A a.val)) ≤ K.comap E.toMonoidHom := by
    rw [← hs a]
    exact (Subgroup.closure_le (K.comap E.toMonoidHom)).mpr hsub
  apply eq_top_iff.mpr
  intro g _
  have hg := htop (Subgroup.mem_top (E.symm g))
  change E (E.symm g) ∈ K at hg
  simpa only [MulEquiv.apply_symm_apply] using hg

end Poincare4D.H1.Handle.I5X
