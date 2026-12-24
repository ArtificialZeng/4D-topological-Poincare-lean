import Submission.P4D.Port436
import Submission.P4D.Poincare4D.EndNeighborhoods
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section

/-! Proper homotopy domination transports the actual loop-avoidance definition
of simple connectivity at infinity. Intended consumer: the two ends of the
actual Freedman cobordism. This theorem does not construct that cobordism. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContinuousMap
namespace Poincare4D.ProperEndTransport
universe u v

/-- Nullity of a loop image is invariant under an unbased homotopy of maps.
The moving basepoint is handled by the native path-homotopy naturality square. -/
theorem map_nullhomotopic_of_homotopy
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) {x : X} (p : Path x x)
    (hp : (p.map f.continuous).Homotopic (.refl (f x))) :
    (p.map g.continuous).Homotopic (.refl (g x)) := by
  let a := Path.Homotopic.Quotient.mk (p.map f.continuous)
  let b := Path.Homotopic.Quotient.mk (p.map g.continuous)
  let c := Path.Homotopic.Quotient.mk (H.evalAt x)
  have ha : a = .refl (f x) := Path.Homotopic.Quotient.eq.mpr hp
  have hn : a.trans c = c.trans b :=
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  have he := congrArg (fun q => c.symm.trans q) hn
  have hb : b = .refl (g x) := by
    simpa only [ha, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans] using he.symm
  exact Path.Homotopic.Quotient.eq.mp hb

/-- A proper homotopy domination pulls simple connectivity at infinity back
along it. Properness of H is the whole I × X map, not just each time slice. -/
theorem simplyConnectedAtInfinity_of_proper_domination
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (g : C(Y,X)) (hf : IsProperMap f) (hg : IsProperMap g)
    (H : (g.comp f).Homotopy (ContinuousMap.id X)) (hH : IsProperMap H)
    (hY : SimplyConnectedAtInfinity Y) : SimplyConnectedAtInfinity X := by
  intro K hK
  obtain ⟨L, hL, hKL, hloops⟩ := hY (g ⁻¹' K) (hg.isCompact_preimage hK)
  let T : Set X := Prod.snd '' (H ⁻¹' K)
  have hT : IsCompact T := (hH.isCompact_preimage hK).image continuous_snd
  let B : Set X := K ∪ f ⁻¹' L ∪ T
  refine ⟨B, (hK.union (hf.isCompact_preimage hL)).union hT,
    fun _ hx => Or.inl (Or.inl hx), ?_⟩
  intro x γ hγ
  have htail (t : unitInterval) : f (γ t) ∉ L :=
    fun ht => hγ t (Or.inl (Or.inr ht))
  obtain ⟨J, hJ⟩ := hloops (f x) (γ.map f.continuous) htail
  let S : Set X := {z | ∀ t, H (t,z) ∉ K}
  have hs (t : unitInterval) : γ t ∈ S := by
    intro s hmem
    exact hγ t (Or.inr ⟨(s,γ t),hmem,rfl⟩)
  have hx : x ∈ S := by simpa using hs 0
  let z : S := ⟨x,hx⟩
  let p : Path z z :=
    { toFun := fun t => ⟨γ t,hs t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let f₀ : C(S,(Kᶜ : Set X)) :=
    ⟨fun z => ⟨g (f z.val), by simpa using z.property 0⟩, by fun_prop⟩
  let f₁ : C(S,(Kᶜ : Set X)) :=
    ⟨fun z => ⟨z.val, by simpa using z.property 1⟩, by fun_prop⟩
  let A : f₀.Homotopy f₁ :=
    { toFun := fun q => ⟨H (q.1,q.2.val),q.2.property q.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (H.apply_zero z.val)
      map_one_left := fun z => Subtype.ext (H.apply_one z.val) }
  have hnull : (p.map f₀.continuous).Homotopic (.refl (f₀ z)) := by
    refine ⟨{
      toFun := fun q => ⟨g (J q),hJ q⟩
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      exact Subtype.ext (congrArg g (J.apply_zero t))
    · intro t
      exact Subtype.ext (congrArg g (J.apply_one t))
    · intro t s hs'
      rcases hs' with hs' | hs'
      · subst s
        exact Subtype.ext (congrArg g ((J.source t).trans (γ.map f.continuous).source.symm))
      · have hs' : s = 1 := hs'
        subst s
        exact Subtype.ext (congrArg g ((J.target t).trans (γ.map f.continuous).target.symm))
  obtain ⟨N⟩ := map_nullhomotopic_of_homotopy A p hnull
  let val : C((Kᶜ : Set X),X) := ⟨Subtype.val,continuous_subtype_val⟩
  let F : γ.Homotopy (.refl x) := (N.map val).cast (by ext t; rfl) (by ext t; rfl)
  exact ⟨F, fun t => (N t).property⟩

end Poincare4D.ProperEndTransport
