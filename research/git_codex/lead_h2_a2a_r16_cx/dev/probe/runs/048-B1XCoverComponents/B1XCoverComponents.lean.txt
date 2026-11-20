import B1XVanKampen
import B1XGroups
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Piecewise

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.B1X
open DifferentialGeometry.Topology.VanKampen

section Thin
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem thin_paths_of_based_groups
    (h : ∀ x : X, Subsingleton (FundamentalGroup X x)) (x y : X) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := p
  let b : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := q
  have he : a ≫ Groupoid.inv b = b ≫ Groupoid.inv b :=
    congrArg (fun c : FundamentalGroup X x => c.toArrow)
      ((h x).elim (FundamentalGroup.fromArrow (a ≫ Groupoid.inv b))
        (FundamentalGroup.fromArrow (b ≫ Groupoid.inv b)))
  have he' := congrArg (fun s : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x => s ≫ b) he
  simpa [Category.assoc, a, b] using he'

theorem thin_paths_of_retract (j : C(Y,X)) (r : C(X,Y)) (hr : LeftInverse r j)
    (h : ∀ x y : X, Subsingleton (Path.Homotopic.Quotient x y)) (x y : Y) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  let back (p : Path.Homotopic.Quotient (j x) (j y)) :=
    (p.map r).cast (hr x).symm (hr y).symm
  have retract (p : Path.Homotopic.Quotient x y) : back (p.map j) = p := by
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change Path.Homotopic.Quotient.mk
        (((p.map j.continuous).map r.continuous).cast (hr x).symm (hr y).symm) = _
      congr 1
      ext t
      exact hr (p t)
  constructor
  intro a b
  exact (retract a).symm.trans ((congrArg back ((h _ _).elim _ _)).trans (retract b))

end Thin

section Component
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]

/-- Per-component form of the marked open-cover injection. -/
theorem subsingleton_left_of_thin_open_cover {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hthin : ∀ x y : ↥(U ∩ V), Subsingleton (Path.Homotopic.Quotient x y))
    (hX : ∀ x : X, Subsingleton (FundamentalGroup X x)) (x : U) :
    Subsingleton (FundamentalGroup U x) := by
  classical
  let C := pathComponentIn U x.val
  have hCU : C ⊆ U := pathComponentIn_subset
  have hC : IsOpen C := hU.pathComponentIn x.val
  have hCx : x.val ∈ C := mem_pathComponentIn_self x.property
  have hUC : IsOpen (U \ C) := by
    rw [isOpen_iff_mem_nhds]
    rintro a ⟨haU,haC⟩
    apply Filter.mem_of_superset ((hU.pathComponentIn a).mem_nhds (mem_pathComponentIn_self haU))
    intro z hz
    refine ⟨pathComponentIn_subset hz,?_⟩
    intro hzC
    have he : pathComponentIn U a = C :=
      (pathComponentIn_congr hz).symm.trans (pathComponentIn_congr hzC)
    exact haC (he ▸ mem_pathComponentIn_self haU)
  let V' := V ∪ (U \ C)
  have hV' : IsOpen V' := hV.union hUC
  have hcover' : C ∪ V' = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z ∈ U ∪ V := hcover.symm ▸ mem_univ z
    rcases hz with hz | hz
    · by_cases hc : z ∈ C
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨hz,hc⟩)
    · exact Or.inr (Or.inl hz)
  let j : C(↥(C ∩ V'), ↥(U ∩ V)) :=
    ⟨fun z => ⟨z.val,hCU z.property.1,z.property.2.resolve_right (fun h => h.2 z.property.1)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hthin' (a b : ↥(C ∩ V')) : Subsingleton (Path.Homotopic.Quotient a b) := by
    let S : Set ↥(U ∩ V) := Subtype.val ⁻¹' C
    have ho : IsOpen S := hC.preimage continuous_subtype_val
    have hc : IsClosed S := by
      rw [← isOpen_compl_iff]
      have hs : Sᶜ = Subtype.val ⁻¹' (U \ C) := by
        ext z
        exact ⟨fun h => ⟨z.property.1,h⟩,fun h => h.2⟩
      rw [hs]
      exact hUC.preimage continuous_subtype_val
    let r : C(↥(U ∩ V),↥(C ∩ V')) := {
      toFun := fun z => if hz : z.val ∈ C then ⟨z.val,hz,Or.inl z.property.2⟩ else a
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        have hfun :
            (fun z : ↥(U ∩ V) =>
              ((if hz : z.val ∈ C then (⟨z.val,hz,Or.inl z.property.2⟩ : ↥(C ∩ V'))
                else a).val)) =
            S.piecewise Subtype.val (fun _ => a.val) := by
          funext z
          by_cases hz : z.val ∈ C <;> simp [S,Set.piecewise,hz]
        have hpw : Continuous (S.piecewise Subtype.val (fun _ => a.val)) := by
          apply continuous_subtype_val.piecewise _ continuous_const
          intro z hz
          rw [(show IsClopen S from ⟨hc,ho⟩).frontier_eq] at hz
          exact False.elim hz
        exact Eq.mpr (congrArg Continuous hfun) hpw }
    have hr : LeftInverse r j := by
      intro z
      change (if hz : z.val ∈ C then _ else _) = z
      rw [dite_eq_left z.property.1]
      rfl
    exact thin_paths_of_retract j r hr hthin a b
  let : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_pathComponentIn x.property)
  let z : C := ⟨x.val,hCx⟩
  let : Subsingleton (FundamentalGroup X z.val) := hX z.val
  have hCπ : Subsingleton (FundamentalGroup C z) :=
    (injective_fundamentalGroup_map_of_open_cover_of_overlap_components C V'
      hC hV' hcover' hthin' z).subsingleton
  let incl : C(C,U) := ⟨fun a => ⟨a.val,hCU a.property⟩, continuous_subtype_val.subtype_mk _⟩
  have lift (a : FundamentalGroup U x) :
      ∃ b : FundamentalGroup C z, FundamentalGroup.map incl z b = a := by
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toArrow
    let q : Path z z := {
      toFun := fun t => ⟨(p t).val,
        (joinedIn_iff_joined x.property (p t).property).mpr
          ⟨(p.subpath 0 t).cast p.source.symm rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun v : U => v.val) p.source)
      target' := Subtype.ext (congrArg (fun v : U => v.val) p.target) }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q),?_⟩
    apply End.homEquiv.injective
    change Path.Homotopic.Quotient.mk (q.map incl.continuous) = a.toArrow
    rw [← hp]
    rfl
  constructor
  intro a b
  obtain ⟨a',rfl⟩ := lift a
  obtain ⟨b',rfl⟩ := lift b
  exact congrArg _ (hCπ.elim a' b')

end Component
end Poincare4D.B1X
