import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Relative local collar excision and control

A local relative move on the portion of a filling disc in an isolated Whitney
collar chart need not be a radial map in a smooth circle tube. The actual
chosen collar pair must supply this move. The simultaneous locally finite
pasting, preservation of the boundary, and three-link scale budget are proved
here.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] {κ : Type} {A : Set M}
  {r : M → HalfLine} {δ_out η_fill : ControlRadius}

/-- Local selected-chart geometry, relative to a continuous filling disc.
The compact support is strictly inside the chart, misses the original
boundary image, and is allowed to depend on the filling. Neither a global
filling theorem nor star-shapedness of the original obstacle is assumed. -/
structure P1ARelativeCollarExcision (B : κ → Set M) (r : M → HalfLine)
    (η_fill : ControlRadius) (A : Set M) where
  U : κ → Set M
  U_open : ∀ k, IsOpen (U k)
  U_lf : LocallyFinite U
  U_pw : Pairwise (Disjoint on U)
  contains : ∀ k, B k ⊆ U k
  small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k)
  move : ∀ (k : κ) (D : C(ClosedD2,M)), (∀ u, D u ∉ A) →
    (∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ B k) →
    ∃ (L : Set M), IsCompact L ∧ L ⊆ U k ∧
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ L) ∧
      ∃ f : C(D ⁻¹' U k, M), (∀ u, f u ∈ U k ∧ f u ∉ A ∪ B k) ∧
        ∀ u, D u.1 ∉ L → f u = D u.1

/-- Simultaneously perform every selected local collar excision while keeping
the boundary exactly and moving each point in at most one small chart. -/
theorem P1ARelativeCollarExcision.exists_disc_move {B : κ → Set M}
    (C : P1ARelativeCollarExcision B r η_fill A)
    (D : C(ClosedD2,M)) (hD : ∀ u, D u ∉ A)
    (hbdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ ⋃ k,B k) :
    ∃ E : C(ClosedD2,M), (∀ u, E u ∉ A ∪ ⋃ k,B k) ∧
      (∀ z : BoundaryS1, E (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      ∀ u : ClosedD2, E u = D u ∨ ∃ k, D u ∈ C.U k ∧ E u ∈ C.U k := by
  classical
  let V (k : κ) := D ⁻¹' C.U k
  choose L hL hLU hLbdy f hf hfix using
    fun k => C.move k D hD (fun z hz => hbdy z (Set.mem_iUnion.mpr ⟨k,hz⟩))
  let S := ⋃ k,L k
  have hS : IsClosed S := (C.U_lf.subset hLU).isClosed_iUnion fun k => (hL k).isClosed
  let F (u : ClosedD2) : M :=
    if h : ∃ k, u ∈ V k then f h.choose ⟨u,h.choose_spec⟩ else D u
  have hFchart (k : κ) (u : V k) : F u.1 = f k u := by
    have hex : ∃ l, u.1 ∈ V l := ⟨k,u.2⟩
    have hk : hex.choose = k := by
      by_contra h
      exact Set.disjoint_left.mp (C.U_pw h) hex.choose_spec u.2
    dsimp only [F]
    rw [dite_eq_left hex]
    have hVeq (x : ClosedD2) : x ∈ V hex.choose ↔ x ∈ V k := by rw [hk]
    have heq : HEq (⟨u.1,hex.choose_spec⟩ : V hex.choose) u :=
      (Subtype.heq_iff_coe_eq hVeq).mpr rfl
    have hs : (⟨hex.choose,⟨u.1,hex.choose_spec⟩⟩ : Σ l,V l) = ⟨k,u⟩ :=
      Sigma.ext hk heq
    exact congrArg (fun v : Σ l,V l => f v.1 v.2) hs
  have hFfix (u : ClosedD2) (hu : D u ∉ S) : F u = D u := by
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k,hk⟩ := h
      rw [hFchart k (⟨u,hk⟩ : V k)]
      exact hfix k ⟨u,hk⟩ (fun h => hu (Set.mem_iUnion.mpr ⟨k,h⟩))
    · exact dite_eq_right h
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k,hk⟩ := h
      have hV : IsOpen (V k) := (C.U_open k).preimage D.continuous
      have hcont : Continuous ((V k).domRestrict F) :=
        (f k).continuous.congr fun v => (hFchart k v).symm
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt (hV.mem_nhds hk)
    · have hu : D u ∉ S := by
        intro hz
        obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
        exact h ⟨k,hLU k hk⟩
      apply D.continuous.continuousAt.congr
      exact Filter.mem_of_superset ((hS.isOpen_compl.preimage D.continuous).mem_nhds hu)
        fun v hv => (hFfix v hv).symm
  refine ⟨⟨F,hF⟩,?_,?_,?_⟩
  · intro u
    change F u ∉ A ∪ ⋃ k,B k
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k,hk⟩ := h
      let v : V k := ⟨u,hk⟩
      rw [hFchart k v]
      rintro (ha | hb)
      · exact (hf k v).2 (Or.inl ha)
      · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hb
        by_cases he : k = l
        · subst l
          exact (hf k v).2 (Or.inr hl)
        · exact Set.disjoint_left.mp (C.U_pw he) (hf k v).1 (C.contains l hl)
    · rw [show F u = D u from dite_eq_right h]
      rintro (ha | hb)
      · exact hD u ha
      · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hb
        exact h ⟨k,C.contains k hk⟩
  · intro z
    exact hFfix _ (fun hz => by
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
      exact hLbdy k z hk)
  · intro u
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k,hk⟩ := h
      right
      refine ⟨k,hk,?_⟩
      change F u ∈ C.U k
      rw [hFchart k (⟨u,hk⟩ : V k)]
      exact (hf k ⟨u,hk⟩).1
    · exact Or.inl (dite_eq_right h)

/-- Control of the relative local excisions: each original filling chord and
the two endpoint changes are bounded by the same fine scale. -/
theorem P1ARelativeCollarExcision.one_connected {B : κ → Set M}
    (C : P1ARelativeCollarExcision B r η_fill A)
    (hfill : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ A} => r x.1)
      δ_out (chainControlRadius η_fill 3 (by omega))) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ A ∪ ⋃ k,B k} => r x.1) δ_out η_fill := by
  intro γ hγ
  let γA : C(BoundaryS1, {y : M // y ∉ A}) :=
    ⟨fun z => ⟨(γ z).1, fun h => (γ z).2 (Or.inl h)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hγA : HasControlDiameter (fun x : {y : M // y ∉ A} => r x.1) δ_out (Set.range γA) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hγ (γ x) ⟨x,rfl⟩ (γ y) ⟨y,rfl⟩
  obtain ⟨Dsub,hDbdy,hDsmall⟩ := hfill γA hγA
  let D : C(ClosedD2,M) := ⟨fun u => (Dsub u).1,continuous_subtype_val.comp Dsub.continuous⟩
  have hDγ (z : BoundaryS1) : D (boundaryS1ToD2 z) = (γ z).1 :=
    congrArg Subtype.val (hDbdy z)
  obtain ⟨E,hEavoid,hEbdy,hEmove⟩ := C.exists_disc_move D (fun u => (Dsub u).2)
    fun z hz => (γ z).2 (Or.inr (hDγ z ▸ hz))
  have hstep (u : ClosedD2) :
      dist (r (E u)) (r (D u)) < chainControlRadius η_fill 3 (by omega) (r (E u)) ∧
      dist (r (D u)) (r (E u)) < chainControlRadius η_fill 3 (by omega) (r (D u)) := by
    rcases hEmove u with heq | ⟨k,hDk,hEk⟩
    · rw [heq,dist_self]
      exact ⟨(chainControlRadius η_fill 3 (by omega)).pos _, (chainControlRadius η_fill 3 (by omega)).pos _⟩
    · exact ⟨C.small k _ hEk _ hDk,C.small k _ hDk _ hEk⟩
  refine ⟨⟨fun u => ⟨E u,hEavoid u⟩,E.continuous.subtype_mk _⟩,
    fun z => Subtype.ext ((hEbdy z).trans (hDγ z)),?_⟩
  have hEsmall : HasControlDiameter r η_fill (Set.range E) := by
    refine hasControlDiameter_of_chain (N := 3) (by omega) ?_
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    refine ⟨![E u,D u,D v,E v],rfl,rfl,fun i => ?_⟩
    fin_cases i
    · exact (hstep u).1
    · exact hDsmall (Dsub u) ⟨u,rfl⟩ (Dsub v) ⟨v,rfl⟩
    · exact (hstep v).2
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  exact hEsmall (E u) ⟨u,rfl⟩ (E v) ⟨v,rfl⟩

end

#print axioms P1ARelativeCollarExcision.exists_disc_move
#print axioms P1ARelativeCollarExcision.one_connected
end Poincare4DModern.Core
