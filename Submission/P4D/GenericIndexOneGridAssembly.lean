import Submission.P4D.Port436
import Submission.P4D.GenericIndexOneGridStage
import Submission.P4D.SubordinateCubicalGrid

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual finite extension of an entire original model family. The fixed chart
cover and subordinate mesh are produced before the finite source-shrinking fold. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofHandleContract LashofCubicalGrid
open LashofHandleContract (RegularFamily Cube AgreeNear front)
open LashofFiniteGridAssembly
open LashofGenericIndexOneFiniteCharts LashofSubordinateCubicalGrid
open scoped ContinuousMap

namespace LashofGenericIndexOneGridAssembly

variable {Q : Type*} [TopologicalSpace Q]

private theorem exists_full_stage {k N : ℕ} (hN : 0 < N)
    (g : RegularFamily (Cube k × unitInterval) collar Q)
    (f : RegularFamily (Cube k) expanded Q)
    (A : TopologicalSpace.Opens Euclidean4) (hXA : attaching ⊆ A)
    (hAE : A ≤ expanded) (hAC : A ≤ collar)
    (hfront : ∀ (p : Cube k) (x : A),
      f.eval (p,⟨x.val,hAE x.property⟩) = g.eval ((p,0),⟨x.val,hAC x.property⟩))
    (c : GridIndex k N → FixedChart g)
    (hc : ∀ a, parameterCell a ⊆ (c a).V) :
    Nonempty (Stage g f (Finset.univ : Finset (GridIndex k N))) := by
  classical
  let : LinearOrder (GridIndex k N) := gridOrder k N
  have hi : ∀ s : Finset (GridIndex k N),
      (∀ a ∈ s, ∀ b, Earlier b a → b ∈ s) → Nonempty (Stage g f s) := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro s ih hdown
    by_cases hs : s = ∅
    · subst s
      exact exists_initial_stage g f A hXA hAE hAC hfront
    · have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      let a := s.max' hn
      have ha : a ∈ s := Finset.max'_mem s hn
      let t := s.erase a
      have ht : t ⊂ s := Finset.erase_ssubset ha
      have htd : ∀ j ∈ t, ∀ b, Earlier b j → b ∈ t := by
        intro j hj b hbj
        have hjS : j ∈ s := (Finset.mem_erase.mp hj).2
        have hbS : b ∈ s := hdown j hjS b hbj
        have hjle : @LE.le _ (gridOrder k N).toLE j a := Finset.le_max' s j hjS
        have hb : @LT.lt _ (gridOrder k N).toLT b j := (gridOrder_lt k N b j).mpr hbj
        exact Finset.mem_erase.mpr ⟨@ne_of_lt _ (gridOrder k N).toPreorder b a
              (@lt_of_lt_of_le _ (gridOrder k N).toPreorder b j a hb hjle),hbS⟩
      obtain ⟨st⟩ := ih t ht htd
      have hprev (b : GridIndex k N) : b ∈ t ↔ Earlier b a := by
        constructor
        · intro hb
          obtain ⟨hne,hbs⟩ := Finset.mem_erase.mp hb
          exact (gridOrder_lt k N b a).mp (@lt_of_le_of_ne _ (gridOrder k N).toPartialOrder b a (Finset.le_max' s b hbs) hne)
        · intro hb
          have hbne : b ≠ a := by
            intro heq
            subst b
            exact earlier_irrefl a hb
          exact Finset.mem_erase.mpr ⟨hbne,hdown a ha b hb⟩
      have hout := exists_insert_stage hN g f t a hprev (c a) (hc a) st
      have heq : insert a t = s := Finset.insert_erase ha
      simpa only [heq] using hout
  exact hi Finset.univ (fun _ _ _ _ => Finset.mem_univ _)

/-- The entire original model regular family extends from its whole prescribed
front and common attaching germ. All finite charts, mesh, incoming extensions,
source restrictions and regular closed-parameter pasting are constructed. -/
theorem exists_model_family_extension [T2Space Q]
    (k : ℕ)
    (g : RegularFamily (Cube k × unitInterval) collar Q)
    (f : RegularFamily (Cube k) expanded Q)
    (A : TopologicalSpace.Opens Euclidean4) (hXA : attaching ⊆ A)
    (hAE : A ≤ expanded) (hAC : A ≤ collar)
    (hfront : ∀ (p : Cube k) (x : A),
      f.eval (p,⟨x.val,hAE x.property⟩) = g.eval ((p,0),⟨x.val,hAC x.property⟩)) :
    ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
      (hNE : N ≤ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N),
        F.eval ((p,0),x) = f.eval (p,⟨x.val,hNE x.property⟩)) ∧
      AgreeNear attaching F.eval g.eval := by
  obtain ⟨s,c,_hcenter,hcover⟩ := exists_finite_attaching_factorization_cover g
  obtain ⟨N,hN,chooseChart,hcell⟩ := exists_subordinate_grid k (fun j => (c j).V) hcover
  obtain ⟨st⟩ := exists_full_stage hN g f A hXA hAE hAC hfront
    (fun a => c (chooseChart a)) hcell
  let b : C(Cube k × unitInterval,processed (Finset.univ : Finset (GridIndex k N))) :=
    ⟨fun u => ⟨u,by rw [processed_univ hN]; trivial⟩,continuous_id.subtype_mk (fun u => by rw [processed_univ hN]; trivial)⟩
  let F := st.family.reparam b
  refine ⟨st.D,st.core_subset,st.expanded_subset,F,?_,?_⟩
  · intro p x
    exact st.original_front p x
  · refine ⟨st.A,st.attaching_subset,st.germ_source,st.germ_collar,?_⟩
    intro u x
    exact st.original_germ (b u) x

end LashofGenericIndexOneGridAssembly
