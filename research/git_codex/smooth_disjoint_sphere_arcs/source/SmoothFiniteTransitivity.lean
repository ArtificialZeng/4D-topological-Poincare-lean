import SmoothFiniteObstaclePush

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs

/-- Finite transitivity with a protected finite set. Freshness is used only
in this intermediate lemma; the network Final constructs fresh source points. -/
theorem smooth_fin_move_fresh (n : ℕ) (F : Set Plane) (hF : F.Finite)
    (a b : Fin n→Plane) (ha : Injective a) (hb : Injective b)
    (hfresh : ∀ i j, a i≠b j) (haF : ∀ i, a i∉F) (hbF : ∀ i, b i∉F) :
    ∃ h : PlaneDiffeomorph, (∀ i, h (a i)=b i) ∧ EqOn h id F := by
  classical
  induction n generalizing F with
  | zero => exact ⟨Diffeomorph.refl 𝓘(ℝ,Plane) Plane (⊤ : ℕ∞),fun i => Fin.elim0 i,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h,hmap,hfix⟩ := ih (insert (a 0) F) (hF.insert (a 0))
      (fun i => a i.succ) (fun i => b i.succ)
      (ha.comp (Fin.succ_injective n)) (hb.comp (Fin.succ_injective n))
      (fun i j => hfresh i.succ j.succ)
      (fun i => by
        simp only [mem_insert_iff,not_or]
        exact ⟨fun he => Fin.succ_ne_zero i (ha he),haF i.succ⟩)
      (fun i => by
        simp only [mem_insert_iff,not_or]
        exact ⟨fun he => hfresh 0 i.succ he.symm,hbF i.succ⟩)
    let B : Set Plane := range (fun i : Fin n => b i.succ)
    have hB : B.Finite := finite_range _
    have hp : a 0∉F ∪ B := by
      rintro (hf | ⟨i,he⟩)
      · exact haF 0 hf
      · exact hfresh 0 i.succ he.symm
    have hq : b 0∉F ∪ B := by
      rintro (hf | ⟨i,he⟩)
      · exact hbF 0 hf
      · exact Fin.succ_ne_zero i (hb he)
    obtain ⟨g,gfix,gmap⟩ := smoothPointMoveTarget_holds (F ∪ B) (hF.union hB) (a 0) (b 0) hp hq
    refine ⟨h.trans g,?_,?_⟩
    · refine Fin.cases ?_ (fun i => ?_)
      · change g (h (a 0))=b 0
        exact (congrArg g (hfix (mem_insert _ _))).trans gmap
      · change g (h (a i.succ))=b i.succ
        exact (congrArg g (hmap i)).trans (gfix (Or.inr ⟨i,rfl⟩))
    · intro x hx
      exact (congrArg g (hfix (mem_insert_of_mem _ hx))).trans (gfix (Or.inl hx))

theorem smooth_finite_move_fresh {Idx : Type*} [Fintype Idx]
    (a b : Idx→Plane) (ha : Injective a) (hb : Injective b)
    (hfresh : ∀ i j, a i≠b j) : ∃ h : PlaneDiffeomorph, ∀ i, h (a i)=b i := by
  classical
  let e := Fintype.equivFin Idx
  obtain ⟨h,hmap,_⟩ := smooth_fin_move_fresh (Fintype.card Idx) ∅ finite_empty
    (a ∘ e.symm) (b ∘ e.symm) (ha.comp e.symm.injective) (hb.comp e.symm.injective)
    (fun i j => hfresh (e.symm i) (e.symm j)) (fun _ => notMem_empty _) (fun _ => notMem_empty _)
  exact ⟨h,fun i => by simpa using hmap (e i)⟩

end Poincare4D.SmoothDisjointSphereArcs
#print axioms Poincare4D.SmoothDisjointSphereArcs.smooth_finite_move_fresh
