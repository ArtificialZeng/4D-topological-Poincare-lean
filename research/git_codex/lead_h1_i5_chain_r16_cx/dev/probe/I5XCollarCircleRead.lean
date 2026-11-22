import I5XCollarDegenerate
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

abbrev CollarCircle := AddCircle (1 : ℝ)

def collarTurn (t : unitInterval) : CollarCircle := (t.val : CollarCircle)

theorem continuous_collarTurn : Continuous collarTurn :=
  (AddCircle.continuous_mk' 1).comp continuous_subtype_val

theorem collarTurn_one : collarTurn 1 = collarTurn 0 :=
  AddCircle.coe_period 1

private local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem collarTurn_surjective : Surjective collarTurn := by
  intro q
  obtain ⟨t,ht,he⟩ := AddCircle.eq_coe_Ico q
  exact ⟨⟨t,ht.1,ht.2.le⟩,he⟩

private def turnRep (t : unitInterval) : unitInterval := if t = 1 then 0 else t

private theorem turnRep_ne_one (t : unitInterval) : turnRep t ≠ 1 := by
  by_cases ht : t = 1
  · simp [turnRep,ht]
  · simpa [turnRep,ht]

private theorem collarTurn_rep (t : unitInterval) : collarTurn (turnRep t) = collarTurn t := by
  by_cases ht : t = 1
  · simp [turnRep,ht,collarTurn_one]
  · simp [turnRep,ht]

private theorem rep_eq_of_collarTurn_eq {t s : unitInterval} (h : collarTurn t = collarTurn s) :
    turnRep t = turnRep s := by
  apply Subtype.ext
  have ht (u : unitInterval) : (turnRep u).val ∈ Ico (0 : ℝ) (0 + 1) := by
    refine ⟨(turnRep u).property.1,?_⟩
    rw [zero_add]
    exact lt_of_le_of_ne (turnRep u).property.2 (fun he => turnRep_ne_one u (Subtype.ext he))
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (ht t) (ht s)).mp
  change collarTurn (turnRep t) = collarTurn (turnRep s)
  rwa [collarTurn_rep,collarTurn_rep]

private theorem periodic_eq_of_collarTurn_eq {T : Type*} (f : unitInterval → T)
    (hseam : f 0 = f 1) {s t : unitInterval} (h : collarTurn s = collarTurn t) :
    f s = f t := by
  have hrep (u : unitInterval) : f (turnRep u) = f u := by
    by_cases hu : u = 1 <;> simp [turnRep,hu,hseam]
  rw [← hrep s, ← hrep t, rep_eq_of_collarTurn_eq h]

/-- Jointly descend a compact family of periodic paths. In particular a
based contraction of a loop descends to a free contraction of its circle map. -/
theorem factor_collar_turn {A T : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace T] (f : C(A × unitInterval, T))
    (hf : ∀ a, f (a,0) = f (a,1)) :
    ∃ g : C(A × CollarCircle, T), ∀ a t, g (a,collarTurn t) = f (a,t) := by
  classical
  choose chooseTurn hchoose using collarTurn_surjective
  let q : A × unitInterval → A × CollarCircle := fun z => (z.1,collarTurn z.2)
  have hq : Continuous q := continuous_fst.prodMk (continuous_collarTurn.comp continuous_snd)
  have hqs : Surjective q := fun z => ⟨(z.1,chooseTurn z.2), Prod.ext rfl (hchoose z.2)⟩
  have hquot := hq.isClosedMap.isQuotientMap hq hqs
  let g : A × CollarCircle → T := fun z => f (z.1,chooseTurn z.2)
  have hread (a : A) (t : unitInterval) : g (a,collarTurn t) = f (a,t) :=
    periodic_eq_of_collarTurn_eq (fun u => f (a,u)) (hf a) (hchoose (collarTurn t))
  have hgc : Continuous g := hquot.continuous_iff.mpr (by
    have he : g ∘ q = f := funext fun z => hread z.1 z.2
    rw [he]
    exact f.continuous)
  exact ⟨⟨g,hgc⟩,hread⟩

def collarTurnLoop : Path (collarTurn 0) (collarTurn 0) where
  toFun := collarTurn
  continuous_toFun := continuous_collarTurn
  source' := rfl
  target' := collarTurn_one

theorem path_factors_through_collarTurn {T : Type*} [TopologicalSpace T] {a : T}
    (p : Path a a) : ∃ g : C(CollarCircle, T), ∀ t, g (collarTurn t) = p t := by
  let f : C(Unit × unitInterval,T) := ⟨p ∘ Prod.snd,p.continuous.comp continuous_snd⟩
  obtain ⟨g,hg⟩ := factor_collar_turn f (fun _ => p.source.trans p.target.symm)
  exact ⟨g.comp ⟨fun q => ((),q),continuous_const.prodMk continuous_id⟩, hg ()⟩

end Poincare4D.H1.Handle.I5X
