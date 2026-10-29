import OriginalCanonicalTubePairTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology
variable {μ ν : Type} (cm : μ → ℂ) (rm : μ → ℝ)
  (cl cr : ν → ℂ) (rs : ν → ℝ)

def splitCenter : μ ⊕ (ν × Bool) → ℂ :=
  Sum.elim cm (fun q => if q.2 then cr q.1 else cl q.1)
def splitRadius : μ ⊕ (ν × Bool) → ℝ := Sum.elim rm (fun q => rs q.1)
def splitGroup : μ ⊕ ν → Set ℂ :=
  Sum.elim (fun p => closedBall (cm p) (rm p))
    (fun q => closedBall (cl q) (rs q)∪closedBall (cr q) (rs q))
def splitParent : μ ⊕ (ν × Bool) → μ ⊕ ν := Sum.elim Sum.inl (fun q => Sum.inr q.1)

lemma split_closed_subset (i : μ ⊕ (ν × Bool)) :
    closedBall (splitCenter cm cl cr i) (splitRadius rm rs i)⊆
      splitGroup cm rm cl cr rs (splitParent i) := by
  rcases i with i|⟨q,b⟩
  · exact subset_rfl
  · cases b
    · exact subset_union_left
    · exact subset_union_right

lemma split_closed_disjoint
    (hg : Pairwise (fun i j => Disjoint (splitGroup cm rm cl cr rs i) (splitGroup cm rm cl cr rs j)))
    (hs : ∀ q,Disjoint (closedBall (cl q) (rs q)) (closedBall (cr q) (rs q))) :
    Pairwise (fun i j : μ ⊕ (ν × Bool) =>
      Disjoint (closedBall (splitCenter cm cl cr i) (splitRadius rm rs i))
        (closedBall (splitCenter cm cl cr j) (splitRadius rm rs j))) := by
  intro i j hij
  by_cases hp : splitParent i=splitParent j
  · rcases i with i|⟨q,b⟩ <;> rcases j with j|⟨s,c⟩
    · have he : i=j := Sum.inl.inj hp
      exact (hij (congrArg Sum.inl he)).elim
    · simp [splitParent] at hp
    · simp [splitParent] at hp
    · have he : q=s := Sum.inr.inj hp
      subst s
      cases b <;> cases c
      · exact (hij rfl).elim
      · exact hs q
      · exact (hs q).symm
      · exact (hij rfl).elim
  · exact (hg hp).mono (split_closed_subset cm rm cl cr rs i) (split_closed_subset cm rm cl cr rs j)

lemma split_closed_inside {outer : ℝ}
    (hg : ∀ i,splitGroup cm rm cl cr rs i⊆ball (0:ℂ) outer) (i : μ ⊕ (ν × Bool)) :
    closedBall (splitCenter cm cl cr i) (splitRadius rm rs i)⊆ball (0:ℂ) outer :=
  (split_closed_subset cm rm cl cr rs i).trans (hg (splitParent i))

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.split_closed_disjoint
