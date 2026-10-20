import ActualControlledFilledExhaustion
import ActualFilledRegularTailIdentity

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualControlledClosedTailExhaustion
open ProperCobordism OriginalCountableMorseDecomposition ProperEndExhaustion FilledCompactHull
  ActualControlledFilledExhaustion ActualFilledRegularTailIdentity
  ActualClosedTailCompactRegion ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- A genuine controlled CLOSED-tail exhaustion from original R alone.
The even subsequence reserves an intervening compact layer so that ALL FIVE
old controls apply to complements of interiors, hence to the actual closed
tails. No open-tail control is merely renamed as closed-tail control. -/
theorem exists_original_controlled_closed_tail_exhaustion :
    ∃ (j : ℕ→ℕ) (F : CompactExhaustion (CappedCylinder (U:Set P)))
      (T : ℕ→Set (CappedCylinder (U:Set P))),
      j 0=0 ∧ StrictMono j ∧ (∀m : ℕ,∃n : ℕ,m<j n) ∧
      (∀n : ℕ,F n=filledHull (R.exhaustion (j n))) ∧
      (∀n : ℕ,R.exhaustion n⊆F n) ∧
      (∀n : ℕ,F n⊆interior (F (n+1))) ∧
      (⋃n : ℕ,F n)=univ ∧
      (∀n : ℕ,T n=retainedSet R (j n)) ∧
      (∀n : ℕ,T n=(interior (F n))ᶜ) ∧
      (∀n : ℕ,IsClosed (T n) ∧ (T n).Nonempty ∧
        IsCompact (closure ((T n)ᶜ)) ∧
        frontier (T n)=T n∩{x | R.function x=R.inputs.level (j n)} ∧
        ∀x∈T n,
          connectedComponentIn (T n) x=
            connectedComponentIn {z | R.inputs.level (j n)≤R.function z} x ∧
          ¬IsCompact (connectedComponentIn (T n) x) ∧
          (∃p : P,bottom (U:Set P) p∈connectedComponentIn (T n) x) ∧
          (∃q : U,top (U:Set P) q∈connectedComponentIn (T n) x)) ∧
      (∀n : ℕ,StepControl (bottom (U:Set P)) (top (U:Set P))
        R.bottom_deformation.toHomotopy.toContinuousMap
        R.top_deformation.toHomotopy.toContinuousMap
        (interior (F n)) (interior (F (n+1)))) := by
  obtain ⟨k,E',hk0,hkmono,hkcofinal,heq,hdom,hcontrol,_hnonempty,_hcomponents⟩ :=
    exists_original_controlled_filled_exhaustion R
  let j : ℕ→ℕ := fun n => k (2*n)
  let F : CompactExhaustion (CappedCylinder (U:Set P)) := {
    toFun := fun n => E' (2*n)
    isCompact' := fun n => E'.isCompact (2*n)
    subset_interior_succ' := by
      intro n
      exact (E'.subset_interior_succ (2*n)).trans
        (interior_mono (E'.subset (by omega : 2*n+1≤2*(n+1))))
    iUnion_eq' := by
      apply eq_univ_iff_forall.mpr
      intro x
      obtain ⟨n,hn⟩ := E'.exists_mem x
      exact mem_iUnion.mpr ⟨n,E'.subset (by omega : n≤2*n) hn⟩ }
  let T : ℕ→Set (CappedCylinder (U:Set P)) := fun n => retainedSet R (j n)
  have hj0 : j 0=0 := by simpa only [j,Nat.mul_zero] using hk0
  have hjmono : StrictMono j := by
    intro m n hmn
    exact hkmono (by omega : 2*m<2*n)
  have hjcofinal : ∀m : ℕ,∃n : ℕ,m<j n := by
    intro m
    obtain ⟨n,hn⟩ := hkcofinal m
    exact ⟨n,hn.trans_le (hkmono.monotone (by omega : n≤2*n))⟩
  have hF (n : ℕ) : F n=filledHull (R.exhaustion (j n)) := heq (2*n)
  have hdomF (n : ℕ) : R.exhaustion n⊆F n :=
    (hdom n).trans (E'.subset (by omega : n≤2*n))
  have hT (n : ℕ) : T n=(interior (F n))ᶜ := by
    change retainedSet R (j n)=(interior (F n))ᶜ
    rw [hF n]
    exact original_retained_eq_compl_interior_filledHull R (j n)
  have hclosedcontrol (n : ℕ) : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap
      (interior (F n)) (interior (F (n+1))) := by
    apply ControlledFilledExhaustion.stepControl_mono
      (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap (hcontrol (2*n))
    · exact interior_subset
    · change E' (2*n+1)⊆interior (E' (2*(n+1)))
      have he : 2*n+1+1=2*(n+1) := by omega
      simpa only [he] using E'.subset_interior_succ (2*n+1)
  refine ⟨j,F,T,hj0,hjmono,hjcofinal,hF,hdomF,F.subset_interior_succ,
    F.iUnion_eq,fun _ => rfl,hT,?_,hclosedcontrol⟩
  intro n
  obtain ⟨hc,hn,hcompact,_hfront,_hlevel,hcomponents⟩ :=
    original_closed_compact_component_deletion R (j n)
  exact ⟨hc,hn,hcompact,original_retained_frontier_eq_level_inter R (j n),hcomponents⟩

end Poincare4D.ActualControlledClosedTailExhaustion
