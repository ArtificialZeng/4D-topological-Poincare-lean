import I3CFreshBoundaryFeet
import I3CHalfCocore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource
open I3A (sideSet_disjoint_of_ne)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {A : Presentation X}

def AnchoredCollarBatch.foot (F : AnchoredCollarBatch R m b N A) (a : Fin A.count × Bool) : W U :=
  if a.2 then (F.raw a.1).q' else (F.raw a.1).p'

/-- Choose actual admitted collars before preparing their middle arcs so all
tagged feet in the original finite presentation are distinct. -/
theorem original_disks_produce_distinct_anchored_feet (h : OriginalDisks R m b A) :
    ∃ F : AnchoredCollarBatch R m b N A, Injective F.foot := by
  obtain ⟨δ,Δ,D,hδ,hD,hRead,_,hLower,hUpper⟩ := h
  let Block (s : Side) := {i : Fin A.count // (A.mark i).side = s}
  have hBlock (s : Side) :
      ∃ (C : ∀ i : Block s, I3A.CollaredDisk R m b X N s (A.ambientMark i.val) (δ i.val) (Δ i.val)),
        Nonempty (∀ i, ActualAdmittedCollar (C i)) ∧
        Injective (fun a : Block s × Bool => if a.2 then (C a.1).q' else (C a.1).p') := by
    refine finite_admitted_collars_with_distinct_side_feet R m b N s
      (fun i : Block s => (A.mark i.val).left.val) (fun i : Block s => (A.mark i.val).right.val)
      (fun i : Block s => A.ambientMark i.val) (fun i : Block s => δ i.val) (fun i : Block s => Δ i.val) ?_ ?_ ?_
    · intro i t
      exact ⟨((A.mark i.val).path t).property,hLower i.val t ▸ hD i.val (lowerSemicircle t)⟩
    · intro i t
      refine ⟨?_,hUpper i.val t ▸ hD i.val (upperSemicircle t)⟩
      have he : sideSet U (A.mark i.val).side = sideSet U s := congrArg (sideSet U) i.property
      exact Eq.mp (congrArg (fun Y : Set (W U) => δ i.val t ∈ Y) he) (hδ i.val t)
    · intro i z
      exact hRead i.val z ▸ hD i.val (diskQuotient z)
  choose C CAd hInj using hBlock
  let e (i : Fin A.count) : Block (A.mark i).side := ⟨i,rfl⟩
  let F : AnchoredCollarBatch R m b N A :=
    ⟨δ,Δ,fun i => C (A.mark i).side (e i),fun i => (CAd (A.mark i).side).some (e i)⟩
  let T := Σ s : Side, Block s × Bool
  let f (a : T) : W U := if a.2.2 then (C a.1 a.2.1).q' else (C a.1 a.2.1).p'
  have hSide (a : T) : f a ∈ sideSet U a.1 := by
    rcases a with ⟨s,i,t⟩
    cases t
    · change (C s i).p' ∈ sideSet U s
      exact (C s i).left.source ▸ ((C s i).left_mem 0).1.2
    · change (C s i).q' ∈ sideSet U s
      exact (C s i).right.target ▸ ((C s i).right_mem 1).1.2
  have hf : Injective f := by
    rintro ⟨s,a⟩ ⟨t,b⟩ he
    have h : s = t := by
      by_contra hn
      exact (disjoint_left.mp (sideSet_disjoint_of_ne hn) (hSide ⟨s,a⟩)
        (he.symm ▸ hSide ⟨t,b⟩))
    subst t
    exact congrArg (Sigma.mk s) (hInj s he)
  let tag (a : Fin A.count × Bool) : T := ⟨(A.mark a.1).side,e a.1,a.2⟩
  have hTag : Injective tag := fun _ _ he =>
    congrArg (fun z : T => (z.2.1.val,z.2.2)) he
  exact ⟨F,hf.comp hTag⟩

end Poincare4D.H1.Handle.I3C
