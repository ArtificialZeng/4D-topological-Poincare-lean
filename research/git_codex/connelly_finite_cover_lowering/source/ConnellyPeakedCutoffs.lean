import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ConnellyFiniteCoverLowering

variable {B ι : Type*} [TopologicalSpace B]

/-- The finite-cover cutoffs really attain one at every base point. In fact
one cutoff is identically one on a neighborhood of each point. Mathlib's
`BumpCovering` supplies this stronger property directly; no normalization of
a partition of unity and no desired cutoff family is assumed. -/
theorem exists_peaked_cutoffs_of_finite_cover [Finite ι] [NormalSpace B]
    (U : ι→Set B) (ho : ∀i,IsOpen (U i)) (hc : ∀b,∃i,b∈U i) :
    ∃l : ι→C(B,ℝ),
      (∀i,tsupport (l i) ⊆ U i) ∧
      (∀i b,l i b∈Icc (0:ℝ) 1) ∧
      (∀b,∃i,l i b=1) ∧
      (∀b,∃i,(l i : B→ℝ)=ᶠ[𝓝 b] (fun _=>1)) := by
  obtain ⟨f,hf⟩ := BumpCovering.exists_isSubordinate_of_locallyFinite
    (s:=univ) isClosed_univ U ho (locallyFinite_of_finite U) (by
      intro b hb
      obtain ⟨i,hi⟩ := hc b
      exact mem_iUnion.mpr ⟨i,hi⟩)
  refine ⟨f, hf, (fun i b=>⟨f.nonneg i b,f.le_one i b⟩), ?_, ?_⟩
  · intro b
    exact ⟨f.ind b (mem_univ b), f.ind_apply b (mem_univ b)⟩
  · intro b
    exact ⟨f.ind b (mem_univ b), f.eventuallyEq_one b (mem_univ b)⟩

/-- Compact Hausdorff supplies normality internally; this exact given finite
cover is kept, and each cutoff's CLOSED support remains inside its member. -/
theorem exists_peaked_cutoffs_of_compact_finite_cover
    [CompactSpace B] [T2Space B] [Finite ι]
    (U : ι→Set B) (ho : ∀i,IsOpen (U i)) (hc : ∀b,∃i,b∈U i) :
    ∃l : ι→C(B,ℝ),
      (∀i,tsupport (l i) ⊆ U i) ∧
      (∀i b,l i b∈Icc (0:ℝ) 1) ∧
      (∀b,∃i,l i b=1) ∧
      (∀b,∃i,(l i : B→ℝ)=ᶠ[𝓝 b] (fun _=>1)) :=
  exists_peaked_cutoffs_of_finite_cover U ho hc

/-- An arbitrary actual open cover of a compact Hausdorff base supplies a
finite ordered family of original patch indices and actual peaked cutoffs.
The empty-base case is included without a fake nonempty-index assumption. -/
theorem exists_finite_peaked_cutoffs [CompactSpace B] [T2Space B]
    (U : ι→Set B) (ho : ∀i,IsOpen (U i)) (hc : ∀b,∃i,b∈U i) :
    ∃n : ℕ, ∃idx : Fin n→ι, ∃l : Fin n→C(B,ℝ),
      (∀i,tsupport (l i) ⊆ U (idx i)) ∧
      (∀i b,l i b∈Icc (0:ℝ) 1) ∧
      (∀b,∃i,l i b=1) ∧
      (∀b,∃i,(l i : B→ℝ)=ᶠ[𝓝 b] (fun _=>1)) := by
  classical
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho (by
    intro b hb
    obtain ⟨i,hi⟩ := hc b
    exact mem_iUnion.mpr ⟨i,hi⟩)
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  let idx : Fin (Fintype.card t)→ι := fun i=>(e i).val
  have cover : ∀b,∃i,b∈U (idx i) := by
    intro b
    obtain ⟨j,hj⟩ := mem_iUnion.mp (ht (mem_univ b))
    obtain ⟨hjt,hbj⟩ := mem_iUnion.mp hj
    refine ⟨e.symm ⟨j,hjt⟩,?_⟩
    simpa [idx] using hbj
  obtain ⟨l,hs,hr,hp,hn⟩ := exists_peaked_cutoffs_of_compact_finite_cover
    (fun i=>U (idx i)) (fun i=>ho (idx i)) cover
  exact ⟨Fintype.card t,idx,l,hs,hr,hp,hn⟩

/-- This is the literal side-seam identity required by Connelly's local
pasting, derived from closed support subordination rather than assumed. -/
theorem cutoff_zero_of_not_mem {l : C(B,ℝ)} {U : Set B}
    (hs : tsupport l ⊆ U) {b : B} (hb : b∉U) : l b=0 := by
  by_contra hn
  apply hb
  exact hs (subset_closure hn)

end Poincare4D.ConnellyFiniteCoverLowering
