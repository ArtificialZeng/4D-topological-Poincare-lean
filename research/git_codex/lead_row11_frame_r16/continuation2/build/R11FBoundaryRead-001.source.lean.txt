import R11FReferenceGerm

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed)

theorem canonicalB_reference_corners (i : ℕ) (j : C.BIndex i) :
    Nonempty (ReferenceCornerGerm _ (range (C.bD i j)) (range (C.bA i j)) (C.bFirst i j) false) ∧
    Nonempty (ReferenceCornerGerm _ (range (C.bD i j)) (range (C.bA i j)) (C.bSecond i j) true) := by
  obtain ⟨⟨h₀⟩,⟨h₁⟩⟩ := canonicalB_endpoint_reads C i j
  exact ⟨⟨h₀.referenceGerm false⟩,⟨h₁.referenceGerm true⟩⟩

theorem canonicalX_reference_corners (i : ℕ) (j : C.XIndex i) :
    Nonempty (ReferenceCornerGerm _ (range (C.xD i j)) (range (C.xA i j)) (C.xFirst i j) false) ∧
    Nonempty (ReferenceCornerGerm _ (range (C.xD i j)) (range (C.xA i j)) (C.xSecond i j) true) := by
  obtain ⟨⟨h₀⟩,⟨h₁⟩⟩ := canonicalX_endpoint_reads C i j
  exact ⟨⟨h₀.referenceGerm false⟩,⟨h₁.referenceGerm true⟩⟩

private abbrev halfPlus (t : unitInterval) : unitInterval :=
  ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private theorem halfPlus_eq (t : unitInterval) : halfPlus t = secondHalf t :=
  Subtype.ext (by change (t.val+1)/2 = (1+t.val)/2; rw [add_comm])

/-- Every open descending edge point of the literal B outer loop has an open
room in the original level that misses the entire ascending family. -/
theorem canonicalB_descending_edge_room (i : ℕ) (j : C.BIndex i) (t : unitInterval)
    (ht₀ : 0 < t.val) (ht₁ : t.val < 1) :
    let b := C.bSystem i
    let p := C.bPair i j
    (C.bRead i j).loop (firstHalf t) = C.bD i j (p.dArc t) ∧
    ∃ V : Set (C.h3.toR3.T.N (i+1) 7),
      IsOpen V ∧ (C.bRead i j).loop (firstHalf t) ∈ V ∧
      Disjoint V (⋃ k, range (b.a k)) := by
  let b := C.bSystem i
  let p := C.bPair i j
  let att := C.h3.toR3.d.base.minus_attachment i j
  have h : (C.bRead i j).loop (firstHalf t) = C.bD i j (p.dArc t) := att.d_half t
  let s : Set (C.h3.toR3.T.N (i+1) 7) := ⋃ k, range (b.a k)
  have hs : IsClosed s := isClosed_iUnion_of_finite fun k => (isCompact_range (b.a k).continuous).isClosed
  refine ⟨h,sᶜ,hs.isOpen_compl,?_,disjoint_compl_left⟩
  intro hm
  have hh : (C.bRead i j).loop (firstHalf t) ∈ s := hm
  rw [h] at hh
  obtain ⟨k,⟨y,hy⟩⟩ := mem_iUnion.mp hh
  exact p.d_clean t ht₀ ht₁ k y hy.symm

/-- The analogous room on the original ascending edge. -/
theorem canonicalB_ascending_edge_room (i : ℕ) (j : C.BIndex i) (t : unitInterval)
    (ht₀ : 0 < t.val) (ht₁ : t.val < 1) :
    let b := C.bSystem i
    let p := C.bPair i j
    (C.bRead i j).loop (secondHalf t) = C.bA i j (p.aArc t) ∧
    ∃ V : Set (C.h3.toR3.T.N (i+1) 7),
      IsOpen V ∧ (C.bRead i j).loop (secondHalf t) ∈ V ∧
      Disjoint V (⋃ k, range (b.d k)) := by
  let b := C.bSystem i
  let p := C.bPair i j
  let att := C.h3.toR3.d.base.minus_attachment i j
  have h : (C.bRead i j).loop (secondHalf t) = C.bA i j (p.aArc t) := by
    rw [← halfPlus_eq]
    exact att.a_half t
  let s : Set (C.h3.toR3.T.N (i+1) 7) := ⋃ k, range (b.d k)
  have hs : IsClosed s := isClosed_iUnion_of_finite fun k => (isCompact_range (b.d k).continuous).isClosed
  refine ⟨h,sᶜ,hs.isOpen_compl,?_,disjoint_compl_left⟩
  intro hm
  have hh : (C.bRead i j).loop (secondHalf t) ∈ s := hm
  rw [h] at hh
  obtain ⟨k,⟨y,hy⟩⟩ := mem_iUnion.mp hh
  exact p.a_clean t ht₀ ht₁ k y hy.symm

private theorem actualX_hit_on_kept_column_injective (i : ℕ)
    (k : Fin (C.blueprint.core.raw.Xhandles i).three) (a : AIndex C.h3.toR3.T i) :
    Injective (fun e : SheetIntersection C.h3.toR3.N i k a => C.h3.toR3.N.descending i k e.d) := by
  intro e f h
  have hd : e.d = f.d := (C.h3.toR3.N.embedded i k).injective h
  have ha : e.ap = f.ap := actualAscending_injective C.h3 i a (e.equal.symm.trans (h.trans f.equal))
  cases e
  cases f
  cases hd
  cases ha
  rfl

private theorem actualX_excess_disjoint_kept (i : ℕ)
    (k : Fin (C.blueprint.core.raw.Xhandles i).three) (a : AIndex C.h3.toR3.T i)
    (e : SheetIntersection C.h3.toR3.N i k a)
    (he : Excess C.h3.toR3.C ⟨k,a,e⟩) (h : a = C.h3.toR3.N.matching i k) :
    C.h3.toR3.N.descending i k e.d ≠
      C.h3.toR3.N.descending i k (C.h3.toR3.C.standard i k).d := by
  subst a
  intro hs
  have hE := actualX_hit_on_kept_column_injective C i k _ hs
  exact he (congrArg (fun g => (⟨k, C.h3.toR3.N.matching i k,g⟩ :
    IntersectionEvent C.h3.toR3.N i)) hE)

/-- On a matched column both selected X hits are physically distinct from
the actual surviving intersection. The statement uses the original passed
sphere and does not identify a physical hit merely by a sign. -/
theorem canonicalX_pair_disjoint_kept (i : ℕ) (j : C.XIndex i)
    (h : (C.xPair i j).a = C.h3.toR3.N.matching i (C.xPair i j).k) :
    let p := C.xPair i j
    let z := C.h3.toR3.N.descending i p.k (C.h3.toR3.C.standard i p.k).d
    C.xFirst i j ≠ z ∧ C.xSecond i j ≠ z := by
  let p := C.xPair i j
  exact ⟨actualX_excess_disjoint_kept C i p.k p.a p.first p.first_excess h,
    actualX_excess_disjoint_kept C i p.k p.a p.second p.second_excess h⟩

end Poincare4D.R11F
