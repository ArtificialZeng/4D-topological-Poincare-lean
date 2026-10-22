import OriginalTriplePacket
import CompactParameterTube

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ActualLocalTripleExclusion FiniteNativePatchFamily

def separatedTripleRegion (S : Set ℂ) (ε : ℝ) : Set Triple :=
  (S ×ˢ (S ×ˢ S)) ∩ {q | ε ≤ dist q.1 q.2.1 ∧
    ε ≤ dist q.1 q.2.2 ∧ ε ≤ dist q.2.1 q.2.2}

theorem separatedTripleRegion_compact (S : Set ℂ) (hS : IsCompact S) (ε : ℝ) :
    IsCompact (separatedTripleRegion S ε) := by
  apply (hS.prod (hS.prod hS)).inter_right
  change IsClosed {q : Triple | ε ≤ dist q.1 q.2.1 ∧ ε ≤ dist q.1 q.2.2 ∧ ε ≤ dist q.2.1 q.2.2}
  have hab : IsClosed {q : Triple | ε ≤ dist q.1 q.2.1} :=
    isClosed_le continuous_const (continuous_fst.dist (continuous_fst.comp continuous_snd))
  have hac : IsClosed {q : Triple | ε ≤ dist q.1 q.2.2} :=
    isClosed_le continuous_const (continuous_fst.dist (continuous_snd.comp continuous_snd))
  have hbc : IsClosed {q : Triple | ε ≤ dist q.2.1 q.2.2} :=
    isClosed_le continuous_const ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))
  exact hab.inter (hac.inter hbc)

def residualTripleRegion {n : ℕ} (S : Set ℂ) (ε : ℝ) (A : Fin n → Set Triple) :
    Set Triple := separatedTripleRegion S ε \ ⋃ i, interior (A i)

theorem residualTripleRegion_compact {n : ℕ} (S : Set ℂ) (hS : IsCompact S)
    (ε : ℝ) (A : Fin n → Set Triple) : IsCompact (residualTripleRegion S ε A) :=
  (separatedTripleRegion_compact S hS ε).diff (isOpen_iUnion (fun _=>isOpen_interior))

theorem original_residual_triple_free {X : Type} {n : ℕ}
    (d : ℂ → X) (S : Set ℂ) (A : Fin n → Set Triple)
    (hcover : selfTriples d S ⊆ ⋃ i, interior (A i)) (ε : ℝ) (hε : 0<ε) :
    TripleFreeOn d (residualTripleRegion S ε A) := by
  intro q hq heq
  have hab : q.1≠q.2.1 := by
    intro h
    have hle := hq.1.2.1
    rw [h,dist_self] at hle
    exact (not_le_of_gt hε) hle
  have hac : q.1≠q.2.2 := by
    intro h
    have hle := hq.1.2.2.1
    rw [h,dist_self] at hle
    exact (not_le_of_gt hε) hle
  have hbc : q.2.1≠q.2.2 := by
    intro h
    have hle := hq.1.2.2.2
    rw [h,dist_self] at hle
    exact (not_le_of_gt hε) hle
  exact hq.2 (hcover ⟨hq.1.1.1,hq.1.1.2.1,hq.1.1.2.2,hab,hac,hbc,heq⟩)

def processedTripleRegion {n : ℕ} (R : Set Triple) (A : Fin n → Set Triple) (k : ℕ) :
    Set Triple := R ∪ ⋃ i, {q | i.val< k ∧ q∈A i}

theorem processedTripleRegion_compact {n : ℕ} (R : Set Triple) (hR : IsCompact R)
    (A : Fin n → Set Triple) (hA : ∀ i, IsCompact (A i)) (k : ℕ) :
    IsCompact (processedTripleRegion R A k) := by
  apply hR.union
  apply isCompact_iUnion
  intro i
  by_cases h : i.val< k
  · have he : {q : Triple | i.val<k ∧ q∈A i}=A i := by ext q; simp only [h,true_and,mem_ofPred_eq]
    rw [he]
    exact hA i
  · simp only [h,false_and,ofPred_false,isCompact_empty]

@[simp] theorem processedTripleRegion_zero {n : ℕ} (R : Set Triple) (A : Fin n → Set Triple) :
    processedTripleRegion R A 0=R := by
  simp only [processedTripleRegion,Nat.not_lt_zero,false_and,ofPred_false,iUnion_empty,union_empty]

theorem processedTripleRegion_next_subset {n : ℕ} (R : Set Triple) (A : Fin n → Set Triple)
    (i : Fin n) : processedTripleRegion R A (i.val+1) ⊆ processedTripleRegion R A i.val ∪ A i := by
  intro q hq
  rcases hq with hq|hq
  · exact Or.inl (Or.inl hq)
  · obtain ⟨j,hj,hq⟩ := mem_iUnion.mp hq
    by_cases hji : j=i
    · subst j
      exact Or.inr hq
    · have hij : j.val< i.val := by
        have hne : j.val≠i.val := fun h=>hji (Fin.ext h)
        omega
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hij,hq⟩))

theorem processedTripleRegion_full {n : ℕ} (R : Set Triple) (A : Fin n → Set Triple) :
    processedTripleRegion R A n=R ∪ ⋃ i,A i := by
  ext q
  simp only [processedTripleRegion,mem_union,mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro (h|⟨i,_,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,h⟩
  · rintro (h|⟨i,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,i.isLt,h⟩

/-- A compact already triple-free region stays triple-free in a common
parameter neighbourhood. This uses the CLOSED threefold diagonal in the
actual T2 target, not an intersection of infinitely many open sets. -/
theorem exists_open_triple_free_parameter_tube
    {P X : Type} [TopologicalSpace P] [Zero P] [TopologicalSpace X] [T2Space X]
    (f : P → ℂ → X) (K : Set Triple) (hK : IsCompact K)
    (hf : ∀ q∈K, ContinuousAt (uncurry f) (0,q.1) ∧
      ContinuousAt (uncurry f) (0,q.2.1) ∧ ContinuousAt (uncurry f) (0,q.2.2))
    (hfree : TripleFreeOn (f 0) K) :
    ∃ V : Set P, IsOpen V ∧ 0∈V ∧ ∀ v∈V,TripleFreeOn (f v) K := by
  let D : Set (X × X × X) := {r | r.1=r.2.1 ∧ r.1=r.2.2}
  have hD : IsClosed D := (isClosed_eq continuous_fst
    (continuous_fst.comp continuous_snd)).inter
    (isClosed_eq continuous_fst (continuous_snd.comp continuous_snd))
  let F : P × Triple → X × X × X := fun q =>
    (f q.1 q.2.1,f q.1 q.2.2.1,f q.1 q.2.2.2)
  have hFc : ∀ q∈K, ContinuousAt F (0,q) := by
    intro q hq
    have h := hf q hq
    have ha : ContinuousAt (fun r : P × Triple => f r.1 r.2.1) (0,q) :=
      ContinuousAt.comp_of_eq (g:=uncurry f) (f:=fun r : P × Triple => (r.1,r.2.1)) h.1 (by fun_prop) rfl
    have hb : ContinuousAt (fun r : P × Triple => f r.1 r.2.2.1) (0,q) :=
      ContinuousAt.comp_of_eq (g:=uncurry f) (f:=fun r : P × Triple => (r.1,r.2.2.1)) h.2.1 (by fun_prop) rfl
    have hc : ContinuousAt (fun r : P × Triple => f r.1 r.2.2.2) (0,q) :=
      ContinuousAt.comp_of_eq (g:=uncurry f) (f:=fun r : P × Triple => (r.1,r.2.2.2)) h.2.2 (by fun_prop) rfl
    exact ha.prodMk (hb.prodMk hc)
  obtain ⟨V,hVo,h0V,hV⟩ := compact_parameter_open_tube F K hK Dᶜ hD.isOpen_compl hFc
    (fun q hq=>hfree q hq)
  exact ⟨V,hVo,h0V,fun v hv q hq=>hV v hv q hq⟩

end Poincare4D.ActualFiniteTripleExclusion
