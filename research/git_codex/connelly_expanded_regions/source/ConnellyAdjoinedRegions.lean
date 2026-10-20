import ConnellyExpandedRegions
import LocalAdjoinedCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.ConnellyExpandedRegions
open DifferentialGeometry.Topology ConnellyLocalAdjoinedCollar
variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {K:Set B}

/-- Actual H-preimage of the current global region is the actual signed
fiber epigraph. There is no desired-image hypothesis. -/
theorem adjoined_mem_expandedRegion_iff (e:C(B,X)) (he:IsClosedEmbedding e)
    (h:C(K×I,X)) (hzero : ∀ b : K, h (b,0) = e b.val)
    (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0) (q:K×SignedInterval) :
    adjoinedCollar e h hzero q∈expandedRegion e a ↔ a q.1.val≤(q.2:ℝ) := by
  change adjoinedMap e h q∈expandedRegion e a ↔ _
  by_cases ht:(q.2:ℝ)≤0
  · rw [adjoinedMap_nonpos e h ht,product_mem_iff e he a (fun b=>(ha b).2),negativeClock_val ht]
    constructor <;> intro hh <;> linarith
  · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht)]
    exact iff_of_true (original_mem e a _) ((ha q.1.val).2.trans (le_of_not_ge ht))

def graphSignedPoint (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0) (b:K) : K×SignedInterval :=
  (b,⟨a b.val,(ha b.val).1,(ha b.val).2.trans (by norm_num)⟩)

theorem adjoined_at_graphPoint (e:C(B,X)) (h:C(K×I,X))
    (hzero : ∀ b : K, h (b,0) = e b.val)
    (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0) (b:K) :
    adjoinedCollar e h hzero (graphSignedPoint a ha b)=graphPoint e a ha b.val := by
  change adjoinedMap e h (graphSignedPoint a ha b)=_
  rw [adjoinedMap_nonpos e h (show ((graphSignedPoint a ha b).2:ℝ)≤0 from (ha b.val).2)]
  change mappingCylinderProduct e (b.val,negativeClock (graphSignedPoint a ha b).2)=_
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact negativeClock_val (show ((graphSignedPoint a ha b).2:ℝ)≤0 from (ha b.val).2)

/-- The graph point belongs to this actual local H precisely over its
actual base patch. Positive original-collar points cannot hide a new base. -/
theorem graphPoint_mem_range_adjoined_iff (e:C(B,X)) (he:IsClosedEmbedding e)
    (h:C(K×I,X)) (hzero : ∀ b : K, h (b,0) = e b.val)
    (hboundary : ∀ q : K×I, h q∈range e ↔ q.2=0)
    (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0) (b:B) :
    graphPoint e a ha b∈range (adjoinedCollar e h hzero) ↔ b∈K := by
  constructor
  · rintro ⟨q,hq⟩
    change adjoinedMap e h q=graphPoint e a ha b at hq
    by_cases ht:(q.2:ℝ)≤0
    · rw [adjoinedMap_nonpos e h ht] at hq
      have hb: q.1.val=b := congrArg Prod.fst
        ((isClosedEmbedding_mappingCylinderProduct e he).injective hq)
      exact hb ▸ q.1.property
    · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht)] at hq
      have hcross := ((mappingCylinder_product_eq_original_iff e _ _).mp hq.symm).2
      have hzero' := (hboundary (q.1,positiveClock q.2)).mp ⟨b,hcross⟩
      have hz : (q.2:ℝ)=0 := by
        have hv := congrArg (fun t:I=>(t:ℝ)) hzero'
        rwa [positiveClock_val (le_of_not_ge ht)] at hv
      exact False.elim (ht (by rw [hz]))
  · intro hb
    exact ⟨graphSignedPoint a ha ⟨b,hb⟩,adjoined_at_graphPoint e h hzero a ha ⟨b,hb⟩⟩

end Poincare4D.ConnellyExpandedRegions
