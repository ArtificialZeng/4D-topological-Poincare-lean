import Submission.P4D.Port436
import Submission.P4D.UniformRawEntry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The strict core margin produces an OPEN new fixed region. Removing the
closed annulus freeSize≥1 is essential; removing only freeSize>1 would not
produce the needed open neighborhood. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function Metric
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (k : Index) (c : OpenPartialHomeomorph E4 X)
  (hc : closedBall (0 : E4) 5 ⊆ c.source)

/-- The actual compact closed annulus in the original ambient chart. -/
def handleAnnulus : Set X :=
  physicalHandle k c hc '' {x : Source k | 1 ≤ freeSize k x.val}

omit [T2Space X] in
theorem isCompact_handleAnnulus : IsCompact (handleAnnulus k c hc) := by
  apply IsCompact.image _ (physicalHandle k c hc).continuous
  exact (isClosed_le continuous_const
    ((continuous_freeSize k).comp continuous_subtype_val)).isCompact

def innerHandleRegion : Set E4 := {v | sideSize k v < 1 ∧ freeSize k v < 1}

def enlargedFixedRegion (V : Set X) : Set X :=
  (V \ handleAnnulus k c hc) ∪ c '' innerHandleRegion k

include hc in
omit [T2Space X] in
private theorem innerHandleRegion_source : innerHandleRegion k ⊆ c.source := by
  intro v hv
  apply hc
  rw [mem_closedBall,dist_zero_right,norm_eq_max_sizes k v]
  exact max_le (hv.1.le.trans (by norm_num)) (hv.2.le.trans (by norm_num))

theorem isOpen_enlargedFixedRegion {V : Set X} (hV : IsOpen V) :
    IsOpen (enlargedFixedRegion k c hc V) := by
  apply (hV.sdiff (isCompact_handleAnnulus k c hc).isClosed).union
  apply c.isOpen_image_of_subset_source _ (innerHandleRegion_source k c hc)
  exact (isOpen_lt (continuous_sideSize k) continuous_const).inter
    (isOpen_lt (continuous_freeSize k) continuous_const)

omit [T2Space X] in
/-- Every point of the new region is either an old fixed point outside the
carrier or is literally a core point of this same original handle. -/
theorem enlargedFixedRegion_cases {V : Set X} {x : X}
    (hx : x ∈ enlargedFixedRegion k c hc V) :
    (x ∈ V ∧ x ∉ range (physicalHandle k c hc)) ∨
      ∃y : Source k,y ∈ core k ∧ physicalHandle k c hc y = x := by
  rcases hx with hx | ⟨v,hv,rfl⟩
  · by_cases hr : x ∈ range (physicalHandle k c hc)
    · obtain ⟨y,rfl⟩ := hr
      right
      refine ⟨y,(mem_core_iff_freeSize k y).mpr ?_,rfl⟩
      have hy : ¬1 ≤ freeSize k y.val := fun he => hx.2 ⟨y,he,rfl⟩
      exact (lt_of_not_ge hy).le
    · exact Or.inl ⟨hx.1,hr⟩
  · right
    let y : Source k := ⟨v,(mem_sourceSet_iff_sizes k v).mpr
      ⟨hv.1.le,hv.2.le.trans (by norm_num)⟩⟩
    exact ⟨y,(mem_core_iff_freeSize k y).mpr hv.2.le,rfl⟩

omit [T2Space X] in
/-- The previous protected set stays inside the new open region whenever it
avoids the actual closed annulus. -/
theorem subset_enlargedFixedRegion {D V : Set X} (hDV : D ⊆ V)
    (hDA : Disjoint D (handleAnnulus k c hc)) :
    D ⊆ enlargedFixedRegion k c hc V := by
  intro x hx
  exact Or.inl ⟨hDV hx,fun ha => (Set.disjoint_left.mp hDA) hx ha⟩

/-- A genuine strict core placement gives a neighborhood of the entire new
closed handle, including all its attaching faces. -/
theorem strict_core_image_subset_enlargedFixedRegion (V : Set X)
    (hattach : ∀v : Target k,attaching k v.val → freeSize k v.val ≤ 5 → c v.val ∈ V)
    {A : Set X}
    (hA : ∀x∈A,∃y : Source k,physicalHandle k c hc y = x ∧ freeSize k y.val < 1) :
    A ⊆ enlargedFixedRegion k c hc V := by
  intro x hx
  obtain ⟨y,rfl,hy⟩ := hA x hx
  by_cases hs : sideSize k y.val < 1
  · exact Or.inr ⟨y.val,⟨hs,hy⟩,rfl⟩
  · have ht := (inclusion k y).property
    have he : sideSize k y.val = 1 := le_antisymm
      ((mem_targetSet_iff_sideSize k y.val).mp ht) (le_of_not_gt hs)
    have hv : physicalHandle k c hc y ∈ V := hattach (inclusion k y)
      ((attaching_iff_sideSize k y.val ht).mpr he) (hy.le.trans (by norm_num))
    left
    refine ⟨hv,?_⟩
    rintro ⟨z,hz,heq⟩
    have hzy : z = y := (isClosedEmbedding_physicalHandle k c hc).injective heq
    rw [hzy] at hz
    exact hy.not_ge hz

end EdwardsKirbyUniformHandle
