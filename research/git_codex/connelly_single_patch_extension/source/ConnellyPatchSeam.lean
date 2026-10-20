import ConnellyPatchCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellySinglePatchExtension
open DifferentialGeometry.Topology ConnellyFiberPush ConnellyLocalAdjoinedCollar
open ConnellyExpandedRegions

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {K : Set B}
variable (e : C(B,X)) (h : C(K×I,X)) (hzero : ∀b:K,h (b,0)=e b.val)

/-- The actual open local-H patch lies in the interior of its actual closed range. -/
theorem adjoined_patch_mem_interior (he : IsEmbedding e)
    (hboundary : ∀ q : K×I,h q∈range e ↔q.2=0)
    (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
    (hopen : IsOpen (h '' {q : K × I | q.1.val ∈ U ∧ (q.2 : ℝ) < 1}))
    (q : K×SignedInterval) (hqU : q.1.val∈U) (hqt : (q.2:ℝ)<1) :
    adjoinedCollar e h hzero q∈interior (range (adjoinedCollar e h hzero)) := by
  have ho := isOpen_adjoinedCollar_patch e h hzero he hboundary U hU hUK hopen
  exact interior_maximal (image_subset_range _ _) ho ⟨q,⟨hqU,hqt⟩,rfl⟩

/-- Every true seam point has zero cutoff or is on the fixed top slice. -/
theorem seam_zero_or_top (he : IsEmbedding e)
    (hboundary : ∀ q : K×I,h q∈range e ↔q.2=0)
    (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
    (hopen : IsOpen (h '' {q : K × I | q.1.val ∈ U ∧ (q.2 : ℝ) < 1}))
    (l : B→ℝ) (hsupport : ∀b,b∉U→l b=0) (q : K×SignedInterval)
    (hq : adjoinedCollar e h hzero q∉interior (range (adjoinedCollar e h hzero))) :
    l q.1.val=0 ∨ (q.2:ℝ)=1 := by
  by_cases hb : q.1.val∈U
  · right
    have hnot : ¬(q.2:ℝ)<1 := fun ht =>
      hq (adjoined_patch_mem_interior e h hzero he hboundary U hU hUK hopen q hb ht)
    exact le_antisymm q.2.property.2 (le_of_not_gt hnot)
  · exact Or.inl (hsupport _ hb)

/-- Identity of the explicit affine stretch at every actual seam point is derived. -/
theorem stretch_fixes_seam (he : IsEmbedding e)
    (hboundary : ∀ q : K×I,h q∈range e ↔q.2=0)
    (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
    (hopen : IsOpen (h '' {q : K × I | q.1.val ∈ U ∧ (q.2 : ℝ) < 1}))
    (a l : B→ℝ) (ha : ∀b,a b∈Icc (-1:ℝ) 0)
    (hsupport : ∀b,b∉U→l b=0) (q : K×SignedInterval)
    (hq : adjoinedCollar e h hzero q∉interior (range (adjoinedCollar e h hzero))) :
    stretch (a q.1.val) (l q.1.val) (q.2:ℝ)=(q.2:ℝ) := by
  rcases seam_zero_or_top e h hzero he hboundary U hU hUK hopen l hsupport q hq with hb|ht
  · rw [hb]
    exact stretch_zero _ _ (ha _).2
  · rw [ht,stretch_top]

/-- Original and lowered expanded regions agree off the interior of the real H range.
Any added negative-cylinder point has changed base in U and is therefore in that interior. -/
theorem expandedRegions_outside_agree (he : IsClosedEmbedding e)
    (hboundary : ∀ q : K×I,h q∈range e ↔q.2=0)
    (U : Set B) (hU : IsOpen U) (hUK : U⊆K)
    (hopen : IsOpen (h '' {q : K × I | q.1.val ∈ U ∧ (q.2 : ℝ) < 1}))
    (a l : B→ℝ) (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
    (hsupport : ∀b,b∉U→l b=0) (w : MappingCylinder e)
    (hw : w∉interior (range (adjoinedCollar e h hzero))) :
    w∈expandedRegion e a ↔w∈expandedRegion e (fun b=>lowered (a b) (l b)) := by
  constructor
  · intro hwS
    exact expandedRegion_antitone e (fun b=>lowered_le _ _ (ha b).1 (hl b).1) hwS
  · intro hc
    by_contra hnot
    obtain ⟨q,hchanged,hqw⟩ :=
      difference_subset_changed_fibers e a (fun b=>lowered (a b) (l b)) ⟨hc,hnot⟩
    have hqU : q.1∈U := by
      by_contra hn
      apply hchanged
      rw [hsupport _ hn,lowered_zero]
    let q' : K×I := (⟨q.1,hUK hqU⟩,q.2)
    have hH : adjoinedCollar e h hzero (negativePoint q')=w :=
      (adjoinedMap_negativePoint e h q').trans hqw
    apply hw
    rw [←hH]
    apply adjoined_patch_mem_interior e h hzero he.isEmbedding hboundary U hU hUK hopen
    · exact hqU
    · change -(q.2:ℝ)<1
      linarith [q.2.property.1]

end Poincare4D.ConnellySinglePatchExtension
