import DifferentialGeometry.Topology.Attachment.MappingCylinder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.ConnellyExpandedRegions
open DifferentialGeometry.Topology
variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- Signed original Connelly f in [-1,0] becomes the literal attached-cylinder
inequality u <= -f(b), where u in [0,1] is the existing MappingCylinder height. -/
def expandedRegion (e : C(B,X)) (a : B → ℝ) : Set (MappingCylinder e) :=
  range (mappingCylinderOriginal e) ∪
    (mappingCylinderProduct e) '' {p : B×I | (p.2:ℝ) ≤ -a p.1}

theorem original_mem (e : C(B,X)) (a : B→ℝ) (x : X) :
    mappingCylinderOriginal e x ∈ expandedRegion e a :=
  Or.inl ⟨x,rfl⟩

theorem product_mem_iff (e : C(B,X)) (he : IsClosedEmbedding e)
    (a : B→ℝ) (ha : ∀b,a b≤0) (p : B×I) :
    mappingCylinderProduct e p ∈ expandedRegion e a ↔ (p.2:ℝ)≤-a p.1 := by
  constructor
  · rintro (⟨x,hx⟩ | ⟨q,hq,hqp⟩)
    · have hzero := ((mappingCylinder_product_eq_original_iff e p x).mp hx.symm).1
      have hval : (p.2:ℝ)=0 := congrArg (fun t:I => (t:ℝ)) hzero
      rw [hval]
      exact neg_nonneg.mpr (ha p.1)
    · exact (isClosedEmbedding_mappingCylinderProduct e he).injective hqp ▸ hq
  · intro hp
    exact Or.inr ⟨p,hp,rfl⟩

theorem expandedRegion_isClosed (e : C(B,X)) (he : IsClosedEmbedding e)
    (a : B→ℝ) (ha : Continuous a) : IsClosed (expandedRegion e a) :=
  (isClosedEmbedding_mappingCylinderOriginal e).isClosed_range.union
    ((isClosedEmbedding_mappingCylinderProduct e he).isClosedMap _
      (isClosed_le (continuous_subtype_val.comp continuous_snd)
        (ha.neg.comp continuous_fst)))

theorem expandedRegion_antitone (e : C(B,X)) {a c:B→ℝ}
    (hca : ∀b,c b≤a b) : expandedRegion e a ⊆ expandedRegion e c := by
  rintro z (hz | ⟨p,hp,rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨p,hp.trans (neg_le_neg (hca p.1)),rfl⟩

theorem expandedRegion_zero (e : C(B,X)) :
    expandedRegion e (fun _=>0)=range (mappingCylinderOriginal e) := by
  apply subset_antisymm
  · rintro z (hz | ⟨p,hp,rfl⟩)
    · exact hz
    · have ht : p.2=0 := Subtype.ext (le_antisymm (by simpa using hp) p.2.property.1)
      refine ⟨e p.1,?_⟩
      rw [show p=(p.1,(0:I)) from Prod.ext rfl ht]
      exact (mappingCylinder_seam e p.1).symm
  · intro z hz
    exact Or.inl hz

theorem expandedRegion_neg_one (e : C(B,X)) :
    expandedRegion e (fun _=>-1)=univ := by
  apply eq_univ_iff_forall.mpr
  intro z
  obtain ⟨q,rfl⟩ := Quot.exists_rep z
  cases q with
  | inl p => exact Or.inr ⟨p,by simpa using p.2.property.2,rfl⟩
  | inr x => exact original_mem e _ x

/-- Changing the height function only adds/removes points over bases where
it actually changes. Original X is retained at every stage. -/
theorem difference_subset_changed_fibers (e : C(B,X)) (a c:B→ℝ) :
    expandedRegion e c \ expandedRegion e a ⊆
      (mappingCylinderProduct e) '' {p:B×I | c p.1 ≠ a p.1} := by
  rintro z ⟨hz,hnot⟩
  rcases hz with hz | ⟨p,hp,rfl⟩
  · exact False.elim (hnot (Or.inl hz))
  · refine ⟨p,?_,rfl⟩
    intro heq
    apply hnot
    refine Or.inr ⟨p,?_,rfl⟩
    change (p.2:ℝ) ≤ -c p.1 at hp
    change (p.2:ℝ) ≤ -a p.1
    simpa only [heq] using hp

/-- Physical marked sets are tracked by the ACTUAL canonical retract, not by
assuming a future global collar or an identity on each physical end. -/
def markedRegion (e:C(B,X)) (E:Set X) (a:B→ℝ) : Set (MappingCylinder e) :=
  expandedRegion e a ∩ (mappingCylinderRetract e) ⁻¹' E

theorem original_mem_markedRegion_iff (e:C(B,X)) (E:Set X) (a:B→ℝ) (x:X) :
    mappingCylinderOriginal e x ∈ markedRegion e E a ↔ x∈E := by
  exact ⟨fun h=>h.2,fun h=>⟨original_mem e a x,h⟩⟩

theorem product_mem_markedRegion_iff (e:C(B,X)) (he:IsClosedEmbedding e)
    (E:Set X) (a:B→ℝ) (ha:∀b,a b≤0) (p:B×I) :
    mappingCylinderProduct e p ∈ markedRegion e E a ↔
      (p.2:ℝ)≤-a p.1 ∧ e p.1∈E := by
  change (mappingCylinderProduct e p∈expandedRegion e a ∧ e p.1∈E) ↔ _
  rw [product_mem_iff e he a ha p]

/-- For compact actual B, the closure of EVERY stage change lies in the SAME
compact whole added cylinder. No compactness of X or global support is assumed. -/
theorem compact_closure_difference [CompactSpace B] (e:C(B,X))
    (he:IsClosedEmbedding e) (a c:B→ℝ) :
    IsCompact (closure (expandedRegion e c \ expandedRegion e a)) := by
  have hsub : expandedRegion e c \ expandedRegion e a ⊆ range (mappingCylinderProduct e) :=
    (difference_subset_changed_fibers e a c).trans (image_subset_range _ _)
  have hcompact : IsCompact (range (mappingCylinderProduct e)) :=
    isCompact_range (mappingCylinderProduct e).continuous
  exact hcompact.of_isClosed_subset isClosed_closure
    ((isClosedEmbedding_mappingCylinderProduct e he).isClosed_range.closure_subset_iff.mpr hsub)

/-- The original boundary is tracked pointwise throughout Connelly's pushes.
This graph law, in addition to the image epigraph, is essential for extracting
a collar of the ORIGINAL e rather than of an unrelated new parametrization. -/
def graphPoint (e:C(B,X)) (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0) (b:B) : MappingCylinder e :=
  mappingCylinderProduct e (b,⟨-a b,neg_nonneg.mpr (ha b).2,by linarith [(ha b).1]⟩)

theorem graphPoint_mem (e:C(B,X)) (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0) (b:B) :
    graphPoint e a ha b∈expandedRegion e a := Or.inr ⟨_,by change -a b ≤ -a b; exact le_rfl,rfl⟩

theorem continuous_graphPoint (e:C(B,X)) (a:B→ℝ) (ha:∀b,a b∈Icc (-1 : ℝ) 0)
    (hcont:Continuous a) : Continuous (graphPoint e a ha) :=
  (mappingCylinderProduct e).continuous.comp
    (continuous_id.prodMk (hcont.neg.subtype_mk _))

theorem graphPoint_zero (e:C(B,X)) (b:B) :
    graphPoint e (fun _=>0) (fun _=>by norm_num) b=mappingCylinderOriginal e (e b) := by
  have ht : (⟨-(0:ℝ),by norm_num,by norm_num⟩:I)=0 := Subtype.ext (by simp)
  change mappingCylinderProduct e (b,⟨-(0:ℝ),by norm_num,by norm_num⟩)=_
  rw [ht,mappingCylinder_seam]

theorem graphPoint_neg_one (e:C(B,X)) (b:B) :
    graphPoint e (fun _=>-1) (fun _=>by norm_num) b=mappingCylinderProduct e (b,1) := by
  change mappingCylinderProduct e (b,⟨-(-1:ℝ),by norm_num,by norm_num⟩)=mappingCylinderProduct e (b,1)
  have ht : (⟨-(-1:ℝ),by norm_num,by norm_num⟩:I)=1 := Subtype.ext (by norm_num)
  rw [ht]


end Poincare4D.ConnellyExpandedRegions
