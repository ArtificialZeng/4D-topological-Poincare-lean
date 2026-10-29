import OpenAttachingWindowTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ActualOriginalAttachingCollar

lemma strictToClosed_embedding (eps eta : ℝ) :
    IsEmbedding (@strictToClosed eps eta) := by
  exact Topology.IsEmbedding.id.prodMap
    ((Topology.IsEmbedding.inclusion (show Ioo (-eps) eps⊆Icc (-eps) eps from Ioo_subset_Icc_self)).prodMap
      (Topology.IsEmbedding.inclusion (show ball (0:ℂ) eta⊆closedBall (0:ℂ) eta from ball_subset_closedBall)))

def closedParameterValues {eps eta : ℝ} (p : CollarParameters eps eta) : Circle × ℝ × ℂ :=
  (p.1,p.2.1.val,p.2.2.val)

def strictClosedParameters (eps eta : ℝ) : Set (CollarParameters eps eta) :=
  {p | p.2.1.val∈Ioo (-eps) eps ∧ p.2.2.val∈ball (0:ℂ) eta}

lemma closedParameterValues_embedding (eps eta : ℝ) :
    IsEmbedding (@closedParameterValues eps eta) :=
  Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal)

lemma strictToClosed_range (eps eta : ℝ) : range (@strictToClosed eps eta)=strictClosedParameters eps eta := by
  apply Subset.antisymm
  · rintro p ⟨q,rfl⟩
    exact ⟨q.2.1.property,q.2.2.property⟩
  · intro p hp
    exact ⟨(p.1,⟨p.2.1.val,hp.1⟩,⟨p.2.2.val,hp.2⟩),rfl⟩

lemma strictClosedParameters_values (eps eta : ℝ) :
    closedParameterValues '' strictClosedParameters eps eta=
      (univ : Set Circle) ×ˢ (Ioo (-eps) eps ×ˢ ball (0:ℂ) eta) := by
  apply Subset.antisymm
  · rintro p ⟨q,hq,rfl⟩
    exact ⟨mem_univ _,hq⟩
  · rintro ⟨u,t,w⟩ ⟨_,ht,hw⟩
    exact ⟨(u,⟨t,⟨ht.1.le,ht.2.le⟩⟩,⟨w,ball_subset_closedBall hw⟩),⟨ht,hw⟩,rfl⟩

lemma closure_strictClosedParameters {eps eta : ℝ} (he : 0<eps) (hn : 0<eta) :
    closure (strictClosedParameters eps eta)=univ := by
  rw [(closedParameterValues_embedding eps eta).closure_eq_preimage_closure_image,
    strictClosedParameters_values,closure_prod_eq,closure_prod_eq,closure_univ,
    closure_Ioo (by linarith : -eps≠eps),closure_ball (0:ℂ) hn.ne']
  apply eq_univ_of_forall
  intro p
  exact ⟨mem_univ _,p.2.1.property,p.2.2.property⟩

end Poincare4D.ActualOriginalOpenWindows
