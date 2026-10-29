import FootCellChartCore
import FootCircleParameterCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f g d : ℂ → X} {A B S : Set ℂ} {x y center : ℂ} {q : X}
  {F : FullDiskNormalFamily d S} {right : Bool}
  (P : IsolatedMixedPlumbing f g A B x y q)
  (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood
    center P.plumbing.radius P.plumbing.normalForm.radius right)
  (K : FootProductReparam E)

omit [T2Space X] in
lemma ambient_product_continuous : ContinuousOn (F.H ∘ K.K)
    (K.base ×ˢ ball (0:ℂ) K.radius) :=
  E.room.footTube.smooth_on.continuousOn.comp K.smooth_K.continuousOn
    (fun _ hp => E.room.product_in_tube (K.K_maps hp))

omit [T2Space X] in
lemma ambient_product_injOn : InjOn (F.H ∘ K.K) (K.base ×ˢ ball (0:ℂ) K.radius) := by
  intro p hp t ht h
  apply (standardFootDiffeomorph E).toHomeomorph.injective
  change standardFootProduct E p=standardFootProduct E t
  rw [←K.product_identity p hp,←K.product_identity t ht]
  exact congrArg (fun z => outputNormalization right (P.plumbing.normalForm.chart z)) h

omit [T2Space X] in
lemma marked_parameter_maps (L : StrictNormalCut E K) :
    MapsTo (fun p : Circle × (closedBall (0:ℂ) L.delta) =>
      (center+P.plumbing.radius*(p.1:ℂ),p.2.val)) univ (K.base ×ˢ ball (0:ℂ) K.radius) := by
  intro p _
  exact L.domain ⟨K.foot_inside (sphere_subset_closedBall
    (footCircle_sphere center P.plumbing.radius_pos p.1)),p.2.property⟩

omit [T2Space X] in
lemma marked_foot_continuous (L : StrictNormalCut E K) : Continuous (markedFootMap K L.delta) :=
  (ambient_product_continuous P E K).comp_continuous
    (((footCircle_continuous center P.plumbing.radius).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => marked_parameter_maps P E K L (mem_univ p))

lemma marked_foot_embedding (L : StrictNormalCut E K) : IsEmbedding (markedFootMap K L.delta) := by
  apply ((marked_foot_continuous P E K L).isClosedEmbedding ?_).isEmbedding
  intro p t heq
  have h := ambient_product_injOn P E K (marked_parameter_maps P E K L (mem_univ p))
    (marked_parameter_maps P E K L (mem_univ t)) heq
  exact Prod.ext (footCircle_injective center P.plumbing.radius_pos (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))

omit [T2Space X] in
lemma marked_foot_chart (L : StrictNormalCut E K) (p : Circle × (closedBall (0:ℂ) L.delta)) :
    P.plumbing.normalForm.chart (markedFootMap K L.delta p)=
      (outputNormalization right).symm (P.plumbing.radius*(p.1:ℂ),centerNormal E p.2.val) := by
  rw [markedFootMap,K.chart_product _ (marked_parameter_maps P E K L (mem_univ p))]
  simp [standardFootProduct]

omit [T2Space X] in
lemma marked_foot_zero (L : StrictNormalCut E K) (u : Circle) :
    markedFootMap K L.delta (u,⟨0,mem_closedBall_self L.pos.le⟩)=
      d (center+P.plumbing.radius*(u:ℂ)) :=
  K.ambient_zero _ (K.foot_inside (sphere_subset_closedBall
    (footCircle_sphere center P.plumbing.radius_pos u)))

omit [T2Space X] in
lemma marked_foot_range (L : StrictNormalCut E K) :
    range (markedFootMap K L.delta)=frontier (mixedCell P) ∩ ((F.H ∘ K.K) '' cutSource K L.delta) := by
  apply Subset.antisymm
  · rintro z ⟨p,rfl⟩
    have hs : (center+P.plumbing.radius*(p.1:ℂ),p.2.val)∈
        sphere center P.plumbing.radius ×ˢ closedBall (0:ℂ) L.delta :=
      ⟨footCircle_sphere center P.plumbing.radius_pos p.1,p.2.property⟩
    rw [←actual_frontier_preimage P E K L] at hs
    exact ⟨hs.2,_,hs.1,rfl⟩
  · rintro z ⟨hz,p,hp,rfl⟩
    have hs : p∈cutSource K L.delta ∩ (F.H ∘ K.K) ⁻¹' frontier (mixedCell P) := ⟨hp,hz⟩
    rw [actual_frontier_preimage P E K L] at hs
    obtain ⟨u,hu⟩ := footCircle_surjective center P.plumbing.radius_pos p.1 hs.1
    refine ⟨(u,⟨p.2,hs.2⟩),?_⟩
    change F.H (K.K (center+P.plumbing.radius*(u:ℂ),p.2))=F.H (K.K p)
    rw [hu]

theorem produce_foot_cell_attachment : Nonempty (FootCellAttachment P E K) := by
  obtain ⟨L⟩ := produce_strict_normal_cut E K
  exact ⟨{
    delta := L.delta
    delta_pos := L.pos
    delta_lt := L.lt
    normal_bound := L.bound
    closed_domain := L.domain
    cell_preimage := actual_cell_preimage P E K L
    frontier_preimage := actual_frontier_preimage P E K L
    marked_embedding := marked_foot_embedding P E K L
    marked_compact := isCompact_range (marked_foot_continuous P E K L)
    marked_chart := marked_foot_chart P E K L
    marked_zero := marked_foot_zero P E K L
    marked_range := marked_foot_range P E K L }⟩

theorem footCellAttachmentTarget_holds : footCellAttachmentTarget := by
  intro X _ _ _ _ f g d A B S x y center q P F right E K
  exact produce_foot_cell_attachment P E K

end Poincare4D.ActualOriginalFootCell
#print axioms Poincare4D.ActualOriginalFootCell.footCellAttachmentTarget_holds
