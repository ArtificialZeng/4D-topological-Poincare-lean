import Poincare4DModern.Core.BKKPR15_16Stage4V3FullLocal_NonVacuity4D
import Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2

/-! The actual model neighborhood may include its attaching region,
but its carrier away from that region and its entire fresh dual
lie in the interior of a control-small set disjoint from the exterior
outer half. All inequalities use the raw collar chart, not set
containment of a conjectural grope. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private def nvV3RawCollar (p : outerCollarAnnulus) : Euc4 :=
  euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1)

private lemma nvV3RawCollar_base_norm (p : outerCollarAnnulus) :
    ‖euc4FstCLM (nvV3RawCollar p)‖ = 2*‖p.1.1.1‖ := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]

private lemma nvV3RawCollar_normal_norm (p : outerCollarAnnulus) :
    ‖euc4SndCLM (nvV3RawCollar p)‖ ≤ 1 := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact mem_closedBall_zero_iff.mp p.1.2.2

private lemma nvV3RawCollar_dom (p : outerCollarAnnulus) :
    nvV3RawCollar p ∈ modelBaseDomA3 := by
  have hlo : (1/4:ℝ)≤‖p.1.1.1‖ := p.2
  exact ⟨by rw [nvV3RawCollar_base_norm];linarith,
    (nvV3RawCollar_normal_norm p).trans_lt (by norm_num)⟩

/-- The strict outward half of this actual collar avoids the whole
concrete height-two grope. -/
theorem nvV3_model_outerHalf_disjoint :
    Disjoint euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier
      (nvV3OuterCollar.collarMap '' outerCollarOuterHalf) := by
  rw [disjoint_left]
  rintro z hz ⟨p,hp,rfl⟩
  rw [nvV3OuterCollar_exact] at hz
  have hnorm : 1 < ‖euc4FstCLM (nvV3RawCollar p)‖ := by
    rw [nvV3RawCollar_base_norm]
    have h : (1/2:ℝ)<‖p.1.1.1‖ := hp
    linarith
  exact genusOneBaseMapA3_avoids_grope_of_outside_handle
    (nvV3RawCollar_dom p) ((by norm_num : (1/16:ℝ)<1).trans hnorm)
    (Or.inl hnorm) hz

/-- Contact with the CLOSED outward half occurs only at the prescribed
attaching region. Thus every other point can be in the interior of a
neighborhood still excluding the entire strict outward half. -/
theorem nvV3_model_closedHalf_inter_boundary :
    euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier ∩
      (nvV3OuterCollar.collarMap '' outerCollarClosedHalf) ⊆
      range genusOneBaseBoundaryA3.map := by
  rintro z ⟨hG,⟨p,hp,rfl⟩⟩
  have hge : (1/2:ℝ) ≤ ‖p.1.1.1‖ := hp
  have heq : ‖p.1.1.1‖ = 1/2 := by
    by_contra hh
    have hgt : (1/2:ℝ)<‖p.1.1.1‖ := lt_of_le_of_ne hge (Ne.symm hh)
    exact disjoint_left.mp nvV3_model_outerHalf_disjoint hG ⟨p,hgt,rfl⟩
  have hnorm : ‖(2:ℝ) • p.1.1.1‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),heq]
    norm_num
  let q : attachingRegion :=
    ⟨(⟨(2:ℝ) • p.1.1.1,mem_closedBall_zero_iff.mpr hnorm.le⟩,p.1.2),
      mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine ⟨q,?_⟩
  rw [nvV3OuterCollar_exact]
  rfl

/-- The actual full frame of the concrete dual and the nonboundary
grope fit in the interior of one uniformly control-small neighborhood,
while the attaching region is retained and the outer collar is excluded.
The control map is the proper radial shell map, identically zero on
the chosen sufficiently large compact model ball. -/
theorem exists_nvV3_model_neighborhood
    (D : CInfFramedSphere Euc4 ∅)
    (hD : Disjoint (range D.framing) (range nvV3OuterCollar.collarMap)) :
    ∃ (R : ℝ) (N : Set Euc4), 0<R ∧
      (∀ ε : ControlRadius, HasControlDiameter (shellControlAt R) ε N) ∧
      euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier ⊆ N ∧
      euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier \
        range genusOneBaseBoundaryA3.map ⊆ interior N ∧
      range D.framing ⊆ interior N ∧
      Disjoint N (nvV3OuterCollar.collarMap '' outerCollarOuterHalf) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  obtain ⟨R₀,hR₀⟩ := (isCompact_range D.framing.continuous).isBounded.subset_ball (0:Euc4)
  let R := max 3 R₀
  have hR : 0<R := (by norm_num : (0:ℝ)<3).trans_le (le_max_left _ _)
  let U := nvV3OuterCollar.collarMap '' outerCollarOuterHalf
  let C := nvV3OuterCollar.collarMap '' outerCollarClosedHalf
  let N := closedBall (0:Euc4) R \ U
  have hC : IsClosed C :=
    (isCompact_outerCollarClosedHalf.image nvV3OuterCollar.isEmbedding.continuous).isClosed
  have hUC : U ⊆ C := image_mono (fun p hp => (show (1/2:ℝ)<‖p.1.1.1‖ from hp).le)
  have hGropeBall : euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier ⊆ ball 0 R :=
    euclideanHeight2ModelGrope_A3_carrier_subset_ball_two.trans
      (ball_subset_ball ((by norm_num : (2:ℝ)≤3).trans (le_max_left _ _)))
  have hDualBall : range D.framing ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_right _ _))
  have hOpenSub : ball (0:Euc4) R ∩ Cᶜ ⊆ interior N := by
    apply interior_maximal ?_ (isOpen_ball.inter hC.isOpen_compl)
    intro z hz
    exact ⟨ball_subset_closedBall hz.1,fun h => hz.2 (hUC h)⟩
  refine ⟨R,N,hR,fun ε => hasControlDiameter_shellControlAt_of_subset_closedBall ε diff_subset,
    ?_,?_,?_,?_⟩
  · intro z hz
    exact ⟨ball_subset_closedBall (hGropeBall hz),fun h => disjoint_left.mp nvV3_model_outerHalf_disjoint hz h⟩
  · intro z hz
    exact hOpenSub ⟨hGropeBall hz.1,fun h => hz.2 (nvV3_model_closedHalf_inter_boundary ⟨hz.1,h⟩)⟩
  · intro z hz
    exact hOpenSub ⟨hDualBall hz,fun h => disjoint_left.mp hD hz (image_subset_range _ _ h)⟩
  · exact disjoint_left.mpr fun z hz hu => hz.2 hu

#print axioms nvV3_model_closedHalf_inter_boundary
#print axioms exists_nvV3_model_neighborhood
end Poincare4DModern.Core
