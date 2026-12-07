import Poincare4DModern.Core.BKKPR15_16_A3_EuclideanHeight2Model4D
import Poincare4DModern.Core.BKKPR15_16Stage3CarrierInterior4D

/-! The actual smooth outer collar of the explicit genus-one model root.
The original base coordinate is twice the collar coordinate, on the
whole closed annulus. The old inward end and the hole-side outer end
are both fully framed chart patches, not just core annuli. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

def nvV3CollarExt : Euc4 → Euc4 :=
  genusOneBaseMapA3 ∘ affDisc4D 0 2

def nvV3CollarDom : Set Euc4 := affDisc4D 0 2 ⁻¹' modelBaseDomA3

lemma nvV3CollarDom_open : IsOpen nvV3CollarDom :=
  isOpen_modelBaseDomA3.preimage (contDiff_affDisc4D 0 2).continuous

lemma nvV3CollarDom_criterion (z : Euc4) :
    z ∈ nvV3CollarDom ↔ (1/64:ℝ)<‖euc4FstCLM z‖ ∧ ‖euc4SndCLM z‖ < 3/2 := by
  change affDisc4D 0 2 z ∈ modelBaseDomA3 ↔ _
  change (1/32:ℝ)<‖(euc4ToEuc2Prod (affDisc4D 0 2 z)).1‖ ∧
    ‖(euc4ToEuc2Prod (affDisc4D 0 2 z)).2‖<3/2 ↔ _
  unfold affDisc4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  change ((1/32:ℝ)<2*‖euc4FstCLM z‖ ∧ ‖euc4SndCLM z‖<3/2) ↔ _
  constructor <;> intro h <;> exact ⟨by linarith [h.1], h.2⟩

lemma nvV3CollarExt_cd : ContDiffOn ℝ ∞ nvV3CollarExt nvV3CollarDom :=
  genusOneBaseA3_smooth.comp (contDiff_affDisc4D 0 2).contDiffOn (fun _ hz => hz)

lemma nvV3CollarExt_reg (z : Euc4) (hz : z ∈ nvV3CollarDom) :
    Function.Bijective (fderiv ℝ nvV3CollarExt z) := by
  unfold nvV3CollarExt
  rw [fderiv_comp z
    ((genusOneBaseA3_smooth.contDiffAt (isOpen_modelBaseDomA3.mem_nhds hz)).differentiableAt (by simp))
    ((contDiff_affDisc4D 0 2).differentiable (by simp) _)]
  exact (genusOneBaseA3_bijective_fderiv _ hz).comp
    (affDisc4D_bijective_fderiv 0 (by norm_num) _)

lemma nvV3CollarExt_inj : InjOn nvV3CollarExt nvV3CollarDom := by
  intro x hx y hy h
  have hL : LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) :=
    affDisc4D_leftInv 0 (by norm_num)
  exact hL.injective (genusOneBaseA3_injOn hx hy h)

lemma nvV3CollarDom_contains (p : outerCollarAnnulus) :
    handleToEuc4 p.1 ∈ nvV3CollarDom := by
  rw [nvV3CollarDom_criterion]
  have hn : (1/4:ℝ)≤‖(p.1.1:Euc2)‖ := p.2
  have hv : ‖(p.1.2:Euc2)‖≤1 := mem_closedBall_zero_iff.mp p.1.2.2
  change (1/64:ℝ)<‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1.1,p.1.2.1))).1‖ ∧
    ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1.1,p.1.2.1))).2‖<3/2
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨by linarith,by linarith⟩

lemma nvV3CollarDom_bdy (p : attachingRegion) :
    handleToEuc4 p.1 ∈ nvV3CollarDom := by
  apply nvV3CollarDom_contains
    ⟨p.1,by change (1/4:ℝ)≤‖(p.1.1:Euc2)‖;rw [mem_sphere_zero_iff_norm.mp p.2];norm_num⟩

def nvV3OuterBoundary : FramedDiskBoundary Euc4 ∅ where
  map := fun p => nvV3CollarExt (handleToEuc4 p.1)
  isEmbedding := by
    have hCont : Continuous (fun p : attachingRegion => nvV3CollarExt (handleToEuc4 p.1)) :=
      nvV3CollarExt_cd.continuousOn.comp_continuous
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) nvV3CollarDom_bdy
    have hcp : CompactSpace StandardHandle := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
      infer_instance
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    apply (hCont.isClosedEmbedding ?_).isEmbedding
    intro p q heq
    exact Subtype.ext (isEmbedding_handleToEuc4.injective
      (nvV3CollarExt_inj (nvV3CollarDom_bdy p) (nvV3CollarDom_bdy q) heq))
  disjoint_obstacle := disjoint_empty _

/-- Model collar is an actual embedding with open thick interior. -/
def nvV3OuterCollar : OuterWhitneyCollar4D genusOneBaseBoundaryA3 nvV3OuterBoundary where
  hK_sub := Subset.rfl
  collarMap := fun p => nvV3CollarExt (handleToEuc4 p.1)
  isEmbedding := by
    have hCont : Continuous (fun p : outerCollarAnnulus => nvV3CollarExt (handleToEuc4 p.1)) :=
      nvV3CollarExt_cd.continuousOn.comp_continuous
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) nvV3CollarDom_contains
    have hcp : CompactSpace StandardHandle := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
      infer_instance
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).norm)).isCompact
    apply (hCont.isClosedEmbedding ?_).isEmbedding
    intro p q heq
    exact Subtype.ext (isEmbedding_handleToEuc4.injective
      (nvV3CollarExt_inj (nvV3CollarDom_contains p) (nvV3CollarDom_contains q) heq))
  isOpen_collarInt := by
    let U : Set Euc4 := {z | (1/4:ℝ)<‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖<1 ∧ ‖euc4SndCLM z‖<1}
    have hU : IsOpen U := (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
    have hsub : U ⊆ nvV3CollarDom := fun z hz => (nvV3CollarDom_criterion z).mpr
      ⟨by linarith [hz.1],by linarith [hz.2.2]⟩
    have hImg : (fun p : outerCollarAnnulus => nvV3CollarExt (handleToEuc4 p.1)) ''
        {p : outerCollarAnnulus | (1/4:ℝ)<‖(p.1.1:Euc2)‖ ∧ ‖(p.1.1:Euc2)‖<1 ∧ ‖(p.1.2:Euc2)‖<1}
        = nvV3CollarExt '' U := by
      ext x; constructor
      · rintro ⟨p,hp,rfl⟩
        refine ⟨handleToEuc4 p.1,?_,rfl⟩
        change (1/4:ℝ)<‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ ∧
          ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖<1 ∧
          ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖<1 
        unfold handleToEuc4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hp
      · rintro ⟨z,hz,rfl⟩
        let u : ClosedD2 := ⟨euc4FstCLM z,mem_closedBall_zero_iff.mpr hz.2.1.le⟩
        let v : ClosedD2 := ⟨euc4SndCLM z,mem_closedBall_zero_iff.mpr hz.2.2.le⟩
        let p : outerCollarAnnulus := ⟨(u,v),hz.1.le⟩
        refine ⟨p,hz,?_⟩
        change nvV3CollarExt (euc2ProdToEuc4 (euc4ToEuc2Prod z)) = _
        rw [euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hImg]
    exact stage3_isOpen_image_of_regular_map hU ((nvV3CollarExt_cd.mono hsub).contMDiffOn)
      (fun z hz => by simpa [chartAt_self_eq] using nvV3CollarExt_reg z (hsub hz))
  seam_eq := by
    intro p
    -- The boundary chart is precisely the base chart on the unit circle.
    change genusOneBaseMapA3 (affDisc4D 0 2
      (euc2ProdToEuc4 ((1/2:ℝ) • p.1.1.1,p.1.2.1))) =
      genusOneBaseMapA3 (euc2ProdToEuc4 (p.1.1.1,p.1.2.1))
    unfold affDisc4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,smul_smul,
      show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  outer_eq := fun _ => rfl
  disjoint_K := disjoint_empty _

/-- The model collar's entire closed annulus has a genuine regular smooth
extension, exactly the same base chart which appears in the root model. -/
theorem nvV3OuterCollar_exact (p : outerCollarAnnulus) :
    nvV3OuterCollar.collarMap p =
      genusOneBaseMapA3 (euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1)) := by
  change genusOneBaseMapA3 (affDisc4D 0 2 (euc2ProdToEuc4 (p.1.1.1,p.1.2.1))) = _
  unfold affDisc4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,zero_add]

#print axioms nvV3OuterCollar
#print axioms nvV3CollarExt_reg
#print axioms nvV3OuterCollar_exact
end Poincare4DModern.Core
