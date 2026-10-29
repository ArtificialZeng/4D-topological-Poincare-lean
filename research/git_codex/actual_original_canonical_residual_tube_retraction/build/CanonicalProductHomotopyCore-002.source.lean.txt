import CanonicalSubtubeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
variable {outer : ℝ} {ι : Type} {W : Set ℂ}
variable (P : PlanarHoles outer ι) (C : PlanarStrongCollarV2 P W) (rho : ℝ)

/-- Literal strong homotopy on the WHOLE normalized product, at EVERY time. -/
def collarProductHomotopy : I × (planarCollar P C.delta ×ˢ ball (0:ℂ) rho) →
    (planarCollar P C.delta ×ˢ ball (0:ℂ) rho) := fun p =>
  ⟨((C.homotopy (p.1,⟨p.2.val.1,p.2.property.1⟩)).val,(1-(p.1:ℝ)) • p.2.val.2),by
    constructor
    · exact (C.homotopy (p.1,⟨p.2.val.1,p.2.property.1⟩)).property
    · have hn : ‖(1-(p.1:ℝ)) • p.2.val.2‖≤‖p.2.val.2‖ := by
        rw [norm_real_smul_nonneg _ (sub_nonneg.mpr p.1.property.2)]
        nlinarith [norm_nonneg p.2.val.2,p.1.property.1]
      have hw : ‖p.2.val.2‖<rho := by
        simpa only [mem_ball,dist_zero_right] using p.2.property.2
      simpa only [mem_ball,dist_zero_right] using hn.trans_lt hw⟩

lemma collar_product_continuous : Continuous (collarProductHomotopy P C rho) := by
  have hz : Continuous (fun p : I × (planarCollar P C.delta ×ˢ ball (0:ℂ) rho) => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hw : Continuous (fun p : I × (planarCollar P C.delta ×ˢ ball (0:ℂ) rho) => p.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : I × (planarCollar P C.delta ×ˢ ball (0:ℂ) rho) => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hfirst : Continuous (fun p : I × (planarCollar P C.delta ×ˢ ball (0:ℂ) rho) =>
      C.homotopy (p.1,⟨p.2.val.1,p.2.property.1⟩)) :=
    C.homotopy_continuous.comp (continuous_fst.prodMk (hz.subtype_mk (fun p => p.2.property.1)))
  exact ((continuous_subtype_val.comp hfirst).prodMk ((continuous_const.sub ht).smul hw)).subtype_mk _

lemma collar_product_zero (p : planarCollar P C.delta ×ˢ ball (0:ℂ) rho) :
    collarProductHomotopy P C rho (0,p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · change (C.homotopy (0,⟨p.val.1,p.property.1⟩)).val=p.val.1
    exact congrArg Subtype.val (C.homotopy_zero ⟨p.val.1,p.property.1⟩)
  · change (1-(0:ℝ)) • p.val.2=p.val.2
    simp

lemma collar_product_one (p : planarCollar P C.delta ×ˢ ball (0:ℂ) rho) :
    (collarProductHomotopy P C rho (1,p)).val=((C.retract ⟨p.val.1,p.property.1⟩).val,0) := by
  apply Prod.ext
  · exact C.homotopy_one ⟨p.val.1,p.property.1⟩
  · change (1-(1:ℝ)) • p.val.2=0
    simp

lemma collar_product_fixed (t : I) (p : planarCollar P C.delta ×ˢ ball (0:ℂ) rho)
    (hz : p.val.1∈planarResidual P) (hw : p.val.2=0) :
    collarProductHomotopy P C rho (t,p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · exact C.homotopy_fixed t ⟨p.val.1,hz⟩
  · change (1-(t:ℝ)) • p.val.2=p.val.2
    simp only [hw,smul_zero]

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.collar_product_continuous
#print axioms Poincare4D.ActualCanonicalResidualTubes.collar_product_fixed
