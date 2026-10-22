import ActualCylinderSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRetainedCylinderGeometry
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedRetainedTorus ManifoldRelativeImmersion
open CanonicalSphereArcNormal ActualCompressionHemisphereRank
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by simp⟩
/-- The literal ORIGINAL cylDir is smooth on the actual narrow sphere band.
Normalization takes place only where the proved original sxy is nonzero. -/
theorem band_cylDir_native_smooth (a : ℝ) (ha : a<1/2) :
    ContMDiff sphereModel circleModel ∞
      (fun p : sphereBand a => CompressionSphere.cylDir p.val) := by
  have hxy : ContMDiff sphereModel IPlane ∞
      (fun p : sphereBand a => CompressionSphere.sxy p.val) :=
    original_sxy_smooth.comp (contMDiff_subtype_val (I := sphereModel) (U := sphereBand a))
  have hne : ∀ p : sphereBand a, CompressionSphere.sxy p.val≠0 := fun p =>
    CompressionSphere.sxy_ne_zero (p.property.trans ha).le
  have hz : ContMDiff sphereModel IPlane ∞
      (fun p : sphereBand a => CompressionSphere.sxy p.val /
        (‖CompressionSphere.sxy p.val‖ : ℂ)) := by
    intro p
    have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z) (CompressionSphere.sxy p.val) := contDiffAt_id
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => z / (‖z‖ : ℂ)) (CompressionSphere.sxy p.val) := by
      have he : (fun z : ℂ => z / (‖z‖ : ℂ))=(fun z : ℂ => (‖z‖)⁻¹ • z) := by
        funext z
        rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
      rw [he]
      exact ((contDiffAt_norm ℝ (hne p)).inv (norm_ne_zero_iff.mpr (hne p))).smul hi
    exact hn.comp_contMDiffAt
      (f := fun p : sphereBand a => CompressionSphere.sxy p.val) hxy.contMDiffAt
  have hc : ContMDiff sphereModel IPlane ∞
      (fun p : sphereBand a => (CompressionSphere.cylDir p.val : ℂ)) := by
    have he : (fun p : sphereBand a => (CompressionSphere.cylDir p.val : ℂ))=
        (fun p : sphereBand a => CompressionSphere.sxy p.val /
          (‖CompressionSphere.sxy p.val‖ : ℂ)) := by
      funext p
      rw [CompressionSphere.cylDir_eq (p.property.trans ha).le]
      rfl
    rw [he]
    exact hz
  exact hc.codRestrict_sphere (fun p => by simp)

/-- Smooth inverse on the literal sphereBand, into Circle × the actual height window. -/
theorem bandInverse_native_smooth (a : ℝ) (ha : a<1/2) :
    ContMDiff sphereModel (circleModel.prod 𝓘(ℝ,ℝ)) ∞ (bandInverse a) := by
  have hh : ContMDiff sphereModel 𝓘(ℝ,ℝ) ∞
      (fun p : sphereBand a => CompressionSphere.sh p.val) :=
    original_sh_smooth.comp (contMDiff_subtype_val (I := sphereModel) (U := sphereBand a))
  have hw : ContMDiff sphereModel 𝓘(ℝ,ℝ) ∞
      (fun p : sphereBand a => (⟨CompressionSphere.sh p.val,abs_lt.mp p.property⟩ : heightWindow a)) := by
    apply (ContMDiff.subtypeVal_comp_iff (heightWindow a) _).mp
    exact hh
  exact (band_cylDir_native_smooth a ha).prodMk hw

/-- This is a genuine diffeomorphism onto the original open sphere band,
with original cylDir and sh as its inverse. No global angular chart occurs. -/
def cylinderBandDiffeomorph (a : ℝ) (ha : a<1/2) :
    (Circle × heightWindow a) ≃ₘ⟮circleModel.prod 𝓘(ℝ,ℝ),sphereModel⟯ sphereBand a where
  toEquiv := { toFun := bandPoint a (by linarith)
               invFun := bandInverse a
               left_inv := bandInverse_bandPoint a ha
               right_inv := bandPoint_bandInverse a ha }
  contMDiff_toFun := bandPoint_native_smooth a (by linarith)
  contMDiff_invFun := bandInverse_native_smooth a ha

/-- Full original map embedding, obtained from the actual band diffeomorphism
followed by the genuine open-subtype inclusion. -/
theorem cylinderPoint_isEmbedding (a : ℝ) (ha : a<1/2) :
    Topology.IsEmbedding (cylinderPoint a (by linarith)) := by
  exact (IsEmbedding.subtypeVal).comp (cylinderBandDiffeomorph a ha).toHomeomorph.isEmbedding

/-- Native rank is a consequence of the actual smooth inverse identity and
open inclusion; no rank or frame success input is supplied. -/
theorem cylinderPoint_native_rank (a : ℝ) (ha : a<1/2) (q : Circle × heightWindow a) :
    Injective (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel
      (cylinderPoint a (by linarith)) q) := by
  let P := cylinderPoint a (by linarith : a<1)
  let G : CellBoundary 3 → Circle × heightWindow a := fun p =>
    if hp : p∈sphereBand a then bandInverse a ⟨p,hp⟩ else q
  have hrestrict : (fun p : sphereBand a => G p.val)=bandInverse a := by
    funext p
    dsimp only [G]
    rw [dite_eq_left p.property]
  have hlocal : ContMDiffAt sphereModel (circleModel.prod 𝓘(ℝ,ℝ)) ∞
      (fun p : sphereBand a => G p.val) (bandPoint a (by linarith) q) := by
    rw [hrestrict]
    exact (bandInverse_native_smooth a ha).contMDiffAt
  have hG := contMDiffAt_subtype_iff.mp hlocal
  have hleft : G ∘ P=id := by
    funext r
    have hr : P r∈sphereBand a := (bandPoint a (by linarith) r).property
    change (if hp : P r∈sphereBand a then bandInverse a ⟨P r,hp⟩ else q)=r
    rw [dite_eq_left hr]
    exact bandInverse_bandPoint a ha r
  have hchain := mfderiv_comp q (hG.mdifferentiableAt (by simp))
    ((cylinderPoint_native_smooth a (by linarith)).mdifferentiableAt (by simp))
  change mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) (circleModel.prod 𝓘(ℝ,ℝ)) (G ∘ P) q=_ at hchain
  rw [hleft,mfderiv_id] at hchain
  have hrecover : ∀ w, mfderiv sphereModel (circleModel.prod 𝓘(ℝ,ℝ)) G (P q)
      (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel P q w)=w :=
    fun w => (DFunLike.congr_fun hchain w).symm
  intro u v huv
  exact (hrecover u).symm.trans ((congrArg
    (mfderiv sphereModel (circleModel.prod 𝓘(ℝ,ℝ)) G (P q)) huv).trans (hrecover v))

end Poincare4D.ActualRetainedCylinderGeometry
#print axioms Poincare4D.ActualRetainedCylinderGeometry.cylinderPoint_native_rank
