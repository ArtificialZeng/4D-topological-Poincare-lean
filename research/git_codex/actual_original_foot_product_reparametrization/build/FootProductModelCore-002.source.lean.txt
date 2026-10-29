import FootProductReparamTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)

lemma footDomain_open : IsOpen (footDomain E) := E.room.base_open.prod isOpen_ball

lemma full_coordinate_local (p : footDomain E) :
    IsLocalDiffeomorphAt ICoord ICoord ∞ (actualAnnularCoordinate right e F.H) p.val := by
  have h : IsLocalDiffeomorphAt ICoord ICoord ∞ (e ∘ F.H) p.val := by
    unfold ICoord
    nth_rw 1 [modelWithCornersSelf_prod]
    nth_rw 1 [←chartedSpaceSelf_prod]
    exact E.room.local_diffeomorph p
  exact IsLocalDiffeomorphAt.comp ICoord (ℂ × ℂ) h
    ((outputNormalization right).toDiffeomorph.isLocalDiffeomorph ((e ∘ F.H) p.val))

lemma full_coordinate_open_embedding : IsOpenEmbedding
    (fun p : footDomain E => actualAnnularCoordinate right e F.H p.val) :=
  (outputNormalization right).toHomeomorph.isOpenEmbedding.comp E.room.open_embedding

lemma product_native_derivative (f : ℂ × ℂ → ℂ × ℂ) (p : ℂ × ℂ) :
    (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
      mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) f p)=fderiv ℝ f p := by
  have h : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv ICoord ICoord f p)=fderiv ℝ f p := by
    rw [mfderiv_eq_fderiv];rfl
  unfold ICoord at h
  nth_rw 1 [modelWithCornersSelf_prod] at h
  nth_rw 1 [←chartedSpaceSelf_prod] at h
  nth_rw 1 [modelWithCornersSelf_prod] at h
  nth_rw 1 [←chartedSpaceSelf_prod] at h
  exact h

lemma product_native_smooth {f : ℂ × ℂ → ℂ × ℂ} {V : Set (ℂ × ℂ)}
    (hf : ContDiffOn ℝ ∞ f V) : ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ f V := by
  have h : ContMDiffOn ICoord ICoord ∞ f V := hf.contMDiffOn
  unfold ICoord at h
  nth_rw 1 [modelWithCornersSelf_prod] at h
  nth_rw 1 [←chartedSpaceSelf_prod] at h
  nth_rw 1 [modelWithCornersSelf_prod] at h
  nth_rw 1 [←chartedSpaceSelf_prod] at h
  exact h

lemma standardFootProduct_hasFDeriv (p : ℂ × ℂ) :
    HasFDerivAt (standardFootProduct E) (standardFootLinear E) p := by
  convert! (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt (x := p)).sub_const center).prodMk
    ((centerNormal E).toContinuousLinearMap.hasFDerivAt.comp p ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt (x := p))) using 1

lemma standardFootInverse_left (p : ℂ × ℂ) : standardFootInverse E (standardFootProduct E p)=p := by
  ext <;> simp [standardFootInverse,standardFootProduct]

lemma standardFootInverse_right (p : ℂ × ℂ) : standardFootProduct E (standardFootInverse E p)=p := by
  ext <;> simp [standardFootInverse,standardFootProduct]

def standardFootDiffeomorph : Diffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞ where
  toFun := standardFootProduct E
  invFun := standardFootInverse E
  left_inv := standardFootInverse_left E
  right_inv := standardFootInverse_right E
  contMDiff_toFun := (((contDiff_fst.sub contDiff_const).prodMk
    ((centerNormal E).contDiff.comp contDiff_snd))).contMDiff
  contMDiff_invFun := (((contDiff_fst.add contDiff_const).prodMk
    ((centerNormal E).symm.contDiff.comp contDiff_snd))).contMDiff

end Poincare4D.ActualOriginalFootProduct
