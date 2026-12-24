import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointSchur5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact determinants for the cap derivative blocks and the transverse
horizontal block in the adapted guide coordinate split. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

private theorem step3_det_upperBlock
    (P B Q : Euc 2 →ₗ[ℝ] Euc 2) :
    LinearMap.det ((P.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
      B.comp (LinearMap.snd ℝ (Euc 2) (Euc 2))).prod
      (Q.comp (LinearMap.snd ℝ (Euc 2) (Euc 2)))) =
      LinearMap.det P*LinearMap.det Q := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T := (P.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
      B.comp (LinearMap.snd ℝ (Euc 2) (Euc 2))).prod
      (Q.comp (LinearMap.snd ℝ (Euc 2) (Euc 2)))
  change LinearMap.det T = _
  rw [← LinearMap.det_toMatrix (b.prod b),←LinearMap.det_toMatrix b P,←LinearMap.det_toMatrix b Q]
  have hM : LinearMap.toMatrix (b.prod b) (b.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix b b P) (LinearMap.toMatrix b b B) 0
        (LinearMap.toMatrix b b Q) := by
    ext (i|i) (j|j) <;> simp [T,LinearMap.toMatrix]
  rw [hM,Matrix.det_fromBlocks_zero₂₁]

private theorem step3_det_lowerBlock
    (P K Q : Euc 2 →ₗ[ℝ] Euc 2) :
    LinearMap.det ((P.comp (LinearMap.fst ℝ (Euc 2) (Euc 2))).prod
      (K.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
       Q.comp (LinearMap.snd ℝ (Euc 2) (Euc 2)))) =
      LinearMap.det P*LinearMap.det Q := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T := (P.comp (LinearMap.fst ℝ (Euc 2) (Euc 2))).prod
      (K.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
       Q.comp (LinearMap.snd ℝ (Euc 2) (Euc 2)))
  change LinearMap.det T = _
  rw [←LinearMap.det_toMatrix (b.prod b),←LinearMap.det_toMatrix b P,←LinearMap.det_toMatrix b Q]
  have hM : LinearMap.toMatrix (b.prod b) (b.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix b b P) 0 (LinearMap.toMatrix b b K)
        (LinearMap.toMatrix b b Q) := by
    ext (i|i) (j|j) <;> simp [T,LinearMap.toMatrix]
  rw [hM,Matrix.det_fromBlocks_zero₁₂]

/-- Full cap determinant is exactly det P times det Q, irrespective of the
off-diagonal tangent-to-normal shear. -/
theorem step3_endpointSchur_det
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (P B K Q : Euc 2 →L[ℝ] Euc 2)
    (hJ : ∀ w v : Euc 2, J (w,v)=(P w+B v,K (P w+B v)+Q v)) :
    LinearMap.det J.toLinearMap =
      LinearMap.det P.toLinearMap * LinearMap.det Q.toLinearMap := by
  let T := (P.toLinearMap.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
      B.toLinearMap.comp (LinearMap.snd ℝ (Euc 2) (Euc 2))).prod
      (Q.toLinearMap.comp (LinearMap.snd ℝ (Euc 2) (Euc 2)))
  let S := (LinearMap.id.comp (LinearMap.fst ℝ (Euc 2) (Euc 2))).prod
      (K.toLinearMap.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
       LinearMap.id.comp (LinearMap.snd ℝ (Euc 2) (Euc 2)))
  have hcomp : J.toLinearMap=S.comp T := by
    apply LinearMap.ext
    intro p
    obtain ⟨w,v⟩ := p
    change J (w,v)=(P w+B v,K (P w+B v)+Q v)
    exact hJ w v
  rw [hcomp,LinearMap.det_comp,show LinearMap.det T = _
    from step3_det_upperBlock P.toLinearMap B.toLinearMap Q.toLinearMap,
    show LinearMap.det S = _
    from step3_det_lowerBlock LinearMap.id K.toLinearMap LinearMap.id,
    LinearMap.det_id,one_mul,one_mul]

/-- A transverse-plane determinant, with horizontal directions first and
sheet tangents second, is det P times det A. The coefficient B is
irrelevant. -/
theorem step3_horizontal_transverse_det
    (P B A : Euc 2 →L[ℝ] Euc 2)
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (hJ : ∀ w v : Euc 2,J (w,v)=(P w,B w+A v)) :
    LinearMap.det J.toLinearMap = LinearMap.det P.toLinearMap * LinearMap.det A.toLinearMap := by
  have he : J.toLinearMap = (P.toLinearMap.comp (LinearMap.fst ℝ (Euc 2) (Euc 2))).prod
      (B.toLinearMap.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
         A.toLinearMap.comp (LinearMap.snd ℝ (Euc 2) (Euc 2))) := by
    apply LinearMap.ext
    intro p
    obtain ⟨w,v⟩ := p
    exact hJ w v
  rw [he,step3_det_lowerBlock]

#print axioms step3_endpointSchur_det
#print axioms step3_horizontal_transverse_det
end Poincare4DModern.Outer
