import UnitCapPrescribedSectionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapPrescribedSection
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualUnitPolarTwistPatch ActualDoublePointNormalForm

lemma normal_line_hasFDerivAt (z beta : ℂ) (epsilon : ℝ) :
    HasFDerivAt (fun r : ℝ => (z,beta+((epsilon*r : ℝ) : ℂ)))
      ((0 : ℝ →L[ℝ] ℂ).prod
        (Complex.ofRealCLM.comp (epsilon • ContinuousLinearMap.id ℝ ℝ))) 0 := by
  have hr : HasFDerivAt (fun r : ℝ=>epsilon*r)
      (epsilon • ContinuousLinearMap.id ℝ ℝ) 0 := by
    convert (epsilon • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt using 1
    funext r
    rfl
  exact (hasFDerivAt_const z (0 : ℝ)).prodMk
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 hr).const_add beta)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma old_c_ray_derivative (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (z beta : ℂ) (epsilon : ℝ) (hs : (z,beta)∈c.source) :
    (show EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ,ℝ) JFour (fun r : ℝ=>c (z,beta+((epsilon*r : ℝ) : ℂ))) 0 1)=
      epsilon • mfderiv ICoord JFour c (z,beta) (0,(1 : ℂ)) := by
  let line : ℝ → ℂ × ℂ := fun r=>(z,beta+((epsilon*r : ℝ) : ℂ))
  have hline := normal_line_hasFDerivAt z beta epsilon
  have h0 : line 0=(z,beta) := by simp [line]
  have hmd : MDifferentiableAt 𝓘(ℝ,ℝ) ICoord line 0 := hline.differentiableAt.mdifferentiableAt
  have hc := c.mdifferentiableAt (by simp) (h0.symm ▸ hs)
  have hL : (show ℝ →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ,ℝ) ICoord line 0)=
      (0 : ℝ →L[ℝ] ℂ).prod
        (Complex.ofRealCLM.comp (epsilon • ContinuousLinearMap.id ℝ ℝ)) := by
    rw [mfderiv_eq_fderiv,hline.fderiv]
    ext <;> rfl
  let C : (ℂ × ℂ) → (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun p=>mfderiv ICoord JFour c p
  have hchain :
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,ℝ) JFour (c ∘ line) 0)=
      (C (line 0)).comp (show ℝ →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ,ℝ) ICoord line 0) :=
    mfderiv_comp 0 hc hmd
  have hchain2 := hchain.trans (congrArg (fun A : ℝ →L[ℝ] (ℂ × ℂ)=> (C (line 0)).comp A) hL)
  have hC : C (line 0)=C (z,beta) := congrArg C h0
  have hv : ((0 : ℂ),(epsilon : ℂ))=epsilon • ((0 : ℂ),(1 : ℂ)) := by
    ext <;> simp
  calc
    _ = C (line 0) (0,(epsilon : ℂ)) := by
      have h1 : ((0 : ℝ →L[ℝ] ℂ).prod
          (Complex.ofRealCLM.comp (epsilon • ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ)=
          ((0 : ℂ),(epsilon : ℂ)) := by simp
      exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)=> A 1) hchain2).trans
        (congrArg (C (line 0)) h1)
    _ = C (z,beta) (0,(epsilon : ℂ)) :=
      congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)=> A (0,(epsilon : ℂ))) hC
    _ = _ := by
      change C (z,beta) (0,(epsilon : ℂ))=epsilon • C (z,beta) (0,(1 : ℂ))
      rw [hv,map_smul]


lemma actual_old_ray_is_literal_column
    (d : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (epsilon s : ℝ)
    (hb : ∀ u : Circle,d (u : ℂ)=c ((u : ℂ),beta)) (u : Circle)
    (hu : unitSource theta0 epsilon (s,0)=(u : ℂ))
    (hs : ((u : ℂ),beta)∈c.source)
    (he : oldPrescribedRay c theta0 beta epsilon s 0=d (u : ℂ)) :
    tangentTransport he
      (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon s) 0 1)=
      epsilon • markedColumn d c beta hb u 0 := by
  rw [transport_apply]
  have hfun : oldPrescribedRay c theta0 beta epsilon s=
      (fun r : ℝ=>c ((u : ℂ),beta+((epsilon*r : ℝ) : ℂ))) := by
    funext r
    simp only [oldPrescribedRay,hu]
  have hd := congrArg (fun f : ℝ → X =>
    (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,ℝ) JFour f 0)) hfun
  calc
    _ = mfderiv 𝓘(ℝ,ℝ) JFour (fun r : ℝ=>c ((u : ℂ),beta+((epsilon*r : ℝ) : ℂ))) 0 1 :=
      congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A 1) hd
    _ = epsilon • mfderiv ICoord JFour c ((u : ℂ),beta) (0,(1 : ℂ)) :=
      old_c_ray_derivative c (u : ℂ) beta epsilon hs
    _ = _ := by
      dsimp [markedColumn]
      rw [transport_apply]
      simp
end Poincare4D.ActualUnitCapPrescribedSection
#print axioms Poincare4D.ActualUnitCapPrescribedSection.actual_old_ray_is_literal_column
