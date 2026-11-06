import NativeWhitneyUpperGaugeBlockLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperGaugeBlock
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)

def upperGaugeTubeIdentity : (ℂ × ℂ) ≃ₘ⟮TubeModel,ICoord⟯ (ℂ × ℂ) where
  toEquiv := Equiv.refl _
  contMDiff_toFun := by
    change ContMDiff TubeModel ICoord ∞ (id : (ℂ × ℂ) → (ℂ × ℂ))
    rw [show TubeModel = ICoord from modelWithCornersSelf_prod.symm,chartedSpaceSelf_prod]
    exact (contMDiff_id : ContMDiff ICoord ICoord ∞ (id : (ℂ × ℂ) → (ℂ × ℂ)))
  contMDiff_invFun := by
    change ContMDiff ICoord TubeModel ∞ (id : (ℂ × ℂ) → (ℂ × ℂ))
    rw [show TubeModel = ICoord from modelWithCornersSelf_prod.symm,chartedSpaceSelf_prod]
    exact (contMDiff_id : ContMDiff ICoord ICoord ∞ (id : (ℂ × ℂ) → (ℂ × ℂ)))

theorem upperGaugeTubeIdentity_derivative (z : ℂ × ℂ) :
    mfderiv TubeModel ICoord upperGaugeTubeIdentity z = ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  change mfderiv TubeModel ICoord (id : (ℂ × ℂ) → (ℂ × ℂ)) z =
    ContinuousLinearMap.id ℝ (ℂ × ℂ)
  rw [show TubeModel = ICoord from modelWithCornersSelf_prod.symm,chartedSpaceSelf_prod]
  exact mfderiv_id (I:=ICoord) (x:=z)

private theorem native_corner_inverse_right {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞)
    (p : X) (hp : p ∈ c.source) (w : E2 × E2) :
    mfderiv JFour CornerModel c p (mfderiv CornerModel JFour c.symm (c p) w) = w := by
  have ht := c.map_source hp
  have hGerm : c ∘ c.symm =ᶠ[𝓝 (c p)] id := by
    filter_upwards [c.open_target.mem_nhds ht] with z hz
    exact c.right_inv hz
  have h := mfderiv_comp_apply_of_eq (c p) (c.mdifferentiableAt (by simp) hp)
    (c.symm.mdifferentiableAt (by simp) ht) (c.left_inv hp) w
  change mfderiv CornerModel CornerModel (c ∘ c.symm) (c p) w =
    mfderiv JFour CornerModel c p (mfderiv CornerModel JFour c.symm (c p) w) at h
  rw [hGerm.mfderiv_eq,mfderiv_id] at h
  exact h.symm

theorem original_corner_horizontal_in_disk_range {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (g : ℂ → X) (y : ℂ)
    (hsrc : g y ∈ c.source) (hg : ContMDiff IPlane JFour ∞ g)
    (hRank : Injective (mfderiv IPlane JFour g y))
    (hGerm : (fun z => (c (g z)).2) =ᶠ[𝓝 y] fun _ => (0 : E2))
    (w : E2) :
    mfderiv CornerModel JFour c.symm (c (g y)) (w,0) ∈ (mfderiv IPlane JFour g y).range := by
  let D := mfderiv IPlane JFour g y
  let A := mfderiv JFour CornerModel c (g y)
  let Q := mfderiv CornerModel JFour c.symm (c (g y))
  let P := ContinuousLinearMap.snd ℝ E2 E2
  have hC := c.mdifferentiableAt (by simp) hsrc
  have hG := hg.mdifferentiableAt (by simp) (x:=y)
  have hP : MDifferentiableAt CornerModel 𝓘(ℝ,E2) (P : E2 × E2 → E2) (c (g y)) :=
    ((P.contMDiff : ContMDiff CornerModel 𝓘(ℝ,E2) ∞ P).contMDiffAt).mdifferentiableAt (by simp)
  have hPD : mfderiv CornerModel 𝓘(ℝ,E2) P (c (g y)) = P :=
    (show HasMFDerivAt CornerModel 𝓘(ℝ,E2) P (c (g y)) P from
      P.hasFDerivAt.hasMFDerivAt).mfderiv
  have hZ : mfderiv IPlane 𝓘(ℝ,E2) (fun z => (c (g z)).2) y = 0 := by
    rw [hGerm.mfderiv_eq (I:=IPlane) (I':=𝓘(ℝ,E2)),mfderiv_const,ContinuousLinearMap.comp_zero]
  have hSecond (z : ℂ) : (A (D z)).2 = 0 := by
    have hCG := mfderiv_comp_apply y hC hG z
    have hPCG := mfderiv_comp_apply y hP (hC.comp y hG) z
    change mfderiv IPlane 𝓘(ℝ,E2) (fun u => (c (g u)).2) y z =
      mfderiv CornerModel 𝓘(ℝ,E2) P (c (g y))
        (mfderiv IPlane CornerModel (c ∘ g) y z) at hPCG
    rw [hPD,hCG] at hPCG
    exact hPCG.symm.trans (DFunLike.congr_fun hZ z)
  obtain ⟨J,hJ⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    c (by simp) hsrc
  have hA : Injective A := by
    change Injective (mfderiv JFour CornerModel c (g y))
    rw [←hJ]
    exact J.injective
  let K : ℂ →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 E2).comp (A.comp D)
  have hK : Injective K := by
    intro u v h
    exact hRank (hA (Prod.ext h ((hSecond u).trans (hSecond v).symm)))
  have hDim : Module.finrank ℝ ℂ = Module.finrank ℝ E2 :=
    Complex.orthonormalBasisOneI.repr.toLinearEquiv.finrank_eq
  have hSurj : Surjective K :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f:=K.toLinearMap)).mp hK
  obtain ⟨z,hz⟩ := hSurj w
  exact ⟨z,hA ((Prod.ext hz (hSecond z)).trans (native_corner_inverse_right c (g y) hsrc (w,0)).symm)⟩

end Poincare4D.ActualNativeWhitneyUpperGaugeBlock
