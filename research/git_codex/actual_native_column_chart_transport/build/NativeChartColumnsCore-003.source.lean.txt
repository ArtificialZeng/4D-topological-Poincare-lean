import NativeChartColumnsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeColumnChartTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open CleanArcRealization WhitneyBoundaryRealization
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

lemma product_mfderiv_eq_fderiv (h : ℂ → FourSpace) (z : ℂ) :
    mfderiv IPlane (IPlane.prod IPlane) h z = fderiv ℝ h z := by
  change mfderiv 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) h z = _
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  rw [mfderiv_eq_fderiv]
  rfl

theorem nativeColumnChartTransportTarget_holds : nativeColumnChartTransportTarget := by
  intro X _ _ _ _ Phi f g t hx hf hg he hli
  have hi := Phi.symm.isLocalDiffeomorphAt _ _ _ hx
  have hL : Injective (mfderiv JFour (IPlane.prod IPlane) Phi.symm (f (t:ℂ))) :=
    (hi.mfderivToContinuousLinearEquiv (by simp)).injective
  have hif : MDifferentiableAt JFour (IPlane.prod IPlane) Phi.symm (f (t:ℂ)) :=
    hi.mdifferentiableAt (by simp)
  have hig : MDifferentiableAt JFour (IPlane.prod IPlane) Phi.symm (g (t:ℂ)) := by
    rw [←he]
    exact hif
  have hcf := mfderiv_comp (t:ℂ) hif (hf.mdifferentiableAt (by simp))
  have hcg := mfderiv_comp (t:ℂ) hig (hg.mdifferentiableAt (by simp))
  rw [product_mfderiv_eq_fderiv] at hcf hcg
  rw [←he] at hcg
  have hm := hli.map'
    (mfderiv JFour (IPlane.prod IPlane) Phi.symm (f (t:ℂ))).toLinearMap
    (LinearMap.ker_eq_bot.mpr hL)
  have hc : boundaryColumns (Phi.symm ∘ f) (Phi.symm ∘ g) t =
      (fun i : Fin 3 =>
        mfderiv JFour (IPlane.prod IPlane) Phi.symm (f (t:ℂ))
          ((![mfderiv IPlane JFour f (t:ℂ) (1:ℂ),
              mfderiv IPlane JFour f (t:ℂ) Complex.I,
              mfderiv IPlane JFour g (t:ℂ) Complex.I] :
              Fin 3 → TangentSpace JFour (f (t:ℂ))) i)) := by
    funext i
    fin_cases i <;> simp only [boundaryColumns, hcf, hcg] <;> rfl
  rw [hc]
  exact hm

end Poincare4D.ActualNativeColumnChartTransport
#print axioms Poincare4D.ActualNativeColumnChartTransport.nativeColumnChartTransportTarget_holds
