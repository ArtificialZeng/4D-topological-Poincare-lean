import IntervalCornerRank

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Lift the SAME original sphere-valued arc using the ACTUAL inverse tube.
Its rank is transferred on [0,1], with no all-real regularity input. -/
theorem original_tube_curve_lift {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O) (a : NormalBall r)
    (α : ℝ→X) (hα : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ α)
    (hαs : ∀t,α t∈range (normalSlice O T a))
    (hαr : ∀t∈Icc (0:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) α t)) :
    ∃ γ : ℝ→CellBoundary 3,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ ∧
      (∀t∈Icc (0:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) ∧
      ∀t,normalSlice O T a (γ t)=α t := by
  have hmem (t : ℝ) : α t∈O := by
    obtain ⟨u,hu⟩ := hαs t
    rw [←hu]
    exact (T (a,u)).property
  let β : ℝ→O := fun t=>⟨α t,hmem t⟩
  have hβ : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ β :=
    (ContMDiff.subtypeVal_comp_iff O β).mp hα
  let γ : ℝ→CellBoundary 3 := fun t=>(T.symm (β t)).2
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ := contMDiff_snd.comp (T.symm.contMDiff.comp hβ)
  have he (t : ℝ) : normalSlice O T a (γ t)=α t := by
    obtain ⟨u,hu⟩ := hαs t
    have hβeq : β t=T (a,u) := Subtype.ext hu.symm
    change (T (a,(T.symm (β t)).2)).val=α t
    rw [hβeq,T.symm_apply_apply]
    exact hu
  refine ⟨γ,hγ,?_,he⟩
  intro t ht
  have hr := hαr t ht
  have heq : α=normalSlice O T a ∘ γ := (funext he).symm
  rw [heq,mfderiv_comp t ((normalSlice_smooth O T a).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))] at hr
  intro u v huv
  exact hr (congrArg (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γ t)) huv)

end Poincare4D.ActualMatchedWhitneyCollar
