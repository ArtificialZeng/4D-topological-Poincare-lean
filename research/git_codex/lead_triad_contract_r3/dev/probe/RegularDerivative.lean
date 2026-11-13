import InstanceNoHandles
open Set Function Topology
open scoped Manifold ContDiff ContinuousMap
open Poincare4D.TriadContractR3.NoHandles
example (x : X) : Surjective (mfderiv I 𝓘(ℝ,ℝ) height x) := by
  intro r
  change ℝ at r
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
  have he : mfderiv I 𝓘(ℝ,ℝ) height x =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2).comp
        (mfderiv I (𝓡∂ 1) Prod.snd x) := by
    exact mfderiv_comp x hc mdifferentiableAt_snd
  rw [he]
  refine ⟨(0,r • (1 : TangentSpace (𝓡∂ 1) x.2)), ?_⟩
  rw [mfderiv_snd]
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2)
    (r • (1 : TangentSpace (𝓡∂ 1) x.2)) = r
  rw [map_smul,mfderiv_subtypeVal_Icc_one]
  exact mul_one r
