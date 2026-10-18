import HalfDiskWholeInteriorFilling
import EuclideanDiskStartData
import ActualBandExit

/-! Raw stationary-band geometry and a continuous original filling construct
one actual finite-clearing Position for the same final parameterized disk.
Neither endpoint data nor a general-position/capture conclusion is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.WhitneyExit
open Set Filter Metric Topology Function
open WhitneyFillingPosition WhitneyBoundaryRealization CleanArcRealization
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open CoreReembedding CoreReembedding.WhitneyGeneralPosition
open CoreReembedding.FiniteActualDiskClearing
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold

/-- Construct the literal actual Position and retain the same filling, full
closed-source fibers, boundary germ, finite exceptional parameters and both
marked images needed by the piecewise single-disk clearing theorem. -/
theorem exists_halfDisk_actual_position
    (δ σ : Plane → FourSpace) (f : Plane → FourSpace)
    (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    (hboundary : EqOn δ σ halfBoundary)
    (hσimm : ∀ z ∈ halfBoundary, Injective (fderiv ℝ σ z))
    (hσinj : InjOn σ halfBoundary)
    (hf : ContDiff ℝ ∞ f) (hproper : IsProperMap f)
    (hfimm : ∀ x, Injective (fderiv ℝ f x))
    (hfself : ∀ p : FourSpace, p.1 ≠ p.2 → f p.1 = f p.2 →
      Injective (fderiv ℝ (difference f f) p))
    (hnormal : ∃ F : Set Plane, F.Finite ∧
      (∀ x∉F, ∀ y, f y = f x → y = x) ∧
      ∀ x∈F, DoubleDifferentialData (⟨f,hf.continuous⟩ : C(Plane,FourSpace)) (f x))
    (data : PreClearingBandData 𝓘(ℝ,Plane) f σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane → FourSpace, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedHalfDisk, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedHalfDisk, ‖g z - δ z‖ < ε) ∧
      (∃ J : Set Plane, IsOpen J ∧ halfBoundary ⊆ J ∧ EqOn g σ J) ∧
      ∃ E : Set Plane, E.Finite ∧ E ⊆ closedHalfDisk ∧
        (∀ z ∈ closedHalfDisk \ E, ∀ w ∈ closedHalfDisk, g w = g z → w = z) ∧
        (exceptionalParameters E).Finite ∧
        ContinuousOn (g ∘ phi) (closedBall (0 : Plane) 1) ∧
        ContDiffOn ℝ ∞ (g ∘ phi) (exceptionalParameters E)ᶜ ∧
        (∀ z : Plane, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          Injective (fderiv ℝ (g ∘ phi) z)) ∧
        (∀ z : Plane, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          ∀ w : Plane, ‖w‖ ≤ 1 → (g ∘ phi) w = (g ∘ phi) z → w = z) ∧
        (g ∘ phi) '' ball (0 : Plane) 1 = g '' openHalfDisk ∧
        (g ∘ phi) '' sphere (0 : Plane) 1 = g '' halfBoundary ∧
        ∃ q : Plane, ‖q‖ = 1 ∧ q ∉ exceptionalParameters E ∧
          Position (⟨f,hf.continuous⟩ : C(Plane,FourSpace))
            (g ∘ phi) (exceptionalParameters E) q := by
  obtain ⟨g,hg,hgimm,hgsmall,⟨J,hJ,hΓJ,hagree⟩,E,hE,hEH,hunique,
      _,_,_,_,hpE,hpcont,hpsmooth,hpimm,hpunique,hpint,hpboundary,
      hpHits,hpavoid,_,hptrans,hpordinary⟩ :=
    exists_halfDisk_whole_interior_filling δ σ (fun _ : Unit => f)
      hδ hσ hboundary hσimm hσinj (fun _ => hf) (fun _ => hproper)
      (fun _ => hfimm) (fun _ => hfself) (fun _ => Or.inl ⟨data⟩) hε
  have hfi (x : Plane) : IsDiffImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) f x := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_eq_fderiv]
    intro u v huv
    have hh := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) huv
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hh
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective ((hfimm x) hh)
  obtain ⟨q,hq,hqE,hexit⟩ := exists_actual_band_exit f hf.contMDiff hfi
    hσ data g hg J hJ hΓJ hagree E hE
  have hinterior : ∀ p ∈ interiorHits f (g ∘ phi),
      p ∉ exceptionalParameters E ∧ Nonempty (StartData f (g ∘ phi) p) := by
    intro p hp
    obtain ⟨x,hx⟩ := hp.2
    have hpn : p ∉ exceptionalParameters E := hpavoid () p hp.1 x hx.symm
    have hpnc : p ∉ corners := fun hc => hpn (Or.inl hc)
    have hd : DifferentiableAt ℝ (g ∘ phi) p :=
      (hg.contDiffAt.comp p (contDiffAt_phi hpnc)).differentiableAt (by simp)
    have hu : ∀ y, f y = (g ∘ phi) p → y = x := by
      intro y hy
      exact hpordinary () p hp.1 x hx.symm y (hy.trans hx.symm)
    have ht : Injective (fderiv ℝ (difference (g ∘ phi) f) (p,x)) :=
      (hptrans () (p,x) hp.1 hx.symm).1
    exact ⟨hpn,exists_euclidean_start_data f (g ∘ phi) hf hfimm p x hd hx hu ht⟩
  have hpos : Position (⟨f,hf.continuous⟩ : C(Plane,FourSpace))
      (g ∘ phi) (exceptionalParameters E) q :=
    ⟨hf.contMDiff,hfi,hproper,hnormal,hpHits (),hinterior,hexit⟩
  exact ⟨g,hg,hgimm,hgsmall,⟨J,hJ,hΓJ,hagree⟩,E,hE,hEH,hunique,
    hpE,hpcont,hpsmooth,hpimm,hpunique,hpint,hpboundary,q,hq,hqE,hpos⟩

end Poincare4D.WhitneyExit
