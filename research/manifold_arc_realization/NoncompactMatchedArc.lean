import NoncompactArcCoordinates
import MatchedManifoldArcGerms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Metric Topology Filter Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization.Noncompact
open Poincare4D.CleanArcRealization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_whole_matched_manifold_arc_germs
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M]
    (hdim : Module.finrank ℝ E=4)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {β f₀ f₁ : ℂ → M}
    {Uβ U₀ U₁ : Set ℂ} (hUβ : IsOpen Uβ) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hβ : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ β Uβ)
    (hf₀ : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ f₀ U₀) (hf₁ : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ f₁ U₁)
    (hTβ : Complex.ofReal '' Icc (0:ℝ) 1⊆Uβ) (hU₀0 : (0:ℂ)∈U₀) (hU₁0 : (0:ℂ)∈U₁)
    (hβinj : InjOn (fun t:ℝ => β (t:ℂ)) (Icc (0:ℝ) 1))
    (hβreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,ℂ) I f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,ℂ) I f₁ 0 Complex.I∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u:ℂ)=β (1+(u:ℂ)*Complex.I)) :
    ∃ K : ℂ ≃L[ℝ] ℂ,
      ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞,
      ∃ δ : ℝ,0<δ ∧
      (fun z : ℂ => D (z,0))=ᶠ[𝓝ˢ ((fun t:ℝ => (t:ℂ)) '' Icc 0 1)] β ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u:ℝ,∀ w:ℂ,
        max |u| ‖w‖≤δ → ((⟨t,u⟩:ℂ),w)∈D.source) ∧
      ((fun w:ℂ => D (0,w))=ᶠ[𝓝 0] (fun w => f₀ (K w))) ∧
      ((fun z:ℂ => D (1+(z.re:ℂ)*Complex.I,(z.im:ℂ)))=ᶠ[𝓝 0] f₁) := by
  let γ₀ : ℝ → M := fun t => β (t:ℂ)
  let V : Set ℝ := Complex.ofReal ⁻¹' Uβ
  have hV : IsOpen V := hUβ.preimage Complex.continuous_ofReal
  have hIV : Icc (0:ℝ) 1⊆V := fun t ht => hTβ ⟨t,ht,rfl⟩
  have hγ₀ : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ₀ V :=
    hβ.comp Complex.ofRealCLM.contDiff.contMDiff.contMDiffOn (fun _ ht => ht)
  obtain ⟨γ,hγ,hγeq⟩ := hγ₀.exists_extension_uIcc (a:=0) (b:=1) hV
    (by simpa only [uIcc_of_le zero_le_one] using hIV)
  have hgerm (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : γ=ᶠ[𝓝 t] γ₀ :=
    hγeq t (by simpa only [uIcc_of_le zero_le_one] using ht)
  have hγpoint (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : γ t=β (t:ℂ) :=
    (hgerm t ht).self_of_nhds
  have hγreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t) := by
    intro t ht u v huv
    have hd (a:ℝ) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t:ℝ => (t:ℂ)) t a=(a:ℂ) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (Complex.ofRealCLM : ℝ → ℂ) t a=(a:ℂ)
      rw [Complex.ofRealCLM.fderiv]
      rfl
    have hofs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun t:ℝ => (t:ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff
    have hc := mfderiv_comp (f := fun t:ℝ => (t:ℂ)) (g := β) (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := I) t
      ((hβ (t:ℂ) (hTβ ⟨t,ht,rfl⟩)).contMDiffAt (hUβ.mem_nhds (hTβ ⟨t,ht,rfl⟩)) |>.mdifferentiableAt (by simp))
      (hofs.mdifferentiable (by simp) t)
    have he := (hgerm t ht).mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I)
    have heu := congrArg (fun L => L u) he
    have hev := congrArg (fun L => L v) he
    change mfderiv 𝓘(ℝ,ℝ) I γ t u=mfderiv 𝓘(ℝ,ℝ) I γ₀ t u at heu
    change mfderiv 𝓘(ℝ,ℝ) I γ t v=mfderiv 𝓘(ℝ,ℝ) I γ₀ t v at hev
    have huv₀ := heu.symm.trans (huv.trans hev)
    change mfderiv 𝓘(ℝ,ℝ) I (β ∘ fun t:ℝ => (t:ℂ)) t u=
      mfderiv 𝓘(ℝ,ℝ) I (β ∘ fun t:ℝ => (t:ℂ)) t v at huv₀
    erw [hc] at huv₀
    change mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t:ℝ => (t:ℂ)) t u)=
      mfderiv 𝓘(ℝ,ℂ) I β (t:ℂ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t:ℝ => (t:ℂ)) t v) at huv₀
    erw [hd u,hd v] at huv₀
    have he := hβreg t ht huv₀
    exact congrArg Complex.re he
  have hinj : InjOn γ (Icc (0:ℝ) 1) := by
    intro t ht s hs he
    apply hβinj ht hs
    change β (t:ℂ)=β (s:ℂ)
    rw [← hγpoint t ht,← hγpoint s hs]
    exact he
  obtain ⟨A,haxis,hasource⟩ :=
    exists_whole_complex_arc_chart hdim g γ hγ hγreg hinj
  exact exists_matched_arc_germs_in_chart A hUβ hU₀ hU₁ hβ hf₀ hf₁ hTβ hU₀0 hU₁0
    (fun t ht => (haxis t).trans (hγpoint t ht)) hasource hβreg
    hstart hf₀reg htrans hexit hshared


end Poincare4D.ManifoldArcRealization.Noncompact
