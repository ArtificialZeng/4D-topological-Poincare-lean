import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField

/-!
# CL-NATIVE-TRANSVERSE-FIELD helper: velocity fields of smooth families at interior points

This is generic manifold calculus for any model `I : ModelWithCorners ℝ (Fin n → ℝ) H`, with or without boundary.

* `hasDerivAt_comp_curve'`, `mfderiv_integralCurve_unitTangent'` and `hasDerivAt_comp_integralCurve'` are ports of
  reference `Cancellation/Setup/CancelTransverse.lean:18-54`. They need no `Boundaryless`.
* `contMDiffAt_velocity_of_isInteriorPoint` is the native replacement of reference
  `CancelTransverse.lean:60` (`contMDiffAt_velocity`).
  - The reference assumes `[I.Boundaryless]`, so that `(extChartAt I x₀).target` is open.
  - Here the same argument runs on the open set `interior (range I) ∩ I.symm ⁻¹' (chartAt H x₀).target`. That set
    lies inside the target and contains `extChartAt I x₀ x₀` exactly when `x₀` is an interior point.
  - So the only extra premise is `I.IsInteriorPoint x₀`. Nearby points are handled by continuity of the chart.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap.TransverseVelocity

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}

/-- Reference `CancelTransverse.lean:18`. -/
def unitTangent (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)

theorem smul_unitTangent (t r : ℝ) : r • unitTangent t = (r : TangentSpace 𝓘(ℝ, ℝ) t) := by
  change r * 1 = r
  ring

/-- Port of reference `CancelTransverse.lean:24`. -/
theorem hasDerivAt_comp_curve' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {φ : M → F}
    (hφ : MDifferentiableAt I 𝓘(ℝ, F) φ (γ t)) :
    HasDerivAt (fun r => φ (γ r))
      ((NormedSpace.fromTangentSpace (φ (γ t)))
        (mfderiv I 𝓘(ℝ, F) φ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (unitTangent t)))) t := by
  have hcomp := HasMFDerivAt.comp t hφ.hasMFDerivAt hγ.hasMFDerivAt
  have hfd := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  refine hasDerivAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)
  apply ContinuousLinearMap.ext
  intro r
  change (NormedSpace.fromTangentSpace (φ (γ t)))
      ((mfderiv I 𝓘(ℝ, F) φ (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) r)) =
    (id r : ℝ) • (NormedSpace.fromTangentSpace (φ (γ t)))
      ((mfderiv I 𝓘(ℝ, F) φ (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) (unitTangent t)))
  rw [← map_smul, ← map_smul, ← map_smul, smul_unitTangent]
  rfl

/-- Port of reference `CancelTransverse.lean:42`. -/
theorem mfderiv_integralCurve_unitTangent' {V : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ V) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) I γ t (unitTangent t) = V (γ t) := by
  rw [(hγ t).mfderiv]
  change (1 : ℝ) • V (γ t) = V (γ t)
  rw [one_smul]

/-- Port of reference `CancelTransverse.lean:48`. -/
theorem hasDerivAt_comp_integralCurve' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ V) {t : ℝ}
    {φ : M → F} (hφ : MDifferentiableAt I 𝓘(ℝ, F) φ (γ t)) :
    HasDerivAt (fun r => φ (γ r))
      ((NormedSpace.fromTangentSpace (φ (γ t))) (mfderiv I 𝓘(ℝ, F) φ (γ t) (V (γ t)))) t := by
  have := hasDerivAt_comp_curve' (hγ t).mdifferentiableAt hφ
  rwa [mfderiv_integralCurve_unitTangent' hγ] at this

variable [IsManifold I ∞ M]

/-- **Smoothness of the velocity field of a smooth family at an interior point.** This is the native replacement
of reference `contMDiffAt_velocity`, with `[I.Boundaryless]` replaced by `I.IsInteriorPoint x₀`. -/
theorem contMDiffAt_velocity_of_isInteriorPoint {G : ℝ × M → M} {Ω : Set (ℝ × M)} (hΩ : IsOpen Ω)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ G Ω) {S : Set M} (hS : IsOpen S)
    (hSΩ : ∀ x ∈ S, (0, x) ∈ Ω) (hG0 : ∀ x ∈ S, G (0, x) = x) {Z : (x : M) → TangentSpace I x}
    (hZ : ∀ x ∈ S, Z x = mfderiv 𝓘(ℝ, ℝ) I (fun r => G (r, x)) 0 (unitTangent 0))
    {x₀ : M} (hx₀ : x₀ ∈ S) (hint : I.IsInteriorPoint x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)) x₀ := by
  rw [Bundle.contMDiffAt_section]
  set e := extChartAt I x₀ with he
  -- the open interior part of the chart target
  set T : Set (Fin n → ℝ) := interior (range I) ∩ I.symm ⁻¹' (chartAt H x₀).target with hTdef
  have hT : IsOpen T :=
    (I.continuousOn_symm.mono interior_subset).isOpen_inter_preimage isOpen_interior
      (chartAt H x₀).open_target
  have hTe : ∀ y ∈ T, y ∈ e.target := by
    intro y hy
    rw [he, extChartAt_target]
    exact ⟨hy.2, interior_subset hy.1⟩
  set Ĝ : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun q => e (G (q.1, e.symm q.2)) with hĜdef
  set σ : ℝ × (Fin n → ℝ) → ℝ × M := fun q => (q.1, e.symm q.2) with hσdef
  set Û : Set (ℝ × (Fin n → ℝ)) := {q | q.2 ∈ T ∧ σ q ∈ Ω ∧ G (σ q) ∈ e.source} with hÛdef
  have hσc : ContinuousOn σ {q | q.2 ∈ e.target} := by
    refine continuousOn_fst.prodMk ?_
    exact (continuousOn_extChartAt_symm x₀).comp continuousOn_snd fun q hq => hq
  have hσcT : ContinuousOn σ {q : ℝ × (Fin n → ℝ) | q.2 ∈ T} :=
    hσc.mono fun q hq => hTe _ hq
  have hU1 : IsOpen {q : ℝ × (Fin n → ℝ) | q.2 ∈ T ∧ σ q ∈ Ω} :=
    hσcT.isOpen_inter_preimage (hT.preimage continuous_snd) hΩ
  have hÛo : IsOpen Û := by
    have hGc : ContinuousOn (fun q => G (σ q)) {q | q.2 ∈ T ∧ σ q ∈ Ω} :=
      hG.continuousOn.comp (hσcT.mono fun q hq => hq.1) fun q hq => hq.2
    have := hGc.isOpen_inter_preimage hU1 (isOpen_extChartAt_source (I := I) x₀)
    convert this using 1
    ext q
    simp only [hÛdef, mem_ofPred_eq, mem_inter_iff, mem_preimage, hσdef]
    tauto
  have hσs : ContMDiffOn 𝓘(ℝ, ℝ × (Fin n → ℝ)) (𝓘(ℝ, ℝ).prod I) ∞ σ {q | q.2 ∈ e.target} := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).contMDiffOn
    · exact (contMDiffOn_extChartAt_symm x₀).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).contMDiffOn fun q hq => hq
  have hĜ : ContDiffOn ℝ ∞ Ĝ Û := by
    refine ContMDiffOn.contDiffOn ?_
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin n → ℝ)) I ∞ (fun q => G (σ q)) Û :=
      hG.comp (hσs.mono fun q hq => hTe _ hq.1) fun q hq => hq.2.1
    have h2 : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ e e.source := by
      rw [he, extChartAt_source]
      exact contMDiffOn_extChartAt
    exact h2.comp h1 fun q hq => hq.2.2
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Ĝ) Û :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hÛo).1 hĜ).2
  have hx₀Û : (0, e x₀) ∈ Û := by
    refine ⟨⟨hint, ?_⟩, ?_, ?_⟩
    · have := mem_extChartAt_target (I := I) x₀
      rw [extChartAt_target] at this
      exact this.1
    · change (0, e.symm (e x₀)) ∈ Ω
      rw [he, extChartAt_to_inv]
      exact hSΩ x₀ hx₀
    · change G (0, e.symm (e x₀)) ∈ e.source
      rw [he, extChartAt_to_inv, hG0 x₀ hx₀]
      exact mem_extChartAt_source x₀
  have hcand : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ (fun x => fderiv ℝ Ĝ (0, e x) (1, 0)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ Ĝ q (1, 0)) (0, e x₀) :=
      (hfd.clm_apply contDiffOn_const).contDiffAt (hÛo.mem_nhds hx₀Û)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ × (Fin n → ℝ)) ∞ (fun x => ((0 : ℝ), e x)) x₀ := by
      have : (fun x => ((0 : ℝ), e x)) = (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) ∘ e := by
        funext x; rfl
      rw [this]
      exact (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)).contMDiffAt.comp x₀ contMDiffAt_extChartAt
    exact h1.contMDiffAt.comp x₀ h2
  refine hcand.congr_of_eventuallyEq ?_
  -- nearby points: the chart stays in the interior of the model range, by continuity
  have hint_nhds : e ⁻¹' interior (range I) ∈ 𝓝 x₀ :=
    (continuousAt_extChartAt x₀).preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  have hnhds : (e.source ∩ S) ∩ e ⁻¹' interior (range I) ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (extChartAt_source_mem_nhds x₀) (hS.mem_nhds hx₀)) hint_nhds
  filter_upwards [hnhds] with x hx
  obtain ⟨⟨hxe, hxS⟩, hxint⟩ := hx
  have hxs : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source I]; exact hxe
  rw [DifferentialGeometry.Topology.Morse.tangentTrivializationAt_apply I x₀ x hxe _,
    DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv_apply]
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r => G (r, x)) 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ G (0, x) :=
      hG.contMDiffAt (hΩ.mem_nhds (hSΩ x hxS))
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun r : ℝ => (r, x)) 0 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (h1.comp 0 h2).mdifferentiableAt (by simp)
  have hext : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) e (G (0, x)) := by
    rw [hG0 x hxS]; exact mdifferentiableAt_extChartAt hxs
  have hcomp := mfderiv_comp_of_eq hext hγ rfl
  have hfder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) (e ∘ fun r => G (r, x)) 0 =
      fderiv ℝ (fun r => e (G (r, x))) 0 := mfderiv_eq_fderiv
  have hkey : (mfderiv I 𝓘(ℝ, Fin n → ℝ) e (G (0, x)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => G (r, x)) 0 (unitTangent 0)) =
        fderiv ℝ (fun r => e (G (r, x))) 0 1 :=
    DFunLike.congr_fun (hcomp.symm.trans hfder) (unitTangent 0)
  have hcurve : (fun r => e (G (r, x))) = fun r => Ĝ (r, e x) := by
    funext r
    simp only [hĜdef]
    rw [e.left_inv hxe]
  have hxÛ : (0, e x) ∈ Û := by
    refine ⟨⟨hxint, ?_⟩, ?_, ?_⟩
    · have := e.map_source hxe
      rw [he, extChartAt_target] at this
      exact this.1
    · change (0, e.symm (e x)) ∈ Ω
      rw [e.left_inv hxe]
      exact hSΩ x hxS
    · change G (0, e.symm (e x)) ∈ e.source
      rw [e.left_inv hxe, hG0 x hxS]
      exact hxe
  have hĜd : DifferentiableAt ℝ Ĝ (0, e x) :=
    (hĜ.differentiableOn (by simp)).differentiableAt (hÛo.mem_nhds hxÛ)
  have hchain : HasFDerivAt (Ĝ ∘ fun r : ℝ => (r, e x))
      ((fderiv ℝ Ĝ (0, e x)).comp (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ))) 0 :=
    hĜd.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (e x))
  have hfin : fderiv ℝ (fun r => e (G (r, x))) 0 1 = fderiv ℝ Ĝ (0, e x) (1, 0) := by
    rw [hcurve]
    change fderiv ℝ (Ĝ ∘ fun r : ℝ => (r, e x)) 0 1 = _
    rw [hchain.fderiv]
    rfl
  have hcong : ∀ z, z = G (0, x) → (mfderiv I 𝓘(ℝ, Fin n → ℝ) e z)
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => G (r, x)) 0 (unitTangent 0)) = fderiv ℝ Ĝ (0, e x) (1, 0) := by
    rintro z rfl
    exact hkey.trans hfin
  exact (congrArg (mfderiv I 𝓘(ℝ, Fin n → ℝ) e x) (hZ x hxS)).trans (hcong x (hG0 x hxS).symm)

end Poincare4D.NativeRelativeCriticalSwap.TransverseVelocity
