import I3AChartVectors
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# H1 Improvement 3 — Local Injectivity & Open Rank for Immersions (`I3ALocalImmersion`)

For a smooth map between finite-dimensional boundaryless manifolds whose manifold
derivative is injective at `x₀`, constructs an open neighborhood `O` of `x₀` on which
the map is injective and remains an immersion at every point.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3A

theorem local_immersion_inj_and_rank
    {E H M F G N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {J : ModelWithCorners ℝ F G} [J.Boundaryless] [IsManifold J ∞ N]
    {f : M → N} (hf : ContMDiff I J ∞ f) {x₀ : M}
    (hinj : Injective (mfderiv I J f x₀)) :
    ∃ O : Set M, IsOpen O ∧ x₀ ∈ O ∧ InjOn f O ∧ ∀ x ∈ O, Injective (mfderiv I J f x) := by
  let eM := extChartAt I x₀
  let eN := extChartAt J (f x₀)
  let g : E → F := eN ∘ f ∘ eM.symm
  let a : E := eM x₀
  have hQopen : IsOpen (eM.target ∩ eM.symm ⁻¹' (f ⁻¹' eN.source)) :=
    ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      ((isOpen_extChartAt_source (f x₀)).preimage hf.continuous))
  let Q := eM.target ∩ eM.symm ⁻¹' (f ⁻¹' eN.source)
  have haQ : a ∈ Q := ⟨mem_extChartAt_target x₀, by
    change f (eM.symm (eM x₀)) ∈ eN.source
    rw [eM.left_inv (mem_extChartAt_source x₀)]
    exact mem_extChartAt_source (f x₀)⟩
  have heM_on : ContMDiffOn I 𝓘(ℝ, E) ∞ eM eM.source := by
    simpa only [eM, extChartAt_source] using contMDiffOn_extChartAt (I := I) (n := ∞) (x := x₀)
  have heN_on : ContMDiffOn J 𝓘(ℝ, F) ∞ eN eN.source := by
    simpa only [eN, extChartAt_source] using contMDiffOn_extChartAt (I := J) (n := ∞) (x := f x₀)
  have hg_sm : ContDiffOn ℝ ∞ g Q := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ eM.symm Q :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).mono inter_subset_left
    have h2 : ContMDiffOn 𝓘(ℝ, E) J ∞ (f ∘ eM.symm) Q := hf.comp_contMDiffOn h1
    exact contMDiffOn_iff_contDiffOn.mp (heN_on.comp h2 (fun _ hx => hx.2))
  have hfginj : Injective (fderiv ℝ g a) := by
    have heq_ev0 : (eN ∘ f) =ᶠ[𝓝 x₀] (g ∘ eM) := by
      filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds
        (mem_extChartAt_source (I := I) x₀)] with y hy
      change eN (f y) = eN (f (eM.symm (eM y)))
      rw [eM.left_inv hy]
    have hga_d : DifferentiableAt ℝ g a :=
      ((hg_sm a haQ).contDiffAt (hQopen.mem_nhds haQ)).differentiableAt (by simp)
    have h1 := heq_ev0.mfderiv_eq (I := I) (I' := 𝓘(ℝ, F))
    rw [mfderiv_comp x₀
      ((heN_on.contMDiffAt ((isOpen_extChartAt_source (f x₀)).mem_nhds (mem_extChartAt_source (f x₀)))).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)),
      mfderiv_comp x₀ (mdifferentiableAt_iff_differentiableAt.mpr hga_d)
        ((heM_on.contMDiffAt ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv] at h1
    have heM0 : ∀ w : E, mfderiv I 𝓘(ℝ, E) eM x₀ w = w := fun w => by
      change (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀) w = w
      rw [mfderiv_extChartAt_self (I := I) (x := x₀)]; rfl
    have heN_inj : Injective (mfderiv J 𝓘(ℝ, F) eN (f x₀)) := fun w₁ w₂ hw => by
      have hback := reverse_forward_chart_vector (I := J) (f x₀) (mem_extChartAt_source (f x₀))
      rw [← hback w₁, ← hback w₂, hw]
    intro u v huv
    have hL1 := congrArg (fun T : TangentSpace I x₀ →L[ℝ] F => T u) h1
    have hL2 := congrArg (fun T : TangentSpace I x₀ →L[ℝ] F => T v) h1
    change mfderiv J 𝓘(ℝ, F) eN (f x₀) (mfderiv I J f x₀ u) =
      fderiv ℝ g a (mfderiv I 𝓘(ℝ, E) eM x₀ u) at hL1
    change mfderiv J 𝓘(ℝ, F) eN (f x₀) (mfderiv I J f x₀ v) =
      fderiv ℝ g a (mfderiv I 𝓘(ℝ, E) eM x₀ v) at hL2
    rw [heM0 u] at hL1; rw [heM0 v] at hL2
    exact hinj (heN_inj (hL1.trans (huv.trans hL2.symm)))
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hfginj
  let h : E → E := fun v => L (g v)
  have hh_sm : ContDiffOn ℝ ∞ h Q := L.contDiff.comp_contDiffOn hg_sm
  have hha : ContDiffAt ℝ ∞ h a := (hh_sm a haQ).contDiffAt (hQopen.mem_nhds haQ)
  have hhd : HasFDerivAt h (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a := by
    have hd' := ((hg_sm a haQ).contDiffAt (hQopen.mem_nhds haQ)).differentiableAt (by simp)
    have hcomp := L.hasFDerivAt.comp a hd'.hasFDerivAt
    have heq : L.comp (fderiv ℝ g a) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.ext fun v => hL v
    exact heq ▸ hcomp
  let e := hha.toOpenPartialHomeomorph h hhd (by simp)
  have hae : a ∈ e.source := hha.mem_toOpenPartialHomeomorph_source hhd (by simp)
  have hDh : ContinuousOn (fderiv ℝ h) Q :=
    (hh_sm.fderiv_of_isOpen hQopen (m := ∞) (by simp)).continuousOn
  let A : Set E := e.source ∩ (Q ∩ {v | (fderiv ℝ h v).IsInvertible})
  have hAopen : IsOpen A := e.open_source.inter
    (hDh.isOpen_inter_preimage hQopen ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  have haA : a ∈ A := ⟨hae, haQ, ⟨ContinuousLinearEquiv.refl ℝ E, hhd.fderiv.symm⟩⟩
  let O : Set M := eM.source ∩ eM ⁻¹' A
  have hOopen : IsOpen O := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) hAopen
  refine ⟨O, hOopen, ⟨mem_extChartAt_source x₀, haA⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    have hgx : g (eM x) = eN (f x) := by
      change eN (f (eM.symm (eM x))) = eN (f x); rw [eM.left_inv hx.1]
    have hgy : g (eM y) = eN (f y) := by
      change eN (f (eM.symm (eM y))) = eN (f y); rw [eM.left_inv hy.1]
    have heq : e (eM x) = e (eM y) := congrArg L (hgx.trans ((congrArg eN hxy).trans hgy.symm))
    exact eM.injOn hx.1 hy.1 (e.injOn hx.2.1 hy.2.1 heq)
  · intro x hx
    obtain ⟨D, hD⟩ := hx.2.2.2
    have hgx_d : DifferentiableAt ℝ g (eM x) :=
      ((hg_sm (eM x) hx.2.2.1).contDiffAt (hQopen.mem_nhds hx.2.2.1)).differentiableAt (by simp)
    have hLg : L.comp (fderiv ℝ g (eM x)) = (D : E →L[ℝ] E) :=
      ((L.hasFDerivAt.comp (eM x) hgx_d.hasFDerivAt).fderiv.symm).trans hD.symm
    have hginj : Injective (fderiv ℝ g (eM x)) := fun u v huv =>
      D.injective (by
        change (D : E →L[ℝ] E) u = (D : E →L[ℝ] E) v
        rw [← hLg]; exact congrArg L huv)
    have hfx_src : f x ∈ eN.source := by
      have := hx.2.2.1.2
      change f (eM.symm (eM x)) ∈ eN.source at this
      rwa [eM.left_inv hx.1] at this
    have heq_ev : (eN ∘ f) =ᶠ[𝓝 x] (g ∘ eM) := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx.1] with y hy
      change eN (f y) = eN (f (eM.symm (eM y)))
      rw [eM.left_inv hy]
    have h1 := heq_ev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, F))
    rw [mfderiv_comp x
      ((heN_on.contMDiffAt ((isOpen_extChartAt_source (f x₀)).mem_nhds hfx_src)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)),
      mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hgx_d)
        ((heM_on.contMDiffAt ((isOpen_extChartAt_source x₀).mem_nhds hx.1)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv] at h1
    have heM_inj : Injective (mfderiv I 𝓘(ℝ, E) eM x) := fun u v huv => by
      have hback := reverse_forward_chart_vector (I := I) x₀ hx.1
      rw [← hback u, ← hback v, huv]
    intro u v huv
    apply heM_inj
    apply hginj
    have hL1 := congrArg (fun T : TangentSpace I x →L[ℝ] F => T u) h1
    have hL2 := congrArg (fun T : TangentSpace I x →L[ℝ] F => T v) h1
    change mfderiv J 𝓘(ℝ, F) eN (f x) (mfderiv I J f x u) =
      fderiv ℝ g (eM x) (mfderiv I 𝓘(ℝ, E) eM x u) at hL1
    change mfderiv J 𝓘(ℝ, F) eN (f x) (mfderiv I J f x v) =
      fderiv ℝ g (eM x) (mfderiv I 𝓘(ℝ, E) eM x v) at hL2
    exact hL1.symm.trans ((congrArg _ huv).trans hL2)

end Poincare4D.H1.Handle.I3A
