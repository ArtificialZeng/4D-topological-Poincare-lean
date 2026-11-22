import E1ACoordinates

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem e1a_bottom_smooth :
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (bottom (U : Set P)) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U)
    (bottom (U : Set P))).mp
  exact contMDiff_id.prodMk (contMDiff_const (c := (0 : unitInterval)))

theorem e1a_top_smooth :
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (fun q : U => top (U : Set P) q) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U)
    (fun q : U => top (U : Set P) q)).mp
  exact (contMDiff_subtype_val (I := 𝓘(ℝ,Euclidean4))).prodMk
    (contMDiff_const (c := (1 : unitInterval)))

private theorem e1a_composed_value_derivative
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {p : M}
    {k : M → ShellE} {g : ShellE → ℝ} {ρ : M → ℝ} {c : ℝ}
    (hk : MDifferentiableAt I shellEuclidean k p) (hg : DifferentiableAt ℝ g (k p))
    (heq : g ∘ k + (fun _ => c) =ᶠ[𝓝 p] ρ) :
    (mfderiv I 𝓘(ℝ) ρ p : TangentSpace I p →L[ℝ] ℝ) =
      (fderiv ℝ g (k p)).comp (mfderiv I shellEuclidean k p) := by
  have h₁ : mvfderiv I (g ∘ k + (fun _ => c)) p = mvfderiv I ρ p := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L v)
      (heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
  change mvfderiv I ρ p = _
  rw [← h₁, mvfderiv_add (hg.mdifferentiableAt.comp p hk) (mdifferentiableAt_const (c := c)),
    mvfderiv_const, add_zero, mvfderiv_comp p hg.mdifferentiableAt hk, mvfderiv_eq_fderiv]
  rfl

private theorem e1a_rank_two {g : ShellE → ℝ} {z : ShellE} (hg : DifferentiableAt ℝ g z)
    {v : ShellE} (hv : shellNormal v = 0) (hgv : fderiv ℝ g z v ≠ 0) :
    Surjective (fderiv ℝ (fun u => (g u,shellNormal u)) z) := by
  let d := fderiv ℝ g z
  have hd : fderiv ℝ (fun u => (g u,shellNormal u)) z = d.prod shellNormal :=
    (hg.hasFDerivAt.prodMk shellNormal.hasFDerivAt).fderiv
  intro a
  let w : ShellE := (0,shellOne a.2)
  have hw : shellNormal w = a.2 := by simp [w]
  refine ⟨w + ((a.1 - d w) / d v) • v, ?_⟩
  rw [hd]
  apply Prod.ext
  · change d (w + ((a.1 - d w) / d v) • v) = a.1
    rw [map_add, map_smul]
    change d w + (a.1 - d w) / d v * d v = a.1
    rw [div_mul_cancel₀ _ hgv]
    ring
  · change shellNormal (w + ((a.1 - d w) / d v) • v) = a.2
    rw [map_add, map_smul, hw, hv, smul_zero, add_zero]

/-- A nonzero derivative along the original physical side yields a
nonzero vector in the kernel of the physical normal coordinate. -/
theorem e1a_boundary_derivative {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
    (j : M → W U) (hj : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ j)
    (hside : ∀ q, j q ∈ cylinderBoundary U)
    (p : M) {ρ : W U → ℝ} {c : ℝ}
    (hr : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (ρ ∘ j) p)
    {A : Set ShellE} (hA : IsOpen A) (hpA : extChartAt nativeModel (j p) (j p) ∈ A)
    {g : ShellE → ℝ} (hg : ContDiffOn ℝ ∞ g A)
    (hagree : ∀ u ∈ A ∩ range nativeModel, g u = ρ ((extChartAt nativeModel (j p)).symm u) - c) :
    Surjective (fderiv ℝ (fun u => (g u,shellNormal u)) (extChartAt nativeModel (j p) (j p))) := by
  let e := extChartAt nativeModel (j p)
  let k := e ∘ j
  have hsrc : ∀ᶠ q in 𝓝 p, j q ∈ e.source :=
    hj.continuous.continuousAt (isOpen_extChartAt_source _ |>.mem_nhds (mem_extChartAt_source _))
  have hk : MDifferentiableAt 𝓘(ℝ,Euclidean4) shellEuclidean k p := by
    have h := contMDiffAt_extChartAt (I := nativeModel) (n := ∞) (x := j p)
    exact (h.comp p (hj p)).mdifferentiableAt (by simp)
  have hD : DifferentiableAt ℝ g (k p) := (hg.contDiffAt (hA.mem_nhds hpA)).differentiableAt (by simp)
  have hAp : ∀ᶠ q in 𝓝 p, k q ∈ A := hk.continuousAt (hA.mem_nhds hpA)
  have heq : g ∘ k =ᶠ[𝓝 p] (ρ ∘ j) - fun _ => c := by
    filter_upwards [hAp,hsrc] with q hqA hqs
    have hqr := extChartAt_target_subset_range (j p) (e.map_source hqs)
    exact (hagree (k q) ⟨hqA,hqr⟩).trans
      (congrArg (fun w => ρ w - c) (e.left_inv hqs))
  have hz : shellNormal ∘ k =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hsrc] with q hqs
    exact (e1a_boundary_chart_normal (j p) (j q) hqs).1 (hside q)
  let D := mfderiv 𝓘(ℝ,Euclidean4) shellEuclidean k p
  have hd₁ : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ) (ρ ∘ j) p = (fderiv ℝ g (k p)).comp D := by
    have ha : g ∘ k + (fun _ => c) =ᶠ[𝓝 p] ρ ∘ j := by
      filter_upwards [heq] with q hq
      exact add_eq_of_eq_sub hq
    exact e1a_composed_value_derivative hk hD ha
  have hd₂ : shellNormal.comp D = 0 := by
    have hder := mfderiv_comp p (shellNormal.differentiableAt.mdifferentiableAt) hk
    rw [hz.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, shellNormal.fderiv] at hder
    exact hder.symm
  have hv : ∃ u : Euclidean4, fderiv ℝ g (k p) (D u) ≠ 0 := by
    by_contra! hn
    apply hr
    unfold Morse.IsCriticalPointAt
    rw [hd₁]
    ext u
    exact hn u
  obtain ⟨u,hu⟩ := hv
  exact e1a_rank_two hD (congrArg (fun a : Euclidean4 →L[ℝ] ℝ => a u) hd₂) hu

/-- At an interior native point the ordinary Euclidean chart derivative
inherits the nonzero ambient derivative of the neat defining function. -/
theorem e1a_interior_derivative (x : W U) {ρ : W U → ℝ} {c : ℝ}
    (hr : ¬ Morse.IsCriticalPointAt nativeModel ρ x)
    {V : Set ShellE} (hV : IsOpen V) (hxV : extChartAt nativeModel x x ∈ V)
    (hVt : V ⊆ (extChartAt nativeModel x).target)
    (hf : ContDiffOn ℝ ∞ (fun u => ρ ((extChartAt nativeModel x).symm u) - c) V) :
    Surjective (fderiv ℝ (fun u => ρ ((extChartAt nativeModel x).symm u) - c)
      (extChartAt nativeModel x x)) := by
  let e := extChartAt nativeModel x
  let f : ShellE → ℝ := fun u => ρ (e.symm u) - c
  let d := fderiv ℝ f (e x)
  have hD : DifferentiableAt ℝ f (e x) := (hf.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
  have he := (contMDiffAt_extChartAt (I := nativeModel) (n := ∞) (x := x)).mdifferentiableAt (by simp)
  have ha : f ∘ e + (fun _ => c) =ᶠ[𝓝 x] ρ := by
    have hsrc : e.source ∈ 𝓝 x :=
      (isOpen_extChartAt_source (I := nativeModel) x).mem_nhds (mem_extChartAt_source x)
    filter_upwards [hsrc] with y hy
    change ρ (e.symm (e y)) - c + c = ρ y
    rw [e.left_inv hy,sub_add_cancel]
  have hnon : d ≠ 0 := by
    intro hh
    apply hr
    unfold Morse.IsCriticalPointAt
    have hder := e1a_composed_value_derivative he hD ha
    rw [show fderiv ℝ f (e x) = 0 from hh] at hder
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : ShellE →L[ℝ] ℝ => L v) hder
  have hv : ∃ v : ShellE, d v ≠ 0 := by
    by_contra! hh
    apply hnon
    apply ContinuousLinearMap.ext
    intro v
    exact hh v
  obtain ⟨v,hv⟩ := hv
  intro r
  refine ⟨(r / d v) • v, ?_⟩
  change d ((r / d v) • v) = r
  rw [map_smul]
  exact div_mul_cancel₀ r hv

end Poincare4D.H2F
