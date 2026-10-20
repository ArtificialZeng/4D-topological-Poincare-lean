import HeightNormalBlockInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.LocalSameTubeLevelCalibration
open ManifoldArcRealization RegularEmbeddedArcTube

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Genuine local retiming of the SAME actual tube, retaining its complete
normal labels and original axis. All inverses and the positive source rectangle
are produced internally from the true scalar crossing derivative. -/
theorem exists_local_same_tube_level_calibration
    {D : Set M} {p q : M} (T : RegularArcTube D p q)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (htrans : deriv (fun t => f (T.center t)) t₀ ≠ 0) :
    ∃ Ψ : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞,
      (t₀, 0) ∈ Ψ.source ∧
      (∀ z ∈ Ψ.source, Ψ z ∈ T.chart.source ∧ (Ψ z).2 = z.2 ∧
        f (T.chart (Ψ z)) = f (T.center z.1)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℝ, 0 < r ∧
        (∀ t v, |t-t₀| < ε → ‖v‖ ≤ r → (t,v) ∈ Ψ.source) ∧
        (∀ t, |t-t₀| < ε → Ψ (t,0) = (t,0)) := by
  let x : ArcParameters := (t₀, 0)
  let F : ArcParameters → ℝ := fun z => f (T.chart z)
  let h : ℝ → ℝ := fun t => f (T.center t)
  let S : Set ArcParameters := T.chart.source
  have hx : x ∈ T.chart.source := T.source
    (⟨t₀, ht₀⟩, ⟨0, Metric.mem_closedBall_self T.radius_pos.le⟩)
  have hF : ContDiffOn ℝ ∞ F T.chart.source := by
    have hm : ContMDiffOn ArcModel 𝓘(ℝ, ℝ) ∞ F S :=
      hf.comp_contMDiffOn T.chart.contMDiffOn
    dsimp only [ArcModel] at hm
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact contMDiffOn_iff_contDiffOn.mp hm
  have hdF : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (T.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have haxis : (fun t : ℝ => F (t, 0)) = h := by
    funext t
    exact congrArg f (T.axis t)
  have hdaxis : HasDerivAt (fun t : ℝ => F (t,0))
      ((fderiv ℝ F x) ((1 : ℝ), 0)) t₀ :=
    by simpa [Function.comp_def] using
      hdF.hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : Fin 3 → ℝ)))
  rw [haxis] at hdaxis
  have hfirst : (fderiv ℝ F x) ((1 : ℝ), 0) ≠ 0 := by
    intro hz
    exact htrans (hdaxis.deriv.trans hz)
  obtain ⟨G, hxG, hGS, hG⟩ :=
    exists_local_height_normal_coordinates T.chart.open_source hF x hx hfirst
  have hh : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.mp (hf.comp T.smooth)
  have hdh : HasDerivAt h (deriv h t₀) t₀ :=
    (hh.differentiable (by simp) t₀).hasDerivAt
  obtain ⟨e, hte, _, he, hi, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv
      hh.contDiffOn isOpen_univ (mem_univ t₀) (hdh.hasFDerivAt_equiv htrans)
  let H₀ := e.prod (OpenPartialHomeomorph.refl (Fin 3 → ℝ))
  have hH₀ : ContDiffOn ℝ ∞ H₀ H₀.source :=
    (he.comp contDiffOn_fst (fun z hz => hz.1)).prodMk contDiffOn_snd
  have hH₀inv : ContDiffOn ℝ ∞ H₀.symm H₀.target :=
    (hi.comp contDiffOn_fst (fun z hz => hz.1)).prodMk contDiffOn_snd
  let H := arcPartialDiffeomorphOfNormed H₀ hH₀ hH₀inv
  have hH (z : ArcParameters) : H z = (h z.1, z.2) := by
    exact Prod.ext (heq z.1) rfl
  have hxH : x ∈ H.source := ⟨hte, mem_univ _⟩
  have hHGaxis (t : ℝ) : H (t, 0) = G (t, 0) := by
    rw [hH, hG]
    exact Prod.ext (congrArg f (T.axis t)).symm rfl
  let Ψ := H.trans G.symm
  have hxΨ : x ∈ Ψ.source := by
    refine ⟨hxH, ?_⟩
    change H (t₀,0) ∈ G.target
    rw [hHGaxis]
    exact G.map_source hxG
  have hlaws (z : ArcParameters) (hz : z ∈ Ψ.source) :
      Ψ z ∈ T.chart.source ∧ (Ψ z).2 = z.2 ∧
        f (T.chart (Ψ z)) = f (T.center z.1) := by
    have hs : Ψ z ∈ G.source := G.map_target hz.2
    have hread : G (Ψ z) = H z := G.right_inv hz.2
    rw [hG, hH] at hread
    have hv := congrArg (Prod.snd : ArcParameters → (Fin 3 → ℝ)) hread
    have hhgt := congrArg (Prod.fst : ArcParameters → ℝ) hread
    exact ⟨hGS hs, hv, hhgt⟩
  let O : Set ArcParameters := Ψ.source ∩ G.source
  have hO : IsOpen O := Ψ.open_source.inter G.open_source
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds ⟨hxΨ, hxG⟩)
  have hrect (t : ℝ) (v : Fin 3 → ℝ) (ht : |t-t₀| < δ/2) (hv : ‖v‖ ≤ δ/2) :
      (t,v) ∈ O := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right]
    exact max_lt (ht.trans (by linarith)) (hv.trans_lt (by linarith))
  refine ⟨Ψ, hxΨ, hlaws, δ/2, half_pos hδ, δ/2, half_pos hδ, ?_, ?_⟩
  · intro t v ht hv
    exact (hrect t v ht hv).1
  · intro t ht
    have hmem := hrect t 0 ht (by simpa using (half_pos hδ).le)
    change G.symm (H (t,0)) = (t,0)
    rw [hHGaxis]
    exact G.left_inv hmem.2

end Poincare4D.LocalSameTubeLevelCalibration
