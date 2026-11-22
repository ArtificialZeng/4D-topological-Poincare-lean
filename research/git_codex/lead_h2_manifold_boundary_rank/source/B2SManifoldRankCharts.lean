import B2SManifoldRankTarget

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S.ManifoldRank
open CoreReembedding.RelativeWhitneyFilling (exists_interior_cutoff)
open DifferentialGeometry.Topology.PartialDiffeomorph (extendedChart)

abbrev NativeChart (L : Type) [TopologicalSpace L] [ChartedSpace E4 L] :=
  PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

abbrev Smooth (f : ℂ → L) := ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f

abbrev RankAt (f : ℂ → L) (z : ℂ) :=
  Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z)

theorem rank_congr {f g : ℂ → L} {z : ℂ} (heq : f =ᶠ[𝓝 z] g) :
    RankAt f z ↔ RankAt g z := by
  change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z) ↔ Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)
  rw [heq.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,E4))]
  let e := tangentSpaceCast 𝓘(ℝ,E4) (g z) (f z)
  exact ⟨fun h _ _ hab => h (congrArg e hab), fun h => e.injective.comp h⟩

theorem chartAt_smooth (p : NativeChart L) {f : ℂ → L} (hf : Smooth f)
    {z : ℂ} (hz : f z ∈ p.source) : ContDiffAt ℝ ∞ (p ∘ f) z :=
  ((p.contMDiffOn_toFun.contMDiffAt (p.open_source.mem_nhds hz)).comp z
    hf.contMDiffAt).contDiffAt

/-- A chart reads the kernel of the original manifold derivative at any point of its source. -/
theorem chart_kernel (p : NativeChart L) {f : ℂ → L} (hf : Smooth f)
    {z : ℂ} (hz : f z ∈ p.source) (w : TangentSpace 𝓘(ℝ,ℂ) z) :
    fderiv ℝ (p ∘ f) z w = 0 ↔ mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z w = 0 := by
  have hn : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) (p ∘ f) z : ℂ →L[ℝ] E4) = fderiv ℝ (p ∘ f) z := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hn]
  have hp : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ p (f z) :=
    p.contMDiffOn_toFun.contMDiffAt (p.open_source.mem_nhds hz)
  have hi : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ p.symm ((p ∘ f) z) :=
    p.contMDiffOn_invFun.contMDiffAt (p.open_target.mem_nhds (p.toPartialEquiv.map_source hz))
  constructor
  · intro he
    have heq : f =ᶠ[𝓝 z] p.symm ∘ (p ∘ f) := by
      filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (p.open_source.mem_nhds hz)] with y hy
      exact (p.toPartialEquiv.left_inv hy).symm
    have hchain := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,E4)) (I'' := 𝓘(ℝ,E4))
      (f := p ∘ f) (g := p.symm) z (hi.mdifferentiableAt (by simp))
      ((hp.comp z hf.contMDiffAt).mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,E4)), hchain]
    change (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) p.symm ((p ∘ f) z))
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) (p ∘ f) z) w) = 0
    let B := mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) p.symm ((p ∘ f) z)
    have he' : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) (p ∘ f) z) w =
        (0 : TangentSpace 𝓘(ℝ,E4) ((p ∘ f) z)) := he
    exact (congrArg B he').trans (map_zero B)
  · intro he
    rw [mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,E4)) (I'' := 𝓘(ℝ,E4))
      (f := f) (g := p) z (hp.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    change (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) p (f z))
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z) w) = 0
    rw [he, map_zero]

theorem chart_rank (p : NativeChart L) {f : ℂ → L} (hf : Smooth f)
    {z : ℂ} (hz : f z ∈ p.source) :
    Injective (fderiv ℝ (p ∘ f) z) ↔ RankAt f z := by
  constructor
  · intro h
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    exact h (((chart_kernel p hf hz w).mpr hw).trans (map_zero _).symm)
  · intro h
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    exact h (((chart_kernel p hf hz w).mp hw).trans (map_zero _).symm)

/-- Extend just the compact part of the actual coordinate read, with equality
of germs there. A second cutoff is supported within the original chart preimage. -/
theorem exists_chart_extension (p : NativeChart L) {f : ℂ → L} (hf : Smooth f)
    {C : Set ℂ} (hC : IsCompact C) (hmap : MapsTo f C p.source) :
    ∃ c : ℂ → E4, ContDiff ℝ ∞ c ∧ ∀ z ∈ C, c =ᶠ[𝓝 z] p ∘ f := by
  let O := f ⁻¹' p.source
  have hO : IsOpen O := p.open_source.preimage hf.continuous
  obtain ⟨σ,hσ,_,hσO,_,hσone⟩ := exists_interior_cutoff hC hO hmap
  let c : ℂ → E4 := fun z => σ z • p (f z)
  refine ⟨c, contDiff_iff_contDiffAt.mpr (fun z => ?_), ?_⟩
  · by_cases hz : z ∈ O
    · exact hσ.contDiffAt.smul (chartAt_smooth p hf hz)
    · have hz' : z ∉ tsupport σ := fun h => hz (hσO h)
      apply (contDiffAt_const (c := (0 : E4))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport σ).isOpen_compl.mem_nhds hz'] with y hy
      simp [c, image_eq_zero_of_notMem_tsupport hy]
  · intro z hz
    filter_upwards [hσone z hz] with y hy
    simp [c,hy]

theorem isOpen_rank [IsManifold 𝓘(ℝ,E4) ∞ L] {f : ℂ → L} (hf : Smooth f) :
    IsOpen {z | RankAt f z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let p : NativeChart L := extendedChart (I := 𝓘(ℝ,E4)) (f z)
  have hsrc : f z ∈ p.source := mem_extChartAt_source _
  have hc := (chartAt_smooth p hf hsrc).continuousAt_fderiv (by simp)
  have hd : fderiv ℝ (p ∘ f) z ∈ {A : ℂ →L[ℝ] E4 | Injective A} :=
    (chart_rank p hf hsrc).mpr hz
  filter_upwards [hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hd),
    hf.continuous.continuousAt.preimage_mem_nhds (p.open_source.mem_nhds hsrc)] with y hy hy'
  exact (chart_rank p hf hy').mp hy

end Poincare4D.B2S.ManifoldRank
