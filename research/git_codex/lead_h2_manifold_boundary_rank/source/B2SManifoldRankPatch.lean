import B2SManifoldRankSard
import B2SManifoldRankCharts

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S.ManifoldRank
open CoreReembedding.RelativeWhitneyFilling (exists_interior_cutoff)
open FiniteNativePatchFamily (compact_parameter_open_tube)

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

/-- One actual relative patch. The coordinate extension and both chart
reads are required on the full compact support. -/
structure RankPatch (D : DiskInput L) (p : NativeChart L) (f : ℂ → L)
    (K A R : Set ℂ) (ε : ℝ) where
  cutoff : ℂ → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  support_inside : tsupport cutoff ⊆ R ∩ f ⁻¹' p.source
  plateau : ∀ z ∈ K, cutoff =ᶠ[𝓝 z] (fun _ => 1)
  coords : ℂ → E4
  coords_smooth : ContDiff ℝ ∞ coords
  coords_read : ∀ z ∈ tsupport cutoff, coords =ᶠ[𝓝 z] p ∘ f
  param : E4
  small : ‖param‖ < ε
  lands : MapsTo (rimMove coords cutoff param) (tsupport cutoff) p.target
  core : ℂ → L
  core_eq : core = (tsupport cutoff).piecewise (p.symm ∘ rimMove coords cutoff param) f
  smooth : Smooth core
  fixed : ∀ z ∉ tsupport cutoff, core =ᶠ[𝓝 z] f
  boundary : EqOn core D.F (sphere (0 : ℂ) 1)
  track : core '' closedBall (0 : ℂ) 1 ⊆ D.V
  rank : ∀ z ∈ A ∪ K, RankAt core z

private theorem tangent_nonzero (D : DiskInput L) (p : NativeChart L) {f : ℂ → L}
    (hbd : EqOn f D.F (sphere (0 : ℂ) 1)) {c : ℂ → E4} (hc : ContDiff ℝ ∞ c)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hsrc : f z ∈ p.source)
    (hcread : c =ᶠ[𝓝 z] p ∘ f) : fderiv ℝ c z (Complex.I*z) ≠ 0 := by
  have hsrc' : D.F z ∈ p.source := hbd hz ▸ hsrc
  have hdiff : DifferentiableAt ℝ (p ∘ D.F) z :=
    (chartAt_smooth p D.smooth hsrc').differentiableAt (by simp)
  have hcurve : Tendsto (rimCurve z) (𝓝 (0 : ℝ)) (𝓝 z) := by
    have ht := (rimCurve_deriv z).continuousAt
    simpa only [ContinuousAt, rimCurve_zero] using ht
  have heq : c ∘ rimCurve z =ᶠ[𝓝 (0 : ℝ)] (p ∘ D.F) ∘ rimCurve z := by
    filter_upwards [hcread.comp_tendsto hcurve] with t ht
    change c (rimCurve z t) = p (D.F (rimCurve z t))
    exact ht.trans (congrArg (fun q => p q) (hbd (rimCurve_mem hz t)))
  rw [tangent_deriv_eq ((hc.differentiable (by simp)) z) hdiff heq]
  intro hzero
  have hn := mem_sphere_zero_iff_norm.mp hz
  have hw := D.boundary_immersion z hn (Complex.I*z) (tangent_re_zero z hn)
    ((chart_kernel p D.smooth hsrc' _).mp hzero)
  have hz0 : z ≠ 0 := by intro he; simp [he] at hn
  exact mul_ne_zero Complex.I_ne_zero hz0 hw

private theorem continuous_rim_family {c : ℂ → E4} (hc : ContDiff ℝ ∞ c)
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    Continuous (fun q : E4 × ℂ => rimMove c ρ q.1 q.2) :=
  (hc.continuous.comp continuous_snd).add
    (((rimWeight_smooth hρ).continuous.comp continuous_snd).smul continuous_fst)

private theorem continuous_rim_derivative {c : ℂ → E4} (hc : ContDiff ℝ ∞ c)
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    Continuous (fun q : E4 × ℂ => fderiv ℝ (rimMove c ρ q.1) q.2) := by
  simp only [rimMove_fderiv hc hρ]
  exact ((hc.continuous_fderiv (by simp)).comp continuous_snd).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ E4).continuous₂.comp₂
      (((rimWeight_smooth hρ).continuous_fderiv (by simp)).comp continuous_snd) continuous_fst)

/-- Remove rank defects on one compact rim set in a native chart while
retaining full rank on the entire previously repaired compact set. -/
theorem exists_rank_patch (D : DiskInput L) (p : NativeChart L)
    (hp : p.source ⊆ D.V \ D.A) {f : ℂ → L} (hf : Smooth f)
    (hbd : EqOn f D.F (sphere (0 : ℂ) 1)) (htrack : f '' closedBall (0 : ℂ) 1 ⊆ D.V)
    {R K A : Set ℂ} (hR : IsOpen R) (hKR : K ⊆ R)
    (hK : IsCompact K) (hKs : K ⊆ sphere (0 : ℂ) 1) (hKmap : MapsTo f K p.source)
    (hA : IsCompact A) (hArank : ∀ z ∈ A, RankAt f z) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (RankPatch D p f K A R ε) := by
  have hO : IsOpen (R ∩ f ⁻¹' p.source) := hR.inter (p.open_source.preimage hf.continuous)
  obtain ⟨ρ,hρ,hC,hCsub,_,hplateau⟩ :=
    exists_interior_cutoff hK hO (subset_inter hKR hKmap)
  let C := tsupport ρ
  have hCmap : MapsTo f C p.source := fun _ hz => (hCsub hz).2
  have hKC : K ⊆ C := by
    intro z hz
    apply subset_closure
    change ρ z ≠ 0
    rw [(hplateau z hz).self_of_nhds]
    exact one_ne_zero
  obtain ⟨c,hc,hcread⟩ := exists_chart_extension p hf hC hCmap
  have htan : ∀ z ∈ K, fderiv ℝ c z (Complex.I*z) ≠ 0 :=
    fun z hz => tangent_nonzero D p hbd hc (hKs hz) (hKmap hz) (hcread z (hKC hz))
  obtain ⟨V,hVo,hV0,hV⟩ := compact_parameter_open_tube
    (fun q : E4 × ℂ => rimMove c ρ q.1 q.2) C hC p.target p.open_target
    (fun _ _ => (continuous_rim_family hc hρ).continuousAt) (by
      intro z hz
      change rimMove c ρ 0 z ∈ p.target
      rw [rimMove, smul_zero, add_zero, (hcread z hz).self_of_nhds]
      exact p.toPartialEquiv.map_source (hCmap hz))
  obtain ⟨W,hWo,hW0,hW⟩ := compact_parameter_open_tube
    (fun q : E4 × ℂ => fderiv ℝ (rimMove c ρ q.1) q.2) (A ∩ C)
    (hA.inter_right hC.isClosed) {T : ℂ →L[ℝ] E4 | Injective T}
    ContinuousLinearMap.isOpen_injective (fun _ _ => (continuous_rim_derivative hc hρ).continuousAt) (by
      intro z hz
      change Injective (fderiv ℝ (rimMove c ρ 0) z)
      rw [rimMove_fderiv hc hρ, ContinuousLinearMap.smulRight_zero, add_zero,
        (hcread z hz.2).fderiv_eq]
      exact (chart_rank p hf (hCmap hz.2)).mpr (hArank z hz.1))
  obtain ⟨δ,hδ,hδVW⟩ := Metric.mem_nhds_iff.mp ((hVo.inter hWo).mem_nhds ⟨hV0,hW0⟩)
  obtain ⟨v,hv,hvK⟩ := exists_small_rim_parameter c hc ρ hKs hplateau htan (lt_min hδ hε)
  have hvVW : v ∈ V ∩ W := hδVW (mem_ball_zero_iff.mpr (hv.trans_le (min_le_left _ _)))
  let H := rimMove c ρ v
  have hH : ContDiff ℝ ∞ H := rimMove_smooth hc hρ v
  have hHtarget : MapsTo H C p.target := fun z hz => hV v hvVW.1 z hz
  let G := C.piecewise (p.symm ∘ H) f
  have hGermOff (z : ℂ) (hz : z ∉ C) : G =ᶠ[𝓝 z] f := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact piecewise_eq_of_notMem C _ _ hy
  have hGermOn (z : ℂ) (hz : z ∈ C) : G =ᶠ[𝓝 z] p.symm ∘ H := by
    filter_upwards [hcread z hz, hf.continuous.continuousAt.preimage_mem_nhds
      (p.open_source.mem_nhds (hCmap hz))] with y hyc hys
    by_cases hy : y ∈ C
    · exact piecewise_eq_of_mem C _ _ hy
    · rw [show G y = f y from piecewise_eq_of_notMem C _ _ hy]
      change f y = p.symm (rimMove c ρ v y)
      rw [rimMove, rimWeight, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_smul,
        add_zero, show c y = p (f y) from hyc]
      exact (p.toPartialEquiv.left_inv hys).symm
  have hGs : Smooth G := by
    intro z
    by_cases hz : z ∈ C
    · exact ((p.contMDiffOn_invFun.contMDiffAt (p.open_target.mem_nhds (hHtarget hz))).comp z
        hH.contDiffAt.contMDiffAt).congr_of_eventuallyEq (hGermOn z hz)
    · exact hf.contMDiffAt.congr_of_eventuallyEq (hGermOff z hz)
  have hGsrc (z : ℂ) (hz : z ∈ C) : G z ∈ p.source := by
    rw [(hGermOn z hz).self_of_nhds]
    exact p.toPartialEquiv.map_target (hHtarget hz)
  have hGread (z : ℂ) (hz : z ∈ C) : p ∘ G =ᶠ[𝓝 z] H := by
    filter_upwards [hGermOn z hz, hH.continuous.continuousAt.preimage_mem_nhds
      (p.open_target.mem_nhds (hHtarget hz))] with y hy ht
    change G y = p.symm (H y) at hy
    change p (G y) = H y
    rw [hy]
    exact p.toPartialEquiv.right_inv ht
  have hRankOn (z : ℂ) (hz : z ∈ C) (hr : Injective (fderiv ℝ H z)) : RankAt G z :=
    (chart_rank p hGs (hGsrc z hz)).mp (by rwa [(hGread z hz).fderiv_eq])
  refine ⟨{
    cutoff := ρ
    cutoff_smooth := hρ
    compact := hC
    support_inside := hCsub
    plateau := hplateau
    coords := c
    coords_smooth := hc
    coords_read := hcread
    param := v
    small := hv.trans_le (min_le_right _ _)
    lands := hHtarget
    core := G
    core_eq := rfl
    smooth := hGs
    fixed := hGermOff
    boundary := ?_
    track := ?_
    rank := ?_ }⟩
  · intro z hz
    refine (?_ : G z = f z).trans (hbd hz)
    by_cases hzC : z ∈ C
    · rw [(hGermOn z hzC).self_of_nhds]
      change p.symm (rimMove c ρ v z) = f z
      rw [rimMove_at_circle c ρ v hz, (hcread z hzC).self_of_nhds]
      exact p.toPartialEquiv.left_inv (hCmap hzC)
    · exact (hGermOff z hzC).self_of_nhds
  · rintro _ ⟨z,hz,rfl⟩
    by_cases hzC : z ∈ C
    · exact (hp (hGsrc z hzC)).1
    · rw [(hGermOff z hzC).self_of_nhds]
      exact htrack (mem_image_of_mem f hz)
  · rintro z (hzA | hzK)
    · by_cases hzC : z ∈ C
      · exact hRankOn z hzC (hW v hvVW.2 z ⟨hzA,hzC⟩)
      · exact (rank_congr (hGermOff z hzC)).mpr (hArank z hzA)
    · exact hRankOn z (hKC hzK) (hvK z hzK)

end Poincare4D.B2S.ManifoldRank
