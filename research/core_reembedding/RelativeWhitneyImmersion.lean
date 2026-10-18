import WhitneyImmersionApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Relative construction of an immersed Whitney filling. The original map
may have critical points in a compact interior core. A small cutoff affine
perturbation removes those critical points, preserves immersion in the
transition region, and is literally unchanged near every protected point
outside its compact support. No final immersed map is part of the input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.RelativeWhitneyImmersion
open Set Filter Metric Topology
open WhitneyGeneralPosition WhitneyImmersionApproximation
open scoped ContDiff

def cutoffAffine (δ : ℂ → Ambient) (ρ : ℂ → ℝ) (v w : Ambient) (z : ℂ) : Ambient :=
  δ z + ρ z • (z.re • v + z.im • w)

theorem contDiff_cutoffAffine_family {δ : ℂ → Ambient} {ρ : ℂ → ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun p : (Ambient × Ambient) × ℂ => cutoffAffine δ ρ p.1.1 p.1.2 p.2) :=
  (hδ.comp contDiff_snd).add ((hρ.comp contDiff_snd).smul
    (((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_fst.fst).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_fst.snd)))

theorem cutoffAffine_eventuallyEq {δ : ℂ → Ambient} {ρ : ℂ → ℝ}
    (v w : Ambient) {z : ℂ} (hz : z ∉ tsupport ρ) :
    cutoffAffine δ ρ v w =ᶠ[𝓝 z] δ := by
  filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with y hy
  simp only [cutoffAffine,image_eq_zero_of_notMem_tsupport hy,zero_smul,add_zero]

/-- Uniform stability is used only on a compact set where the old map already
is immersed. In particular it does not assume immersion in the core. -/
theorem exists_small_preserving_compact (δ : ℂ → Ambient) (ρ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ)
    {K : Set ℂ} (hK : IsCompact K)
    (himm : ∀ z ∈ K, Function.Injective (fderiv ℝ δ z)) :
    ∃ η : ℝ, 0 < η ∧ ∀ v w : Ambient, ‖v‖ < η → ‖w‖ < η →
      ∀ z ∈ K, Function.Injective (fderiv ℝ (cutoffAffine δ ρ v w) z) := by
  let A : (Ambient × Ambient) × ℂ → ℂ →L[ℝ] Ambient := fun p =>
    fderiv ℝ δ p.2 + (ρ p.2 •
      (Complex.reCLM.smulRight p.1.1 + Complex.imCLM.smulRight p.1.2) +
      (fderiv ℝ ρ p.2).smulRight (p.2.re • p.1.1 + p.2.im • p.1.2))
  have hA : Continuous A := by
    have hDδ : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
    have hDρ : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
    have hfirst : Continuous (fun p : (Ambient × Ambient) × ℂ =>
        Complex.reCLM.smulRight p.1.1) :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ Ambient) Complex.reCLM).continuous.comp
        continuous_fst.fst
    have hsecond : Continuous (fun p : (Ambient × Ambient) × ℂ =>
        Complex.imCLM.smulRight p.1.2) :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ Ambient) Complex.imCLM).continuous.comp
        continuous_fst.snd
    have hlin : Continuous (fun p : (Ambient × Ambient) × ℂ =>
        p.2.re • p.1.1 + p.2.im • p.1.2) :=
      ((Complex.continuous_re.comp continuous_snd).smul continuous_fst.fst).add
        ((Complex.continuous_im.comp continuous_snd).smul continuous_fst.snd)
    exact (hDδ.continuous.comp continuous_snd).add
      (((hρ.continuous.comp continuous_snd).smul (hfirst.add hsecond)).add
        (((ContinuousLinearMap.smulRightL ℝ ℂ Ambient).continuous.comp
          (hDρ.continuous.comp continuous_snd)).clm_apply hlin))
  have hderiv (v w : Ambient) (z : ℂ) :
      fderiv ℝ (cutoffAffine δ ρ v w) z = A ((v,w),z) :=
    ((hδ.differentiable (by simp) z).hasFDerivAt.add
      ((hρ.differentiable (by simp) z).hasFDerivAt.smul
        ((Complex.reCLM.hasFDerivAt.smul_const v).add
          (Complex.imCLM.hasFDerivAt.smul_const w)))).fderiv
  let O : Set ((Ambient × Ambient) × ℂ) := {p | Function.Injective (A p)}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hA
  let Q : Set ((Ambient × Ambient) × ℂ) := {(0 : Ambient × Ambient)} ×ˢ K
  have hQ : IsCompact Q := isCompact_singleton.prod hK
  have hQO : Q ⊆ O := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    have ha0 : a = 0 := ha
    subst a
    change Function.Injective (A ((0,0),z))
    simpa [A] using himm z hz
  obtain ⟨η,hη,hsub⟩ := hQ.exists_cthickening_subset_open hO hQO
  refine ⟨η,hη,fun v w hv hw z hz => ?_⟩
  rw [hderiv]
  apply hsub
  apply mem_cthickening_of_dist_le ((v,w),z) (0,z) η Q ⟨rfl,hz⟩
  simpa [Prod.dist_eq,dist_zero_right,Prod.norm_def] using (max_lt hv hw).le

/-- Remove all critical points in the supplied core and preserve immersion
elsewhere on the closed working set. The cutoff is one on a neighborhood of
the core. It can vanish near the complete prescribed boundary. -/
theorem exists_relative_immersion (δ : ℂ → Ambient) (ρ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ) (hsupp : HasCompactSupport ρ)
    {S K : Set ℂ} (hS : IsClosed S)
    (himm : ∀ z ∈ S, z ∉ K → Function.Injective (fderiv ℝ δ z))
    (hplateau : ∀ z ∈ K, ρ =ᶠ[𝓝 z] (fun _ => 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v w : Ambient, ‖v‖ < ε ∧ ‖w‖ < ε ∧
      ContDiff ℝ ∞ (cutoffAffine δ ρ v w) ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ (cutoffAffine δ ρ v w) z)) ∧
      ∀ z ∉ tsupport ρ, cutoffAffine δ ρ v w =ᶠ[𝓝 z] δ := by
  let O : Set ℂ := interior {z | ρ z = 1}
  have hKO : K ⊆ O := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr (hplateau z hz)
  let T : Set ℂ := (tsupport ρ ∩ S) ∩ Oᶜ
  have hT : IsCompact T := (hsupp.inter_right hS).inter_right isOpen_interior.isClosed_compl
  have himmT : ∀ z ∈ T, Function.Injective (fderiv ℝ δ z) :=
    fun z hz => himm z hz.1.2 (fun hzK => hz.2 (hKO hzK))
  obtain ⟨η,hη,hsmall⟩ := exists_small_preserving_compact δ ρ hδ hρ hT himmT
  obtain ⟨v,w,hv,hw,hvw⟩ := exists_small_affine_immersion δ hδ (lt_min hε hη)
  have hdiff : ContDiff ℝ ∞ (cutoffAffine δ ρ v w) :=
    hδ.add (hρ.smul ((Complex.reCLM.contDiff.smul contDiff_const).add
      (Complex.imCLM.contDiff.smul contDiff_const)))
  refine ⟨v,w,hv.trans_le (min_le_left _ _),hw.trans_le (min_le_left _ _),hdiff,?_,
    fun z hz => cutoffAffine_eventuallyEq v w hz⟩
  intro z hzS
  by_cases hzO : z ∈ O
  · have he : cutoffAffine δ ρ v w =ᶠ[𝓝 z] affinePerturb δ v w := by
      filter_upwards [isOpen_interior.mem_nhds hzO] with y hy
      have hyone : ρ y = 1 := interior_subset (s := {z | ρ z = 1}) hy
      simp only [cutoffAffine,affinePerturb,hyone,one_smul,add_assoc]
    rw [he.fderiv_eq]
    exact hvw z
  · by_cases hzs : z ∈ tsupport ρ
    · exact hsmall v w (hv.trans_le (min_le_right _ _))
        (hw.trans_le (min_le_right _ _)) z ⟨⟨hzs,hzS⟩,hzO⟩
    · rw [(cutoffAffine_eventuallyEq (δ := δ) v w hzs).fderiv_eq]
      exact himm z hzS (fun hzK => hzO (hKO hzK))

end Poincare4D.CoreReembedding.RelativeWhitneyImmersion
