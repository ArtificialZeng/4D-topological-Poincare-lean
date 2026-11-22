import B2SSmallSliceChart
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology Manifold
open scoped ContDiff Manifold

namespace Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

local notation "Iₜ" => 𝓘(ℝ,ℝ)
local notation "I𝕊" => (𝓡 1)
local notation "I₄" => 𝓘(ℝ,E4)

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
variable {D : DiskInput L}

def radialMovieRadius (r t : ℝ) : ℝ :=
  r + (1 - r) * Real.smoothTransition t

theorem radialMovieRadius_mem_Icc {r : ℝ} (hr : r ≤ 1) (t : ℝ) :
    radialMovieRadius r t ∈ Icc r 1 := by
  have hnonneg : 0 ≤ (1 - r) * Real.smoothTransition t :=
    mul_nonneg (sub_nonneg.mpr hr) (Real.smoothTransition.nonneg t)
  have hle : (1 - r) * Real.smoothTransition t ≤ (1 - r) * 1 :=
    mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (sub_nonneg.mpr hr)
  exact ⟨by unfold radialMovieRadius; linarith, by unfold radialMovieRadius; linarith⟩

theorem radialMovieRadius_contDiff (r : ℝ) : ContDiff ℝ ∞ (radialMovieRadius r) :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

def radialMovie (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle) : L :=
  R.G (radialMovieRadius r p.1 • p.2.val)

def radialMovieGraph (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle) : ℝ × L :=
  (p.1, radialMovie R r p)

def radialMovieSpatialImage (R : RadialDisk D) (r : ℝ) : Set L :=
  R.G '' (closedBall (0 : ℂ) 1 \ ball 0 r)

private theorem circle_inclusion_smooth :
    ContMDiff I𝕊 𝓘(ℝ,ℂ) ∞ (Subtype.val : Circle → ℂ) :=
  contMDiff_coe_sphere

theorem radialMovie_smooth (R : RadialDisk D) (r : ℝ) :
    ContMDiff ((Iₜ).prod I𝕊) I₄ ∞ (radialMovie R r) :=
  R.smooth.comp
    (((radialMovieRadius_contDiff r).contMDiff.comp contMDiff_fst).smul
      (circle_inclusion_smooth.comp contMDiff_snd))

private theorem scaled_circle_mem_closedBall {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (z : Circle) : s • z.val ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le,
    mem_sphere_zero_iff_norm.mp z.property, mul_one]
  exact hs1

private theorem radialMovie_slice_derivative_injective (R : RadialDisk D) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℝ) (z : Circle) :
    Injective (mfderiv I𝕊 I₄ (fun w : Circle => radialMovie R r (t, w)) z) := by
  let s := radialMovieRadius r t
  have hs0 : 0 < s := hr0.trans_le (radialMovieRadius_mem_Icc hr1 t).1
  have hs1 : s ≤ 1 := (radialMovieRadius_mem_Icc hr1 t).2
  let S : ℂ →L[ℝ] ℂ := s • ContinuousLinearMap.id ℝ ℂ
  have hS : Injective S := by
    intro v w h
    change s • v = s • w at h
    have e := congrArg (fun u : ℂ => s⁻¹ • u) h
    simpa only [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] using e
  let c : Circle → ℂ := Subtype.val
  have hc := circle_inclusion_smooth
  have hcInj : Injective (mfderiv I𝕊 𝓘(ℝ,ℂ) c z) := by
    have h := injective_mvfderiv_subtypeVal_sphere (n := 1) z
    intro u v huv
    apply h
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)) huv
  have hScale : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) S (c z) = S := by
    rw [mfderiv_eq_fderiv, S.fderiv]
    rfl
  have hSmoothS : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ S := S.contDiff.contMDiff
  have hSc := hSmoothS.comp hc
  change Injective (mfderiv I𝕊 I₄ (R.G ∘ (S ∘ c)) z)
  rw [mfderiv_comp z ((R.smooth _).mdifferentiableAt (by simp))
    ((hSc z).mdifferentiableAt (by simp))]
  rw [mfderiv_comp z ((hSmoothS (c z)).mdifferentiableAt (by simp))
    ((hc z).mdifferentiableAt (by simp)), hScale]
  exact (R.immersion _ (scaled_circle_mem_closedBall hs0 hs1 z)).comp (hS.comp hcInj)

theorem radialMovie_slice_smoothEmbedding [IsManifold I₄ ∞ L] [T2Space L]
    (R : RadialDisk D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℝ) :
    IsSmoothEmbedding I𝕊 I₄ ∞ (fun z : Circle => radialMovie R r (t, z)) := by
  have hs : ContMDiff I𝕊 I₄ ∞ (fun z : Circle => radialMovie R r (t, z)) :=
    (radialMovie_smooth R r).comp (contMDiff_const.prodMk contMDiff_id)
  have hρ := radialMovieRadius_mem_Icc hr1 t
  have hi : Injective (fun z : Circle => radialMovie R r (t, z)) :=
    R.rings _ (hr0.trans_le hρ.1) hρ.2
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  exact ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
    (by simp) hs (radialMovie_slice_derivative_injective R hr0 hr1 t),
    (hs.continuous.isClosedEmbedding hi).isEmbedding⟩

theorem radialMovieGraph_smooth (R : RadialDisk D) (r : ℝ) :
    ContMDiff ((Iₜ).prod I𝕊) ((Iₜ).prod I₄) ∞ (radialMovieGraph R r) :=
  contMDiff_fst.prodMk (radialMovie_smooth R r)

private theorem radialMovieGraph_derivative_injective (R : RadialDisk D) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (p : ℝ × Circle) :
    Injective (mfderiv ((Iₜ).prod I𝕊) ((Iₜ).prod I₄) (radialMovieGraph R r) p) := by
  have hk := ((radialMovie_smooth R r) p).mdifferentiableAt (by simp)
  intro u v huv
  change mfderiv ((Iₜ).prod I𝕊) ((Iₜ).prod I₄)
      (fun q : ℝ × Circle => (q.1, radialMovie R r q)) p u =
    mfderiv ((Iₜ).prod I𝕊) ((Iₜ).prod I₄)
      (fun q : ℝ × Circle => (q.1, radialMovie R r q)) p v at huv
  rw [mfderiv_prodMk mdifferentiableAt_fst hk] at huv
  have htime : u.1 = v.1 := by
    have h := congrArg Prod.fst huv
    rw [mfderiv_fst] at h
    exact h
  have hspace := congrArg Prod.snd huv
  change mfderiv ((Iₜ).prod I𝕊) I₄ (radialMovie R r) p u =
    mfderiv ((Iₜ).prod I𝕊) I₄ (radialMovie R r) p v at hspace
  rw [mfderiv_prod_eq_add_apply hk, mfderiv_prod_eq_add_apply hk, htime] at hspace
  exact Prod.ext htime (radialMovie_slice_derivative_injective R hr0 hr1 p.1 p.2
    (add_left_cancel hspace))

theorem radialMovieGraph_compact_time (R : RadialDisk D) (r : ℝ)
    {T : Set ℝ} (hT : IsCompact T) :
    IsCompact ((radialMovieGraph R r) '' (T ×ˢ (univ : Set Circle))) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  exact (hT.prod isCompact_univ).image (radialMovieGraph_smooth R r).continuous

theorem radialMovieGraph_proper_smoothEmbedding [IsManifold I₄ ∞ L] [T2Space L]
    (R : RadialDisk D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsProperMap (radialMovieGraph R r) ∧
    IsSmoothEmbedding ((Iₜ).prod I𝕊) ((Iₜ).prod I₄) ∞ (radialMovieGraph R r) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  have hg := radialMovieGraph_smooth R r
  have hp : IsProperMap (radialMovieGraph R r) :=
    isProperMap_of_comp_of_t2 hg.continuous continuous_fst isProperMap_fst_of_compactSpace
  have hi : Injective (radialMovieGraph R r) := by
    rintro ⟨t, z⟩ ⟨s, w⟩ h
    have he : t = s := congrArg Prod.fst h
    subst s
    have hρ := radialMovieRadius_mem_Icc hr1 t
    exact Prod.ext rfl (R.rings _ (hr0.trans_le hρ.1) hρ.2 (congrArg Prod.snd h))
  have hE := IsClosedEmbedding.of_continuous_injective_isClosedMap
    hg.continuous hi hp.isClosedMap
  exact ⟨hp, ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
    (by simp) hg (radialMovieGraph_derivative_injective R hr0 hr1), hE.isEmbedding⟩⟩

theorem radialMovieGraph_image_control (R : RadialDisk D) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsCompact (radialMovieSpatialImage R r) ∧
    radialMovieSpatialImage R r ⊆ D.V \ D.A ∧
    range (radialMovieGraph R r) ⊆ (univ : Set ℝ) ×ˢ radialMovieSpatialImage R r := by
  refine ⟨((isCompact_closedBall (0 : ℂ) 1).inter_right isOpen_ball.isClosed_compl).image
    R.smooth.continuous, ?_, ?_⟩
  · exact (image_mono sdiff_subset).trans R.image_in
  · rintro _ ⟨⟨t, z⟩, rfl⟩
    have hρ := radialMovieRadius_mem_Icc hr1 t
    have hpos := hr0.trans_le hρ.1
    refine ⟨mem_univ _, mem_image_of_mem R.G ⟨scaled_circle_mem_closedBall hpos hρ.2 z, ?_⟩⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le,
      mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact not_lt_of_ge hρ.1

/-- The chart and radius are the actual witnesses from the small-slice theorem.
The joint movie keeps the original parameter at both plateaus. -/
theorem exists_small_physical_radial_time_graph
    (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold I₄ ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : RadialDisk D) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 L),
      0 < r ∧ r < 1 ∧
      ContMDiffOn I₄ I₄ ∞ e e.source ∧
      ContMDiffOn I₄ I₄ ∞ e.symm e.target ∧
      e.target ⊆ D.V \ D.A ∧
      (∀ z ∈ closedBall (0 : ℂ) r, (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z) ∧
      ContMDiff ((Iₜ).prod I𝕊) I₄ ∞ (radialMovie R r) ∧
      (∀ t, IsSmoothEmbedding I𝕊 I₄ ∞ (fun z : Circle => radialMovie R r (t, z))) ∧
      IsProperMap (radialMovieGraph R r) ∧
      IsSmoothEmbedding ((Iₜ).prod I𝕊) ((Iₜ).prod I₄) ∞ (radialMovieGraph R r) ∧
      IsCompact (radialMovieSpatialImage R r) ∧
      radialMovieSpatialImage R r ⊆ D.V \ D.A ∧
      range (radialMovieGraph R r) ⊆ (univ : Set ℝ) ×ˢ radialMovieSpatialImage R r ∧
      (∀ t ≤ 0, ∀ z : Circle, radialMovie R r (t, z) = e (r • z.val, 0)) ∧
      (∀ t ≥ 1, ∀ z : Circle, radialMovie R r (t, z) = D.F z.val) := by
  obtain ⟨r, e, hr0, hr1, he, hei, hs, hclosed⟩ := exists_small_physical_planar_chart L D R
  obtain ⟨hp, hge⟩ := radialMovieGraph_proper_smoothEmbedding R hr0 hr1.le
  obtain ⟨hc, hsafe, himage⟩ := radialMovieGraph_image_control R hr0 hr1.le
  refine ⟨r, e, hr0, hr1, he, hei, hs, hclosed, radialMovie_smooth R r,
    radialMovie_slice_smoothEmbedding R hr0 hr1.le, hp, hge, hc, hsafe, himage, ?_, ?_⟩
  · intro t ht z
    have hz : r • z.val ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
        mem_sphere_zero_iff_norm.mp z.property, mul_one]
    simpa only [radialMovie, radialMovieRadius, Real.smoothTransition.zero_of_nonpos ht,
      mul_zero, add_zero] using (hclosed _ hz).2.symm
  · intro t ht z
    have hρ : radialMovieRadius r t = 1 := by
      rw [radialMovieRadius, Real.smoothTransition.one_of_one_le ht, mul_one]
      ring
    simpa only [radialMovie, hρ, one_smul] using R.boundary z

end Poincare4D.B2S
