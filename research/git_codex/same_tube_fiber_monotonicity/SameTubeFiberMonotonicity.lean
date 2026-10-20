import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology

namespace Poincare4D.SameTubeFiberMonotonicity

abbrev NormalModel := Fin 3 → ℝ
abbrev TubeParameters := ℝ × NormalModel
abbrev ClosedCylinder (r : ℝ) := Icc (0 : ℝ) 1 × Metric.closedBall (0 : NormalModel) r

/-- The SAME normal labels, with only the time coordinate changed. -/
def sameNormalGraph (s : TubeParameters → ℝ) (r : ℝ)
    (z : ClosedCylinder r) : TubeParameters :=
  (s ((z.1 : ℝ), (z.2 : NormalModel)), (z.2 : NormalModel))

/-- The actual local axis germ forces its actual time derivative to be one.
No axis identity or smoothness outside O is assumed. -/
theorem axis_time_derivative_eq_one {O : Set TubeParameters} (hO : IsOpen O)
    {s : TubeParameters → ℝ} (hs : ContDiffOn ℝ 1 s O)
    (haxis : ∀ t : ℝ, (t, 0) ∈ O → s (t, 0) = t)
    (t : ℝ) (ht : (t, 0) ∈ O) : fderiv ℝ s (t, 0) (1, 0) = 1 := by
  have hd : DifferentiableAt ℝ s (t, 0) :=
    (hs.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hchain : HasDerivAt (fun u : ℝ => s (u, 0))
      (fderiv ℝ s (t, 0) (1, 0)) t := by
    convert hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : NormalModel))) using 1 <;> rfl
  have hmem : ∀ᶠ u : ℝ in 𝓝 t, (u, (0 : NormalModel)) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds ht)
  have heq : (fun u : ℝ => s (u, 0)) =ᶠ[𝓝 t] (fun u : ℝ => u) :=
    hmem.mono (fun u hu => haxis u hu)
  exact hchain.unique ((hasDerivAt_id t).congr_of_eventuallyEq heq)

/-- Actual compact-axis control: radius and positive derivative are produced
from local C1 smoothness and the actual axis identity. -/
theorem exists_uniform_positive_time_derivative
    {O : Set TubeParameters} (hO : IsOpen O)
    (haxisO : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : NormalModel)) ∈ O)
    {s : TubeParameters → ℝ} (hs : ContDiffOn ℝ 1 s O)
    (haxis : ∀ t : ℝ, (t, 0) ∈ O → s (t, 0) = t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : NormalModel,
      ‖v‖ ≤ r → (t, v) ∈ O ∧ 0 < fderiv ℝ s (t, v) (1, 0) := by
  let d : TubeParameters → ℝ := fun z => fderiv ℝ s z (1, 0)
  have hd : ContinuousOn d O :=
    (hs.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  let W : Set TubeParameters := O ∩ d ⁻¹' Ioi (0 : ℝ)
  have hW : IsOpen W := hd.isOpen_inter_preimage hO isOpen_Ioi
  let K : Set TubeParameters := (fun t : ℝ => (t, (0 : NormalModel))) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKW : K ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨haxisO t ht, ?_⟩
    change 0 < fderiv ℝ s (t, 0) (1, 0)
    rw [axis_time_derivative_eq_one hO hs haxis t (haxisO t ht)]
    norm_num
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hW hKW
  refine ⟨r, hr, ?_⟩
  intro t ht v hv
  apply hthick
  exact Metric.mem_cthickening_of_dist_le (t, v) (t, 0) r K ⟨t, ht, rfl⟩
    (by simpa only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)] using hv)

/-- Mean-value and compactness turn the internally supplied derivative bound
into strict fiber monotonicity and an actual closed embedding of the SAME graph. -/
theorem exists_same_normal_closed_embedding
    {O : Set TubeParameters} (hO : IsOpen O)
    (haxisO : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : NormalModel)) ∈ O)
    {s : TubeParameters → ℝ} (hs : ContDiffOn ℝ 1 s O)
    (haxis : ∀ t : ℝ, (t, 0) ∈ O → s (t, 0) = t) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : NormalModel,
        ‖v‖ ≤ r → (t, v) ∈ O ∧ 0 < fderiv ℝ s (t, v) (1, 0)) ∧
      (∀ v : NormalModel, ‖v‖ ≤ r → StrictMonoOn (fun t : ℝ => s (t, v)) (Icc 0 1)) ∧
      IsClosedEmbedding (sameNormalGraph s r) := by
  obtain ⟨r, hr, hbound⟩ := exists_uniform_positive_time_derivative hO haxisO hs haxis
  have hmono (v : NormalModel) (hv : ‖v‖ ≤ r) :
      StrictMonoOn (fun t : ℝ => s (t, v)) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    · exact hs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => (hbound t ht v hv).1)
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hd : DifferentiableAt ℝ s (t, v) :=
        (hs.contDiffAt (hO.mem_nhds (hbound t ht' v hv).1)).differentiableAt (by norm_num)
      have hchain : HasDerivAt (fun u : ℝ => s (u, v))
          (fderiv ℝ s (t, v) (1, 0)) t := by
        convert hd.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t v)) using 1 <;> rfl
      rw [hchain.deriv]
      exact (hbound t ht' v hv).2
  have hsource (z : ClosedCylinder r) : ((z.1 : ℝ), (z.2 : NormalModel)) ∈ O :=
    (hbound _ z.1.property _ (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property)).1
  have hc : Continuous (sameNormalGraph s r) := by
    exact (hs.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd)) hsource).prodMk
      (continuous_subtype_val.comp continuous_snd)
  refine ⟨r, hr, hbound, hmono, hc.isClosedEmbedding ?_⟩
  intro z w he
  have hv : (z.2 : NormalModel) = (w.2 : NormalModel) := congrArg Prod.snd he
  have hv' : z.2 = w.2 := Subtype.ext hv
  have ht : (z.1 : ℝ) = (w.1 : ℝ) := by
    apply (hmono (z.2 : NormalModel) (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property)).injOn
      z.1.property w.1.property
    have hh := congrArg Prod.fst he
    change s ((z.1 : ℝ), (z.2 : NormalModel)) = s ((w.1 : ℝ), (w.2 : NormalModel)) at hh
    simpa only [hv] using hh
  exact Prod.ext (Subtype.ext ht) hv'

end Poincare4D.SameTubeFiberMonotonicity
