import HeightNormalBlockInverse
import SameTubeFiberMonotonicity
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.WholeSplicedTubePartialDiffeomorph
open ManifoldArcRealization LocalSameTubeLevelCalibration SameTubeFiberMonotonicity

/-- A genuinely OPEN product around the whole axis, including both ends. -/
def openCylinder (s : ℝ) : Set ArcParameters :=
  Ioo (-s) (1+s) ×ˢ Metric.ball (0 : Fin 3 → ℝ) s

theorem openCylinder_isOpen (s : ℝ) : IsOpen (openCylinder s) :=
  isOpen_Ioo.prod Metric.isOpen_ball

/-- Global axis identity and C1 smoothness internally produce a single safe
expanded time-cylinder with positive time derivative throughout. -/
theorem exists_safe_positive_open_cylinder
    {G : ArcParameters → ArcParameters} (hG : ContDiff ℝ ∞ G)
    (haxis : ∀ t : ℝ, G (t,0) = (t,0))
    {O : Set ArcParameters} (hO : IsOpen O)
    (haxisO : ∀ t ∈ Icc (0 : ℝ) 1, (t,(0 : Fin 3 → ℝ)) ∈ O) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ openCylinder s,
      z ∈ O ∧ 0 < fderiv ℝ (fun w => (G w).1) z ((1 : ℝ),0) := by
  let F : ArcParameters → ℝ := fun z => (G z).1
  have hF : ContDiff ℝ 1 F := (contDiff_fst.comp hG).of_le (by norm_num)
  let d : ArcParameters → ℝ := fun z => fderiv ℝ F z ((1 : ℝ),0)
  have hd : ContinuousOn d (univ : Set ArcParameters) :=
    (hF.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).clm_apply
      continuousOn_const
  have hd' : Continuous d := continuousOn_univ.mp hd
  let W : Set ArcParameters := O ∩ d ⁻¹' Ioi (0 : ℝ)
  have hW : IsOpen W := hO.inter (hd'.isOpen_preimage _ isOpen_Ioi)
  let K : Set ArcParameters := (fun t : ℝ => (t,(0 : Fin 3 → ℝ))) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKW : K ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨haxisO t ht, ?_⟩
    change 0 < fderiv ℝ F (t,0) ((1 : ℝ),0)
    rw [axis_time_derivative_eq_one isOpen_univ hF.contDiffOn
      (fun t _ => congrArg Prod.fst (haxis t)) t (mem_univ _)]
    norm_num
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hW hKW
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro z hz
  change z.1 ∈ Ioo (-(δ/2)) (1+δ/2) ∧ z.2 ∈ Metric.ball 0 (δ/2) at hz
  have hv : ‖z.2‖ < δ/2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
  have hnear : z ∈ Metric.cthickening δ K := by
    by_cases hneg : z.1 < 0
    · apply Metric.mem_cthickening_of_dist_le z (0,0) δ K
        ⟨0, by constructor <;> norm_num, rfl⟩
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
      apply max_le
      · rw [abs_of_neg hneg]
        linarith [hz.1.1]
      · exact hv.le.trans (half_le_self hδ.le)
    · by_cases hle : z.1 ≤ 1
      · apply Metric.mem_cthickening_of_dist_le z (z.1,0) δ K
          ⟨z.1, ⟨le_of_not_gt hneg, hle⟩, rfl⟩
        simpa only [Prod.dist_eq, dist_self, dist_zero_right,
          max_eq_right (norm_nonneg z.2)] using hv.le.trans (half_le_self hδ.le)
      · apply Metric.mem_cthickening_of_dist_le z (1,0) δ K
          ⟨1, by constructor <;> norm_num, rfl⟩
        rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]
        apply max_le
        · rw [abs_of_pos (by linarith : 0 < z.1-1)]
          linarith [hz.1.2]
        · exact hv.le.trans (half_le_self hδ.le)
  exact hthick hnear

/-- Strict monotonicity on the EXPANDED open time interval gives genuine
injectivity on a whole open product, preserving the actual normal labels. -/
theorem injOn_of_positive_time_derivative
    {G : ArcParameters → ArcParameters} (hG : ContDiff ℝ ∞ G)
    (hnormal : ∀ z, (G z).2 = z.2) (s : ℝ)
    (hpos : ∀ z ∈ openCylinder s,
      0 < fderiv ℝ (fun w => (G w).1) z ((1 : ℝ),0)) :
    InjOn G (openCylinder s) := by
  let F : ArcParameters → ℝ := fun z => (G z).1
  have hF : ContDiff ℝ 1 F := (contDiff_fst.comp hG).of_le (by norm_num)
  have hmono (v : Fin 3 → ℝ) (hv : v ∈ Metric.ball (0 : Fin 3 → ℝ) s) :
      StrictMonoOn (fun t : ℝ => F (t,v)) (Ioo (-s) (1+s)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-s) (1+s))
    · exact (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro t ht
      have hchain : HasDerivAt (fun u : ℝ => F (u,v))
          (fderiv ℝ F (t,v) ((1 : ℝ),0)) t := by
        convert (hF.differentiable_one _).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t v)) using 1 <;> rfl
      rw [hchain.deriv]
      exact hpos (t,v) ⟨interior_subset ht, hv⟩
  intro z hz w hw he
  have hv : z.2 = w.2 := (hnormal z).symm.trans ((congrArg Prod.snd he).trans (hnormal w))
  have ht : z.1 = w.1 := by
    apply (hmono z.2 hz.2).injOn hz.1 hw.1
    have hh := congrArg Prod.fst he
    change F (z.1,z.2) = F (w.1,w.2) at hh
    simpa only [hv] using hh
  exact Prod.ext ht hv

/-- Local invertibility at each point of the same open cylinder is a proved
block inverse, not an extra global or local inverse hypothesis. -/
theorem exists_local_spliced_coordinates
    {G : ArcParameters → ArcParameters} (hG : ContDiff ℝ ∞ G)
    (hnormal : ∀ z, (G z).2 = z.2)
    {S : Set ArcParameters} (hS : IsOpen S)
    (hpos : ∀ z ∈ S, 0 < fderiv ℝ (fun w => (G w).1) z ((1 : ℝ),0))
    (x : ArcParameters) (hx : x ∈ S) :
    ∃ C : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞,
      x ∈ C.source ∧ C.source ⊆ S ∧ ∀ z, C z = G z := by
  obtain ⟨C, hxC, hCS, heq⟩ := exists_local_height_normal_coordinates hS
    (contDiff_fst.comp hG).contDiffOn x hx (ne_of_gt (hpos x hx))
  refine ⟨C, hxC, hCS, ?_⟩
  intro z
  rw [heq]
  exact Prod.ext rfl (hnormal z).symm

end Poincare4D.WholeSplicedTubePartialDiffeomorph
