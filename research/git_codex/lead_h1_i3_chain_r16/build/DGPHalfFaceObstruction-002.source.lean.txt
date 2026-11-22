import DGPBasic
import DifferentialGeometry.Topology.FixedPoint.Brouwer

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace

namespace Poincare4D.H1.Handle.DGP

private abbrev D := closedBall (0 : ℂ) 1
private abbrev E := WithLp 2 (ℂ × ℂ)

private def clamp (z : ℂ) : ℂ := (max (1 : ℝ) ‖z‖)⁻¹ • z

private theorem clamp_cont : Continuous clamp := by
  unfold clamp
  exact ((continuous_const.max continuous_norm).inv₀ (fun z =>
    ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 ‖z‖)))).smul continuous_id

private theorem norm_clamp (z : ℂ) : ‖clamp z‖ = ‖z‖ / max 1 ‖z‖ := by
  have h : 0 < max 1 ‖z‖ := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  rw [clamp,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),div_eq_mul_inv,mul_comm]

private theorem clamp_le (z : ℂ) : ‖clamp z‖ ≤ 1 := by
  rw [norm_clamp,div_le_one (lt_of_lt_of_le (by norm_num) (le_max_left _ _))]
  exact le_max_right _ _

private theorem clamp_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : clamp z = z := by
  simp [clamp,max_eq_left hz]

private theorem clamp_eq_of_inside {z : ℂ} (hz : ‖clamp z‖ < 1) : clamp z = z := by
  apply clamp_eq
  by_contra! h
  have hZ : ‖z‖ ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans h)
  rw [norm_clamp,max_eq_right h.le,div_self hZ] at hz
  exact (lt_irrefl _ hz)

/-- Both coordinate boundary circles in a four-dimensional polydisk force
an intersection. Even the endpoint maps need only be continuous. -/
theorem coordinate_disks_must_intersect {f g : ℂ → ℂ × ℂ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hfb : ∀ z ∈ sphere (0 : ℂ) 1, f z = (z,0))
    (hgb : ∀ z ∈ sphere (0 : ℂ) 1, g z = (0,z))
    (hfo : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (hgo : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :
    ∃ x ∈ D, ∃ y ∈ D, f x = g y := by
  let C : ℂ → D := fun z => ⟨clamp z,mem_closedBall_zero_iff.mpr (clamp_le z)⟩
  have hC : Continuous C := clamp_cont.subtype_mk _
  let a (p : ℂ × ℂ) := f (C p.1)
  let b (p : ℂ × ℂ) := g (C p.2)
  have ha : Continuous a := (continuousOn_iff_continuous_domRestrict.mp hf).comp (hC.comp continuous_fst)
  have hb : Continuous b := (continuousOn_iff_continuous_domRestrict.mp hg).comp (hC.comp continuous_snd)
  let T (p : ℂ × ℂ) := (clamp (p.1 - (a p).1 + (b p).1),clamp (p.2 + (a p).2 - (b p).2))
  have hT : Continuous T :=
    (clamp_cont.comp ((continuous_fst.sub ha.fst).add hb.fst)).prodMk
      (clamp_cont.comp ((continuous_snd.add ha.snd).sub hb.snd))
  have hNorm (p : ℂ × ℂ) : ‖(WithLp.toLp 2 (T p) : E)‖ ≤ 2 := by
    rw [WithLp.prod_norm_eq_of_L2]
    apply (Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
    change ‖(T p).1‖^2 + ‖(T p).2‖^2 ≤ (2 : ℝ)^2
    have h1 : ‖(T p).1‖ ≤ 1 := clamp_le _
    have h2 : ‖(T p).2‖ ≤ 1 := clamp_le _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,pow_le_pow_left₀ (norm_nonneg _) h2 2]
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
  let h (v : E) : E := (2⁻¹ : ℝ) • WithLp.toLp 2 (T (WithLp.ofLp ((2 : ℝ) • v)))
  have hH : Continuous h := by
    have hScale : Continuous (fun v : E => (2 : ℝ) • v) := (continuous_id : Continuous (id : E → E)).const_smul (2 : ℝ)
    have hLift : Continuous (fun p : ℂ × ℂ => (WithLp.toLp 2 p : E)) := L.symm.continuous
    have hRead : Continuous (fun v : E => WithLp.ofLp v) := L.continuous
    exact (hLift.comp (hT.comp (hRead.comp hScale))).const_smul (2⁻¹ : ℝ)
  have hU (v : E) : h v ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [hNorm (WithLp.ofLp ((2 : ℝ) • v))]
  let H (v : closedBall (0 : E) 1) : closedBall (0 : E) 1 := ⟨h v,hU v⟩
  obtain ⟨v,hv⟩ := DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous H
    ((hH.comp continuous_subtype_val).subtype_mk _)
  let p := WithLp.ofLp ((2 : ℝ) • v.val)
  have hv' : (2 : ℝ)⁻¹ • WithLp.toLp 2 (T p) = v.val := congrArg Subtype.val hv
  have hfix : T p = p := by
    have he := congrArg (fun v : E => WithLp.ofLp ((2 : ℝ) • v)) hv'
    simpa [smul_smul,p] using he
  have hx := congrArg Prod.fst hfix
  have hy := congrArg Prod.snd hfix
  have hxD : ‖p.1‖ ≤ 1 := hx ▸ clamp_le _
  have hyD : ‖p.2‖ ≤ 1 := hy ▸ clamp_le _
  have ha' : a p = f p.1 := congrArg f (clamp_eq hxD)
  have hb' : b p = g p.2 := congrArg g (clamp_eq hyD)
  have hg₁ : ‖(g p.2).1‖ < 1 := by
    rcases eq_or_lt_of_le hyD with hy₀ | hy₀
    · rw [hgb _ (mem_sphere_zero_iff_norm.mpr hy₀)]; simp
    · exact mem_ball_zero_iff.mp (hgo (mem_ball_zero_iff.mpr hy₀)).1
  have hf₂ : ‖(f p.1).2‖ < 1 := by
    rcases eq_or_lt_of_le hxD with hx₀ | hx₀
    · rw [hfb _ (mem_sphere_zero_iff_norm.mpr hx₀)]; simp
    · exact mem_ball_zero_iff.mp (hfo (mem_ball_zero_iff.mpr hx₀)).2
  change clamp (p.1 - (a p).1 + (b p).1) = p.1 at hx
  change clamp (p.2 + (a p).2 - (b p).2) = p.2 at hy
  rw [ha',hb'] at hx hy
  have hxO : ‖p.1‖ < 1 := by
    apply lt_of_le_of_ne hxD
    intro he
    rw [hfb _ (mem_sphere_zero_iff_norm.mpr he),sub_self,zero_add,clamp_eq hg₁.le] at hx
    exact hg₁.ne (congrArg norm hx |>.trans he)
  have hyO : ‖p.2‖ < 1 := by
    apply lt_of_le_of_ne hyD
    intro he
    rw [hgb _ (mem_sphere_zero_iff_norm.mpr he),add_sub_cancel_left,clamp_eq hf₂.le] at hy
    exact hf₂.ne (congrArg norm hy |>.trans he)
  rw [clamp_eq_of_inside (hx.symm ▸ hxO)] at hx
  rw [clamp_eq_of_inside (hy.symm ▸ hyO)] at hy
  refine ⟨p.1,mem_closedBall_zero_iff.mpr hxD,p.2,mem_closedBall_zero_iff.mpr hyD,Prod.ext ?_ ?_⟩
  · exact (sub_eq_zero.mp (by linear_combination -hx : (f p.1).1 - (g p.2).1 = 0))
  · exact (sub_eq_zero.mp (by linear_combination hy : (f p.1).2 - (g p.2).2 = 0))

/-- The initial coordinate disks have disjoint fixed annuli of any positive radius. -/
theorem coordinate_disk_annuli_disjoint {r : ℝ} (hr : 0 < r) :
    Disjoint ((fun z : ℂ => (z,(0 : ℂ))) '' shell ℂ r)
      ((fun z : ℂ => ((0 : ℂ),z)) '' shell ℂ r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have h : z = 0 := (congrArg Prod.fst he).symm
  subst z
  have hh := hz.2
  change r ≤ ‖(0 : ℂ)‖ at hh
  rw [norm_zero] at hh
  exact (not_le_of_gt hr) hh

end Poincare4D.H1.Handle.DGP
