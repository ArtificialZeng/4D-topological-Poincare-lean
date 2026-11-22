import H2KSmoothSlit
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff

namespace Poincare4D.H2K
open H2L

private theorem smoothSlit_fiber_surjective {r : ℝ} (hr : 0 < r) (t : unitInterval) (f : ℝ) :
    Surjective (fun g => (smoothSlitPush hr (t,(g,f))).1) := by
  intro y
  let a := min y (-8*r)
  let b := max y (8*r)
  have ha : a ≤ -8*r := min_le_right _ _
  have hb : 8*r ≤ b := le_max_right _ _
  have ha' : a ≤ y := min_le_left _ _
  have hb' : y ≤ b := le_max_left _ _
  have hf := (smoothSlitPush_continuous hr).fst.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous (fun g : ℝ => (t,(g,f))))
  have hpa := smoothSlitPush_fixed hr t (a,f) (Or.inl ((show 8*r ≤ -a by linarith).trans (neg_le_abs _)))
  have hpb := smoothSlitPush_fixed hr t (b,f) (Or.inl (hb.trans (le_abs_self _)))
  have hy : y ∈ Icc (smoothSlitPush hr (t,(a,f))).1 (smoothSlitPush hr (t,(b,f))).1 := by
    rw [hpa,hpb]
    exact ⟨ha',hb'⟩
  obtain ⟨g,_,hg⟩ := intermediate_value_Icc (ha'.trans hb') hf.continuousOn hy
  exact ⟨g,hg⟩

def slitHalf {r : ℝ} (hr : 0 < r) (s : Bool) : Set (ℝ × ℝ) :=
  {p | -smoothFall hr p.2 ≤ p.1 ∧ if s then 0 ≤ p.2 else p.2 ≤ 0}

theorem smoothSlit_images {r : ℝ} (hr : 0 < r) (s : Bool) :
    (fun p => smoothSlitPush hr (1,p)) '' sharedHalf s = slitHalf hr s := by
  have hzero (f : ℝ) : (smoothSlitPush hr (1,(0,f))).1 = -smoothFall hr f := by
    simp [smoothSlitPush,rimGate_plateau hr (show |(0:ℝ)| ≤ 4*r by simp; positivity)]
  ext p
  constructor
  · rintro ⟨⟨g,f⟩,⟨hg,hf⟩,rfl⟩
    have h := (smoothSlit_fiber_strict hr 1 f).monotone hg
    rw [hzero] at h
    exact ⟨h,hf⟩
  · rintro ⟨hg,hf⟩
    obtain ⟨g,hg'⟩ := smoothSlit_fiber_surjective hr 1 p.2 p.1
    have h : 0 ≤ g := (smoothSlit_fiber_strict hr 1 p.2).le_iff_le.mp
      ((hzero p.2).trans_le (hg.trans_eq hg'.symm))
    exact ⟨(g,p.2),⟨h,hf⟩,Prod.ext hg' rfl⟩


theorem slitInverse_smooth_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (slitInverse hr : ℝ → ℝ) x := by
  let e := (slitInverse hr).toHomeomorph.symm
  let u := e.symm x
  have hu : 0 < u := by
    change 0 < slitInverse hr x
    rw [← slitInverse_zero hr]
    exact (slitInverse hr).strictMono hx
  have he : (e : ℝ → ℝ) =ᶠ[𝓝 u] H2L.slitProfile r := by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    change y*Real.smoothTransition (|y|/r) = y*Real.smoothTransition (y/r)
    rw [abs_of_pos hy]
  have C : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hD := (C.differentiable (by simp) (u/r)).hasDerivAt
  have hArg : HasDerivAt (fun y : ℝ => y/r) (1/r) u := (hasDerivAt_id u).div_const r
  have hQ := hD.comp (h := fun y : ℝ => y/r) u hArg
  have hφ := (hasDerivAt_id u).mul hQ
  have hφ' : HasDerivAt (H2L.slitProfile r) (Real.smoothTransition (u/r)+u*(deriv Real.smoothTransition (u/r)/r)) u := by
    change HasDerivAt (id * (Real.smoothTransition ∘ fun y : ℝ => y/r)) _ _
    simpa only [one_mul,div_eq_mul_inv,mul_one,add_comm,id_eq,Function.comp_apply] using hφ
  have hpos : 0 < Real.smoothTransition (u/r)+u*(deriv Real.smoothTransition (u/r)/r) := by
    exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (div_pos hu hr))
      (mul_nonneg hu.le (div_nonneg Real.smoothTransition.monotone.deriv_nonneg hr.le))
  exact e.toOpenPartialHomeomorph.contDiffAt_symm_deriv hpos.ne' (mem_univ x)
    (hφ'.congr_of_eventuallyEq he) ((slitProfile_smooth r).contDiffAt.congr_of_eventuallyEq he)

theorem smoothFall_smooth_off_tip {r f : ℝ} (hr : 0 < r) (hf : f ≠ 0) :
    ContDiffAt ℝ ∞ (smoothFall hr) f := by
  have h : ContDiffAt ℝ ∞ (fun y : ℝ => |y|) f := contDiffAt_abs (n := ⊤) hf
  exact ((slitInverse_smooth_pos hr (abs_pos.2 hf)).comp f h).mul
    (contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp f
      (((contDiffAt_const.mul h).sub contDiffAt_const).div_const _)))

end Poincare4D.H2K
