import ActualWhiteheadLiftedClasp

noncomputable section
set_option autoImplicit false
open Set Function Topology Real Metric

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

/-- Read the angular coordinate and one real normal coordinate of the
actual solid torus. The complementary depth is the imaginary coordinate. -/
def annularProjection (x : Real.Angle × ℂ) : Real.Angle × ℝ :=
  (x.1, x.2.re + x.2.im/2)

theorem continuous_annularProjection : Continuous annularProjection :=
  continuous_fst.prodMk
    ((Complex.continuous_re.comp continuous_snd).add
      ((Complex.continuous_im.comp continuous_snd).div_const 2))

def annularEdgeRead (p : ℝ × ℝ) : Real.Angle × ℝ := annularProjection (spanMap p)

theorem continuous_annularEdgeRead : Continuous annularEdgeRead :=
  continuous_annularProjection.comp continuous_spanMap

def annularCrossPhase : ℝ := 15/128 + spanCap (1/2)

def annularLowSource (u : ℝ) : ℝ × ℝ := (annularCrossPhase,u)

def annularHighSource (u : ℝ) : ℝ × ℝ := (annularCrossPhase+2*π,u/2)

theorem annularCrossPhase_mem : annularCrossPhase ∈ Icc (15/128 : ℝ) (1/8) := by
  have h₀ := spanCap_nonneg (1/2)
  have h₁ := spanCap_le (1/2)
  unfold spanD at h₁
  constructor <;> unfold annularCrossPhase <;> linarith

theorem annular_weight_pos (r : ℝ) : 0 < (WI r).re + (WI r).im/2 := by
  have h := clamp01_nonneg ((r - (3 / 8 - 1 / 128)) * 64)
  change 0 ≤ kapS r at h
  rw [WI_re,WI_im]
  linarith

theorem annularEdgeRead_height (r u : ℝ) :
    (annularEdgeRead (r,u)).2 = u * ((WI r).re + (WI r).im/2) := by
  change ((u : ℂ) * WI r).re + ((u : ℂ) * WI r).im/2 = _
  rw [Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

theorem annular_low_high_height (r u v : ℝ) (hr : r ∈ Icc (-(1/8) : ℝ) (1/8)) :
    (annularEdgeRead (r,u)).2 = u/8 ∧
    (annularEdgeRead (r+2*π,v)).2 = v/4 := by
  rw [annularEdgeRead_height,annularEdgeRead_height,
    WI_of_le (by linarith [hr.2]), WI_of_ge (by linarith [hr.1,pi_gt']),
    liq_re_eq,liq_im_eq,lq_re_eq,lq_im_eq]
  constructor <;> ring

private theorem abs_eq_one_of_unit_bound {u : ℝ} (h₁ : |u| ≤ 1) (h₂ : ¬ |u| < 1) :
    u = 1 ∨ u = -1 := by
  have he := le_antisymm h₁ (le_of_not_gt h₂)
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h] at he
    exact Or.inr (by linarith)
  · exact Or.inl ((abs_of_nonneg h).symm.trans he)

private theorem cap_of_signed_half {u : ℝ} (hu : u = 1 ∨ u = -1) :
    spanCap (u/2) = spanCap (1/2) := by
  rcases hu with rfl | rfl
  · rfl
  · unfold spanCap
    rw [show ((-1 : ℝ)/2)^2 = (1/2)^2 by norm_num]

/-- Equality across one angular period forces the genuine right cap and
the original straight side. Both crossing parameters are fixed by it. -/
theorem original_annular_cross_of_shift {r u v : ℝ}
    (hr : r ∈ Icc (-(1/8) : ℝ) (1/8))
    (hp : (r,u) ∈ spanEdge) (hq : (r+2*π,v) ∈ spanEdge)
    (he : annularEdgeRead (r,u) = annularEdgeRead (r+2*π,v)) :
    (u = 1 ∨ u = -1) ∧ r = annularCrossPhase ∧ v = u/2 := by
  obtain ⟨hl,hh⟩ := annular_low_high_height r u v hr
  have h2 := congrArg Prod.snd he
  rw [hl,hh] at h2
  have hv : v = u/2 := by linarith
  obtain ⟨⟨hpu,_,_⟩,hpn⟩ := mem_spanEdge.mp hp
  obtain ⟨⟨_,_,hqr⟩,hqn⟩ := mem_spanEdge.mp hq
  have hvLt : |v| < 1 := by
    rw [hv,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hR : r+2*π = spanB + spanCap v := by
    change r+2*π ≤ spanB + spanCap v at hqr
    refine le_antisymm hqr (le_of_not_gt fun hlt => hqn (mem_spanInner.mpr ⟨hvLt,?_,hlt⟩))
    change spanA - spanCap v < r+2*π
    unfold spanA
    linarith [spanCap_nonneg v,hr.1,pi_gt']
  have hLoc : r = 15/128 + spanCap v := by
    unfold spanB at hR
    linarith
  have hs : u = 1 ∨ u = -1 := abs_eq_one_of_unit_bound hpu (fun hu =>
    hpn (mem_spanInner.mpr ⟨hu,by
      change spanA - spanCap u < r
      unfold spanA
      linarith [spanCap_nonneg u,spanCap_nonneg v,hLoc],by
      change r < spanB + spanCap u
      unfold spanB
      linarith [spanCap_nonneg u,hr.2,pi_gt']⟩))
  refine ⟨hs,?_,hv⟩
  rw [hLoc,hv,cap_of_signed_half hs]
  rfl

theorem annular_cross_source_mem {u : ℝ} (hu : u = 1 ∨ u = -1) :
    annularLowSource u ∈ spanEdge ∧ annularHighSource u ∈ spanEdge := by
  have hAbs : |u| = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hs := cap_of_signed_half hu
  have hPhase : annularCrossPhase+2*π = spanB + spanCap (u/2) := by
    unfold annularCrossPhase spanB
    rw [hs]
    ring
  have hLow := annularCrossPhase_mem.1
  have hHigh := annularCrossPhase_mem.2
  have hu2 : |u/2| ≤ (1:ℝ) := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),hAbs]
    norm_num
  have hπ := pi_gt'
  constructor
  · refine mem_spanEdge.mpr ⟨mem_spanDomain.mpr ⟨hAbs.le,?_,?_⟩,?_⟩
    · change spanA - spanCap u ≤ annularCrossPhase
      unfold spanA
      linarith [spanCap_nonneg u]
    · change annularCrossPhase ≤ spanB + spanCap u
      unfold spanB
      linarith [spanCap_nonneg u]
    · intro h
      have ht := (mem_spanInner.mp h).1
      change |u| < 1 at ht
      linarith
  · refine mem_spanEdge.mpr ⟨mem_spanDomain.mpr ⟨hu2,?_,hPhase.le⟩,?_⟩
    · change spanA - spanCap (u/2) ≤ annularCrossPhase+2*π
      unfold spanA
      linarith [spanCap_nonneg (u/2)]
    · intro h
      exact (mem_spanInner.mp h).2.2.ne hPhase

theorem annular_cross_point_read (u : ℝ) :
    annularEdgeRead (annularLowSource u) = ((annularCrossPhase : Real.Angle),u/8) ∧
    annularEdgeRead (annularHighSource u) = ((annularCrossPhase : Real.Angle),u/8) := by
  have hr : annularCrossPhase ∈ Icc (-(1/8) : ℝ) (1/8) :=
    ⟨by linarith [annularCrossPhase_mem.1],annularCrossPhase_mem.2⟩
  obtain ⟨hl,hh⟩ := annular_low_high_height annularCrossPhase u (u/2) hr
  refine ⟨Prod.ext rfl hl,Prod.ext ?_ (hh.trans (by ring))⟩
  change ((annularCrossPhase+2*π : ℝ) : Real.Angle) = (annularCrossPhase : Real.Angle)
  rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]

/-- The complete annular projection of the original capsule edge has
exactly the two indicated unordered double source pairs. -/
theorem original_annular_edge_eq_iff {p q : ℝ × ℝ} (hp : p ∈ spanEdge) (hq : q ∈ spanEdge) :
    annularEdgeRead p = annularEdgeRead q ↔ p = q ∨ ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
      ((p = annularLowSource u ∧ q = annularHighSource u) ∨
        (q = annularLowSource u ∧ p = annularHighSource u)) := by
  constructor
  · intro he
    have hr : (p.1 : Real.Angle) = (q.1 : Real.Angle) := congrArg Prod.fst he
    obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hr
    obtain ⟨hpL,hpR⟩ := spanDomain_bounds (mem_spanEdge.mp hp).1
    obtain ⟨hqL,hqR⟩ := spanDomain_bounds (mem_spanEdge.mp hq).1
    have hπ := pi_gt'
    have hπ₀ : (0:ℝ) ≤ π := by linarith
    have hk1 : k < 2 := by
      by_contra! hc
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_left hkr hπ₀]
    have hk2 : -2 < k := by
      by_contra! hc
      have hkr : (k : ℝ) ≤ -2 := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_left hkr hπ₀]
    interval_cases k
    · push_cast at hk
      have hShift : q.1 = p.1+2*π := by linarith
      have hpr : p.1 ∈ Icc (-(1/8) : ℝ) (1/8) := ⟨hpL,by linarith⟩
      have hq' : (p.1+2*π,q.2) ∈ spanEdge := hShift ▸ hq
      have he' : annularEdgeRead (p.1,p.2) = annularEdgeRead (p.1+2*π,q.2) :=
        he.trans (congrArg (fun r => annularEdgeRead (r,q.2)) hShift)
      obtain ⟨hu,hf,hv⟩ := original_annular_cross_of_shift hpr hp hq' he'
      exact Or.inr ⟨p.2,hu,Or.inl ⟨Prod.ext hf rfl,Prod.ext (hShift.trans (congrArg (fun r : ℝ => r+2*π) hf)) hv⟩⟩
    · push_cast at hk
      have hEq : p.1 = q.1 := by linarith
      have hH := congrArg Prod.snd he
      change (annularEdgeRead (p.1,p.2)).2 = (annularEdgeRead (q.1,q.2)).2 at hH
      rw [annularEdgeRead_height,annularEdgeRead_height,hEq] at hH
      exact Or.inl (Prod.ext hEq (mul_right_cancel₀ (annular_weight_pos q.1).ne' hH))
    · push_cast at hk
      have hShift : p.1 = q.1+2*π := by linarith
      have hqr : q.1 ∈ Icc (-(1/8) : ℝ) (1/8) := ⟨hqL,by linarith⟩
      have hp' : (q.1+2*π,p.2) ∈ spanEdge := hShift ▸ hp
      have he' : annularEdgeRead (q.1,q.2) = annularEdgeRead (q.1+2*π,p.2) :=
        he.symm.trans (congrArg (fun r => annularEdgeRead (r,p.2)) hShift)
      obtain ⟨hu,hf,hv⟩ := original_annular_cross_of_shift hqr hq hp' he'
      exact Or.inr ⟨q.2,hu,Or.inr ⟨Prod.ext hf rfl,Prod.ext (hShift.trans (congrArg (fun r : ℝ => r+2*π) hf)) hv⟩⟩
  · rintro (rfl | ⟨u,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · rfl
    · exact (annular_cross_point_read u).1.trans (annular_cross_point_read u).2.symm
    · exact (annular_cross_point_read u).2.trans (annular_cross_point_read u).1.symm

end Poincare4D.ActualDesignDatum
