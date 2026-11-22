import I3CUpperPolarChart
import I3CHalfLevelChart

noncomputable section
set_option autoImplicit false
open Set Function Metric Filter Topology TopologicalSpace
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

def upperClock (x : ℝ) : ℝ := Real.arccos (-x) / Real.pi

private def upperAngular (t : ℝ) : ℝ := -Real.cos (Real.pi * t)

private theorem clock_mem_unit (x : ℝ) : upperClock x ∈ Icc 0 1 := by
  exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).mpr (by simpa using Real.arccos_le_pi (-x))⟩

private theorem upperAngular_clock {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    upperAngular (upperClock x) = x := by
  rw [upperAngular,upperClock,show Real.pi * (Real.arccos (-x) / Real.pi) =
    Real.arccos (-x) by field_simp [Real.pi_ne_zero]]
  rw [Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1]),neg_neg]

private theorem upperClock_angular {t : ℝ} (ht : t ∈ Icc 0 1) :
    upperClock (upperAngular t) = t := by
  rw [upperClock,upperAngular,neg_neg,Real.arccos_cos
    (mul_nonneg Real.pi_pos.le ht.1) (by simpa using mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le)]
  field_simp [Real.pi_ne_zero]

private theorem clock_open_unit {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    upperClock x ∈ Ioo 0 1 := by
  have h := clock_mem_unit x
  have he := upperAngular_clock hx
  constructor
  · apply lt_of_le_of_ne h.1
    intro hn
    rw [← hn] at he
    have hx' : x = -1 := by simpa [upperAngular] using he.symm
    exact hx.1.ne hx'.symm
  · apply lt_of_le_of_ne h.2
    intro hn
    rw [hn] at he
    have hx' : x = 1 := by simpa [upperAngular] using he.symm
    exact hx.2.ne hx'

private theorem angular_partial_nonzero
    {g : ℝ × ℝ → ℝ} {v : ℝ → ℝ} {x : ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hx : x ∈ V) (hVsub : V ⊆ Ioo (-1) 1)
    (hg : ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ V))
    (hRead : ∀ y ∈ V, g (0,y) = v (upperClock y))
    (hDeriv : deriv v (upperClock x) ≠ 0) : fderiv ℝ g (0,x) (0,1) ≠ 0 := by
  let u := upperClock x
  let a (t : ℝ) : ℝ × ℝ := (0,upperAngular t)
  have ha₀ : a u = (0,x) := Prod.ext rfl (upperAngular_clock (hVsub hx))
  have ha : Continuous a := continuous_const.prodMk
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg)
  have hB : (univ : Set ℝ) ×ˢ V ∈ 𝓝 (0,x) :=
    (isOpen_univ.prod hV).mem_nhds ⟨mem_univ _,hx⟩
  have hD := (hg.contDiffAt hB).differentiableAt (by simp)
  have hD' : HasFDerivAt g (fderiv ℝ g (0,x)) (a u) := ha₀.symm ▸ hD.hasFDerivAt
  let k := -(-Real.sin (Real.pi*u) * Real.pi)
  have hk : HasDerivAt upperAngular k u :=
    (((Real.hasDerivAt_cos (Real.pi*u)).comp u ((hasDerivAt_id u).const_mul Real.pi))).neg
  have hA : HasDerivAt a (0,k) u := (hasDerivAt_const u (0 : ℝ)).prodMk hk
  have hDA := hD'.comp_hasDerivAt u hA
  have hNear : ∀ᶠ t in 𝓝 u, upperAngular t ∈ V :=
    ha.snd.continuousAt.preimage_mem_nhds (hV.mem_nhds (show (a u).2 ∈ V from ha₀.symm ▸ hx))
  have he : g ∘ a =ᶠ[𝓝 u] v := by
    filter_upwards [hNear,isOpen_Ioo.mem_nhds (clock_open_unit (hVsub hx))] with t ht htI
    exact (hRead _ ht).trans (congrArg v (upperClock_angular (Ioo_subset_Icc_self htI)))
  have hd := (hDA.congr_of_eventuallyEq he.symm).deriv
  intro hZero
  have hv : (0,k) = k • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [hv,map_smul,hZero,smul_zero] at hd
  exact hDeriv hd

end Poincare4D.H1.Handle.I3C
