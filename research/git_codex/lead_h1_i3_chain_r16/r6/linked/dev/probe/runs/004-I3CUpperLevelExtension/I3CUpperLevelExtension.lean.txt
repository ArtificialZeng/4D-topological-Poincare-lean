import I3CUpperLevelChart
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
open Set Function Metric Filter Topology TopologicalSpace
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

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
  have hk : HasDerivAt upperAngular k u := by
    have hc : HasDerivAt (fun t => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi*u) * Real.pi) u := by
      simpa only [Function.comp_def,mul_one,id_eq] using
        (Real.hasDerivAt_cos (Real.pi*u)).comp u ((hasDerivAt_id u).const_mul Real.pi)
    exact hc.neg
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

/-- Extend the actual scalar across a transverse upper boundary point.
The second coordinate is nonpositive precisely on the original disk. -/
theorem local_extended_upper_level {f : ℂ → ℝ} {v : ℝ → ℝ} {z : ℂ} {c : ℝ}
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hRead : ∀ x ∈ Ioo (-1) 1, f (upperPolar (0,x)) = v (upperClock x))
    (hRegular : ∀ t ∈ Icc 0 1, v t = c → deriv v t ≠ 0)
    (hz : z ∈ sphere 0 1) (hIm : 0 < z.im) (hLevel : f z = c) :
    ∃ (V : Set ℂ) (g w : ℂ → ℝ), IsOpen V ∧ z ∈ V ∧
      ContDiffOn ℝ ∞ g V ∧ ContDiffOn ℝ ∞ w V ∧
      g z = c ∧ w z = 0 ∧ Injective (fun x => (fderiv ℝ g z x, fderiv ℝ w z x)) ∧
      (∀ x ∈ V, (x ∈ closedBall (0 : ℂ) 1 ∧ f x = c) ↔ g x = c ∧ w x ≤ 0) ∧
      (∀ x ∈ V, w x = 0 ↔ x ∈ sphere (0 : ℂ) 1) := by
  have hNorm := mem_sphere_zero_iff_norm.mp hz
  have hzT : z ∈ upperPolarTarget := ⟨hIm,by rw [hNorm]; norm_num,by rw [hNorm]; norm_num⟩
  let p := upperPolarInv z
  have hpD : p ∈ upperPolarDomain := upperPolarInv_maps hzT
  have hInv : upperPolar p = z := upperPolar_rightInv hzT
  have hp₀ : p.1 = 0 := (upperPolarSphere_iff hpD).mp (hInv.symm ▸ hz)
  obtain ⟨g,V,hV,hpV,hVI,hg,hEq⟩ := extend_upper_scalar hf hpD.2
  let J := Ioo (-(1/4 : ℝ)) (1/4) ×ˢ V
  have hJ : IsOpen J := isOpen_Ioo.prod hV
  have hpJ : p ∈ J := ⟨⟨by rw [hp₀]; norm_num,by rw [hp₀]; norm_num⟩,hpV⟩
  have hJD : J ⊆ upperPolarDomain := by
    intro q h
    exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,hVI h.2⟩
  have hG (q : ℝ × ℝ) (hq : q ∈ J) (hq₀ : 0 ≤ q.1) : g q = f (upperPolar q) :=
    hEq ⟨⟨hq₀,hq.1.2.le⟩,hq.2⟩
  have hgRead (x : ℝ) (hx : x ∈ V) : g (0,x) = v (upperClock x) :=
    (hEq ⟨⟨le_rfl,by norm_num⟩,hx⟩).trans (hRead x (hVI hx))
  have heP : p = (0,p.2) := Prod.ext hp₀ rfl
  have hgLevel : g p = c := by
    rw [hG p hpJ hp₀.ge,hInv]
    exact hLevel
  have hvLevel : v (upperClock p.2) = c := (hgRead p.2 hpV).symm.trans (heP ▸ hgLevel)
  have hReg : fderiv ℝ g p (0,1) ≠ 0 := heP.symm ▸
    angular_partial_nonzero hV hpV hVI hg hgRead (hRegular _ (clock_mem_unit _) hvLevel)
  have hInvSm : ContDiffOn ℝ ∞ upperPolarInv upperPolarTarget := by
    intro y hy
    have hn : y ≠ 0 := fun h => by
      have hb := hy.1
      simpa [h] using hb
    have hN : ContDiffAt ℝ ∞ (norm : ℂ → ℝ) y := contDiffAt_norm ℂ hn
    have hzN : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    exact ((contDiffAt_const.sub hN).prodMk (Complex.reCLM.contDiff.contDiffAt.div hN hzN)).contDiffWithinAt
  let V' := upperPolarTarget ∩ upperPolarInv ⁻¹' J
  have hV' : IsOpen V' := upperPolarInv_continuousOn.isOpen_inter_preimage upperPolarTarget_open hJ
  have hzV : z ∈ V' := ⟨hzT,hpJ⟩
  let g' := g ∘ upperPolarInv
  let w' := fun y : ℂ => -(upperPolarInv y).1
  have hGo : ContDiffOn ℝ ∞ g' V' :=
    hg.comp (hInvSm.mono inter_subset_left) (fun _ hy => ⟨mem_univ _,hy.2.2⟩)
  have hWo : ContDiffOn ℝ ∞ w' V' := (contDiff_fst.comp_contDiffOn (hInvSm.mono inter_subset_left)).neg
  have hpJ' : p ∈ (univ : Set ℝ) ×ˢ V := ⟨mem_univ _,hpV⟩
  have hgD := (hg.contDiffAt ((isOpen_univ.prod hV).mem_nhds hpJ')).differentiableAt (by simp)
  have hiD := (hInvSm.contDiffAt (upperPolarTarget_open.mem_nhds hzT)).differentiableAt (by simp)
  have hg' := (hgD.hasFDerivAt.comp z hiD.hasFDerivAt).fderiv
  have hw' := (((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt).comp z hiD.hasFDerivAt).fderiv
  have pD := (upperPolar_contDiffOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpD)).differentiableAt (by simp)
  have hLeft : upperPolar ∘ upperPolarInv =ᶠ[𝓝 z] id := by
    filter_upwards [upperPolarTarget_open.mem_nhds hzT] with y hy
    exact upperPolar_rightInv hy
  have hId := ((pD.hasFDerivAt.comp z hiD.hasFDerivAt).congr_of_eventuallyEq hLeft.symm).fderiv
  have hLin : Injective (fderiv ℝ upperPolarInv z) := by
    have hEq : (fderiv ℝ upperPolar p).comp (fderiv ℝ upperPolarInv z) =
        ContinuousLinearMap.id ℝ ℂ := hId.symm.trans (fderiv_id (𝕜 := ℝ) (x := z))
    intro x y hxy
    exact DFunLike.congr_fun hEq x |>.symm.trans
      ((congrArg (fderiv ℝ upperPolar p) hxy).trans (DFunLike.congr_fun hEq y))
  have hInj : Injective (fun x => (fderiv ℝ g' z x, fderiv ℝ w' z x)) := by
    have hGd : fderiv ℝ g' z = _ := hg'
    have hWd : fderiv ℝ w' z = _ := hw'
    rw [hGd,hWd]
    let L := (fderiv ℝ g p).prod (-(ContinuousLinearMap.fst ℝ ℝ ℝ))
    have hL : Injective L := by
      apply L.toLinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hx₀ : x.1 = 0 := neg_eq_zero.mp (congrArg Prod.snd hx)
      have hx₁ : fderiv ℝ g p x = 0 := congrArg Prod.fst hx
      have he : x = x.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp [hx₀]
      rw [he,map_smul,smul_eq_mul] at hx₁
      exact Prod.ext hx₀ ((mul_eq_zero.mp hx₁).resolve_right hReg)
    exact hL.comp hLin
  refine ⟨V',g',w',hV',hzV,hGo,hWo,hgLevel,neg_eq_zero.mpr hp₀,hInj,?_,?_⟩
  · intro y hy
    have hyD := upperPolarInv_maps hy.1
    have he := upperPolar_rightInv hy.1
    have hDisk : y ∈ closedBall (0:ℂ) 1 ↔ 0 ≤ (upperPolarInv y).1 := by
      have e := upperPolar_closed_disk_iff hyD
      rwa [he] at e
    constructor
    · rintro ⟨hd,hl⟩
      have hh := hDisk.mp hd
      exact ⟨(hG _ hy.2 hh).trans ((congrArg f he).trans hl),neg_nonpos.mpr hh⟩
    · rintro ⟨hl,hd⟩
      have hh : 0 ≤ (upperPolarInv y).1 := neg_nonpos.mp hd
      refine ⟨hDisk.mpr hh,?_⟩
      exact (congrArg f he).symm.trans ((hG _ hy.2 hh).symm.trans hl)
  · intro y hy
    change -(upperPolarInv y).1 = 0 ↔ _
    rw [neg_eq_zero]
    have he := (upperPolarSphere_iff (upperPolarInv_maps hy.1)).symm
    rwa [upperPolar_rightInv hy.1] at he

end Poincare4D.H1.Handle.I3C
