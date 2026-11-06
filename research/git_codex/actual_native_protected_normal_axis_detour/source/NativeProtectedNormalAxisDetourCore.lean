import NativeProtectedNormalAxisDetourTarget
import Mathlib.Geometry.Manifold.PartitionOfUnity
import NativeProtectedPerturbationCompat

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff Manifold NNReal

namespace Poincare4D.ActualNativeProtectedNormalAxisDetour
open CleanArcRealization (axis)
open ManifoldArcRealization (arcSplitLinear arcSplit_axis)

private theorem compactAxisCutoff {B U : Set AxisSpace} (hB : IsCompact B)
    (hU : IsOpen U) (hBU : B ⊆ U) :
    ∃ (W : Set AxisSpace) (ρ : AxisSpace → ℝ),
      IsOpen W ∧ B ⊆ W ∧ ContDiff ℝ ∞ ρ ∧
      (∀ x, ρ x ∈ Icc 0 1) ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧
      ∀ x ∈ W, ρ x = 1 := by
  obtain ⟨r,hr,hrU⟩ := hB.exists_cthickening_subset_open hU hBU
  obtain ⟨ρ,hρ,hbound,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hr (half_lt_self hr) B)
  have hts : tsupport ρ ⊆ cthickening r B := by
    rw [tsupport,hsupp]
    exact closure_thickening_subset_cthickening r B
  refine ⟨thickening (r/2) B,ρ,isOpen_thickening,self_subset_thickening (half_pos hr) B,
    hρ,fun x => hbound ⟨x,rfl⟩,
    hB.cthickening.of_isClosed_subset (isClosed_tsupport ρ) hts,hts.trans hrU,?_⟩
  intro x hx
  exact (hone x).mp (thickening_subset_cthickening (r/2) B hx)

/-- Move only in the three native normal coordinates using a global diffeomorphism
at every time. The common compact support sits in the caller's safe open room. -/
theorem nativeProtectedNormalAxisDetourTarget_holds :
    nativeProtectedNormalAxisDetourTarget := by
  intro O U V _ hU hV hUO _ hAxisO hBadU hNormal
  let B : Set AxisSpace := axis '' (Icc (0 : ℝ) 1 ∩ axis ⁻¹' Vᶜ)
  have hAxis : Continuous axis := Complex.continuous_ofReal.prodMk continuous_const
  have hB : IsCompact B :=
    (isCompact_Icc.inter_right (hV.isClosed_compl.preimage hAxis)).image hAxis
  have hBU : B ⊆ U := by
    rintro x ⟨s,⟨hs,hnV⟩,rfl⟩
    exact hBadU s hs hnV
  obtain ⟨W,ρ,hW,hBW,hρ,hBound,hρc,hρU,hOne⟩ := compactAxisCutoff hB hU hBU
  let G : Set AxisSpace := (axis '' Icc (0 : ℝ) 1) \ W
  have hG : IsCompact G := (isCompact_Icc.image hAxis).diff hW
  have hGV : G ⊆ V := by
    rintro x ⟨⟨s,hs,rfl⟩,hnW⟩
    by_contra hnV
    exact hnW (hBW ⟨s,⟨hs,hnV⟩,rfl⟩)
  obtain ⟨τ,hτ,hThick⟩ := hG.exists_cthickening_subset_open hV hGV
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hρc hρ (by simp)
  have hLpos : 0 < (L : ℝ) + 1 := by positivity
  obtain ⟨n,hn,hnV⟩ := hNormal (min τ (1 / ((L : ℝ) + 1))) (lt_min hτ (by positivity))
  let v : AxisSpace := arcSplitLinear.symm (0,n)
  have hvSplit : arcSplitLinear v = (0,n) := arcSplitLinear.apply_symm_apply _
  have hvτ : ‖v‖ < τ := hn.trans_le (min_le_left _ _)
  have hvL : ‖v‖ < 1 / ((L : ℝ) + 1) := hn.trans_le (min_le_right _ _)
  have hc : L * ‖v‖₊ < 1 := by
    have hh := (lt_div_iff₀ hLpos).mp hvL
    have hh' : (L : ℝ) * ‖v‖ < 1 := by nlinarith [norm_nonneg v]
    exact_mod_cast hh'
  have hf : ContDiff ℝ ∞ (fun x => ρ x • v) := hρ.smul contDiff_const
  have hlip : LipschitzWith (L * ‖v‖₊) (fun x => ρ x • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← sub_smul,norm_smul]
    calc
      ‖ρ x - ρ y‖ * ‖v‖ ≤ ((L : ℝ) * dist x y) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hL.dist_le_mul x y)
          (norm_nonneg v)
      _ = (↑(L * ‖v‖₊) : ℝ) * dist x y := by simp only [NNReal.coe_mul,coe_nnnorm]; ring
  let Φ := Diffeomorph.addLipschitzIsotopy hf hlip hc
  have hΦ (t : ℝ) (x : AxisSpace) : Φ t x = x + Real.smoothTransition t • (ρ x • v) :=
    Diffeomorph.addLipschitzIsotopy_apply hf hlip hc t x
  have hFixed (t : ℝ) (x : AxisSpace) (hx : x ∉ tsupport ρ) :
      Φ t x = x ∧ (Φ t).symm x = x := by
    have hρx : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hEq : Φ t x = x := by rw [hΦ,hρx,zero_smul,smul_zero,add_zero]
    have hInv := congrArg (Φ t).symm hEq
    exact ⟨hEq,by simpa only [Diffeomorph.symm_apply_apply] using hInv.symm⟩
  have hKO : tsupport ρ ⊆ O := hρU.trans hUO
  have hMaps (t : ℝ) : MapsTo (Φ t) O O ∧ MapsTo (Φ t).symm O O := by
    constructor
    · intro x hx
      by_contra hy
      have hOff : Φ t x ∉ tsupport ρ := fun h => hy (hKO h)
      have hEq := (hFixed t (Φ t x) hOff).2
      rw [Diffeomorph.symm_apply_apply] at hEq
      exact hy (hEq ▸ hx)
    · intro x hx
      by_contra hy
      have hOff : (Φ t).symm x ∉ tsupport ρ := fun h => hy (hKO h)
      have hEq := (hFixed t ((Φ t).symm x) hOff).1
      rw [Diffeomorph.apply_symm_apply] at hEq
      exact hy (hEq ▸ hx)
  have hTerminal (x : AxisSpace) : Φ 1 x = x + ρ x • v := by
    rw [hΦ,Real.smoothTransition.one_of_one_le le_rfl,one_smul]
  refine ⟨tsupport ρ,Φ,hρc,hρU,Diffeomorph.contDiff_addLipschitzIsotopy hf hlip hc,
    Diffeomorph.contDiff_addLipschitzIsotopy_symm hf hlip hc,
    Diffeomorph.addLipschitzIsotopy_zero hf hlip hc,hFixed,?_,?_,hMaps⟩
  · intro s hs
    by_cases hInside : axis s ∈ W
    · apply hnV _ ((hMaps 1).1 (hAxisO (mem_image_of_mem axis hs)))
      have hSplit : arcSplitLinear (axis s) = (s,0) := arcSplit_axis s
      rw [hTerminal,hOne _ hInside,one_smul,map_add,hSplit,hvSplit]
      simp
    · apply hThick
      apply mem_cthickening_of_dist_le (Φ 1 (axis s)) (axis s) τ G
        ⟨mem_image_of_mem axis hs,hInside⟩
      rw [hTerminal,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hBound _).1]
      exact (mul_le_of_le_one_left (norm_nonneg v) (hBound _).2).trans hvτ.le
  · intro t x
    simp [hΦ,map_add,map_smul,hvSplit]

end Poincare4D.ActualNativeProtectedNormalAxisDetour

#print axioms Poincare4D.ActualNativeProtectedNormalAxisDetour.nativeProtectedNormalAxisDetourTarget_holds
