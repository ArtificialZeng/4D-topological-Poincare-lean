import B2SBirthPatch
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff
namespace Poincare4D.B2S

/-- OPEN geometric subleaf: a bump with control throughout its transition zone.
This source is an attempt; it must NOT be imported without a successful receipt. -/
theorem birth_annular_cutoff (V : Set E5) (hV : IsOpen V) (h0 : (0 : E5) ∈ V) :
    ∃ (r : ℝ) (χ : E5 → ℝ) (K : Set E5),
      0 < r ∧ ContDiff ℝ ∞ χ ∧ IsCompact K ∧ K ⊆ V ∧
      EqOn χ 0 Kᶜ ∧
      (∃ O : Set E5, IsOpen O ∧ axis '' Icc (-r) r ⊆ O ∧ EqOn χ 1 O) ∧
      (∀ x, fderiv ℝ (blend χ (3*r^2)) x = 0 ↔ x = axis r ∨ x = axis (-r)) := by
  obtain ⟨R,hR,hRV⟩ := Metric.isOpen_iff.mp hV 0 h0
  obtain ⟨χ,hχV,hχK,hχsmooth,hχrange,hχ0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hV.mem_nhds h0)
  let φ : E5 → ℝ := fun x => Real.smoothTransition (4*χ x-2)
  have hφsmooth : ContDiff ℝ ∞ φ := by dsimp [φ]; fun_prop
  let O : Set E5 := {x | (3:ℝ)/4 < χ x}
  have hO : IsOpen O := isOpen_lt continuous_const hχsmooth.continuous
  have haxis : Continuous axis := by
    apply continuous_pi
    intro i
    dsimp [axis]
    split_ifs <;> fun_prop
  have hpre : IsOpen (axis ⁻¹' O) := hO.preimage haxis
  have hmem : (0:ℝ) ∈ axis ⁻¹' O := by
    change (3:ℝ)/4 < χ (axis 0)
    have he : axis 0 = (0:E5) := by funext i; simp [axis]
    rw [he,hχ0]
    norm_num
  obtain ⟨δ,hδ,hδO⟩ := Metric.isOpen_iff.mp hpre 0 hmem
  let r := δ/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsegment : axis '' Icc (-r) r ⊆ O := by
    rintro _ ⟨t,ht,rfl⟩
    apply hδO
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero]
    apply abs_lt.mpr
    dsimp [r] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hφone : EqOn φ 1 O := by
    intro x hx
    apply Real.smoothTransition.one_of_one_le
    change (3:ℝ)/4 < χ x at hx
    linarith
  have hφzero : EqOn φ 0 (tsupport χ)ᶜ := by
    intro x hx
    have hχx : χ x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    dsimp [φ]
    rw [hχx]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hcore : ∀ x ∈ O, fderiv ℝ (blend φ (3*r^2)) x = 0 ↔
      x = axis r ∨ x = axis (-r) := by
    intro x hx
    have he : blend φ (3*r^2) =ᶠ[nhds x] birth (3*r^2) :=
      Filter.mem_of_superset (hO.mem_nhds hx) (fun y hy => blend_eq_on_core hφone _ hy)
    rw [he.fderiv_eq,birth_critical_exact]
  have hout : ∀ x ∉ tsupport χ, fderiv ℝ (blend φ (3*r^2)) x ≠ 0 := by
    intro x hx
    have hopen : IsOpen (tsupport χ)ᶜ := hχK.isCompact.isClosed.isOpen_compl
    have he : blend φ (3*r^2) =ᶠ[nhds x] (fun y : E5 => y 0) :=
      Filter.mem_of_superset (hopen.mem_nhds hx) (fun y hy => blend_eq_outside hφzero _ hy)
    have hd : fderiv ℝ (fun y : E5 => y 0) x = ContinuousLinearMap.proj 0 :=
      (ContinuousLinearMap.proj 0 : E5 →L[ℝ] ℝ).hasFDerivAt.fderiv
    rw [he.fderiv_eq,hd]
    intro hc
    have heval := congrArg (fun L : E5 →L[ℝ] ℝ => L (Pi.single 0 1)) hc
    simp at heval
  refine ⟨r,φ,tsupport χ,hr,hφsmooth,hχK.isCompact,hχV,hφzero,⟨O,hO,hsegment,hφone⟩,?_⟩
  intro x
  by_cases hx : x ∈ O
  · exact hcore x hx
  · have hcandidates : x = axis r ∨ x = axis (-r) → x ∈ O := by
      rintro (rfl | rfl)
      · exact hsegment ⟨r,⟨by linarith,le_rfl⟩,rfl⟩
      · exact hsegment ⟨-r,⟨le_rfl,by linarith⟩,rfl⟩
    suffices hn : fderiv ℝ (blend φ (3*r^2)) x ≠ 0 by
      exact ⟨fun h => False.elim (hn h),fun h => False.elim (hx (hcandidates h))⟩
    by_cases hK : x ∈ tsupport χ
    · apply blend_noncritical_of_axis (hφsmooth.differentiable (by simp) x).hasFDerivAt (3*r^2)
    · exact hout x hK
end Poincare4D.B2S
