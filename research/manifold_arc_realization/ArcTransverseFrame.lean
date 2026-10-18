import VolumeComplement

/-! Three actual smooth complementary directions to a nonzero velocity
curve in real four-space. Two constant directions are chosen by the proved
three-dimensional sweep argument; the last is a literal determinant vector.
No normal frame or trivialization is a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace Poincare4D.ManifoldArcRealization
open CleanArcRealization

def oneColumn (u : FourSpace) : Plane →L[ℝ] FourSpace := Complex.reCLM.smulRight u

def twoColumns (u v : FourSpace) : Plane →L[ℝ] FourSpace :=
  Complex.reCLM.smulRight u + Complex.imCLM.smulRight v

theorem contDiff_oneColumn {u : ℝ → FourSpace} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun t => oneColumn (u t)) := by
  let L := ContinuousLinearMap.smulRightL ℝ Plane FourSpace Complex.reCLM
  have he : (fun t => oneColumn (u t)) = L ∘ u := by
    funext t
    ext z <;> rfl
  rw [he]
  exact L.contDiff.comp hu

theorem contDiff_twoColumns {u : ℝ → FourSpace} (hu : ContDiff ℝ ∞ u) (v : FourSpace) :
    ContDiff ℝ ∞ (fun t => twoColumns (u t) v) :=
  (contDiff_oneColumn hu).add contDiff_const

/-- A true three-column complement along every regular point of the compact
arc, with an explicit smooth determinant formula for the last column. -/
theorem exists_arc_transverse_frame {u : ℝ → FourSpace}
    (hu : ContDiff ℝ ∞ u) (hreg : ∀ t ∈ Icc (0:ℝ) 1, u t ≠ 0) :
    ∃ v w : FourSpace, ∃ N : ℝ → FourSpace,
      ContDiff ℝ ∞ N ∧
      (∀ t, N t = volumeComplement (tangentColumns (twoColumns (u t) v) w)) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        LinearIndependent ℝ (![u t,v,w,N t] : Fin 4 → FourSpace) := by
  obtain ⟨v,_,hv⟩ := exists_constant_transverse (contDiff_oneColumn hu)
  obtain ⟨w,_,hw⟩ := exists_constant_transverse (contDiff_twoColumns hu v)
  let N : ℝ → FourSpace := fun t => volumeComplement (tangentColumns (twoColumns (u t) v) w)
  have hA1 (t : ℝ) : twoColumns (u t) v 1 = u t := by
    simp [twoColumns,Complex.reCLM,Complex.imCLM]
  have hAI (t : ℝ) : twoColumns (u t) v Complex.I = v := by
    simp [twoColumns,Complex.reCLM,Complex.imCLM]
  have hN : ContDiff ℝ ∞ N := by
    apply contDiff_volumeComplement
    intro i
    fin_cases i
    · exact contDiff_const
    · change ContDiff ℝ ∞ (fun t => twoColumns (u t) v 1)
      simpa only [hA1] using hu
    · change ContDiff ℝ ∞ (fun t => twoColumns (u t) v Complex.I)
      simpa only [hAI] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => v))
  refine ⟨v,w,N,hN,(fun _ => rfl),?_⟩
  intro t ht
  have hA : Function.Injective (twoColumns (u t) v) := by
    intro z z' hzz
    have h : twoColumns (u t) v (z-z') = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hzz
    change (z-z').re • u t + (z-z').im • v = 0 at h
    have hz : (z-z').im = 0 := by
      by_contra hn
      apply hv t
      refine ⟨((-(z-z').im)⁻¹*(z-z').re : ℝ),?_⟩
      change ((-(z-z').im)⁻¹*(z-z').re) • u t = v
      have he : (z-z').re • u t = -(z-z').im • v := by
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h
      rw [mul_smul,he,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hn),one_smul]
    have hre : (z-z').re = 0 := by
      have hh : (z-z').re • u t = 0 := by simpa [twoColumns,hz] using h
      exact (smul_eq_zero.mp hh).resolve_right (hreg t ht)
    exact sub_eq_zero.mp (Complex.ext hre hz)
  have h3 := tangentColumns_independent (twoColumns (u t) v) hA w (hw t)
  have h4 : LinearIndependent ℝ
      (![N t,w,u t,v] : Fin 4 → FourSpace) := by
    have hh := h3.finCons (volumeComplement_not_mem_span _ h3)
    convert hh using 1
    funext i
    fin_cases i <;> simp [N,tangentColumns,twoColumns]
  have hp : Function.Injective (fun i : Fin 4 => (![2,3,1,0] : Fin 4 → Fin 4) i) := by decide
  have hh := h4.comp _ hp
  convert hh using 1
  funext i
  fin_cases i <;> rfl

end Poincare4D.ManifoldArcRealization
