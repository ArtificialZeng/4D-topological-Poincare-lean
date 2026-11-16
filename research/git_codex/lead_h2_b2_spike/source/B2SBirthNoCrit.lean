import B2SBirthProductDeriv
noncomputable section
set_option autoImplicit false
namespace Poincare4D.B2S

private theorem product_noCrit_outer {a R c s0 s1 : ℝ} (C : ProductCutoffs a R c)
    (hs0 : 0 < s0) {p : BirthSpace} (ht : 2*a ≤ |p.1|) :
    fderiv ℝ (productBirth C s0 s1) p ≠ 0 := by
  intro h
  have hx := ((product_critical_iff C s0 s1 p).mp h).1
  obtain ⟨hu,hdu⟩ := C.u_outer _ ht
  simp [productDX,productSlopeX,hu,hdu] at hx
  nlinarith [sq_nonneg p.1]

theorem product_noCrit_axial {a R c s0 s1 : ℝ} (C : ProductCutoffs a R c)
    (ha : 0 < a) (hc : 0 ≤ c) (hs0 : 0 < s0) (hs1 : 0 ≤ s1)
    (hsmall : (1+2*c)*(s0+s1) ≤ a^2) {p : BirthSpace} (ht : a ≤ |p.1|) :
    fderiv ℝ (productBirth C s0 s1) p ≠ 0 := by
  by_cases ht2 : |p.1| ≤ 2*a
  · intro h
    have hx := ((product_critical_iff C s0 s1 p).mp h).1
    have hp := product_axial_positive ha hc hs0.le hs1 ht ht2 (C.u_range p.1).2
      (C.v_range p.2).1 (C.v_range p.2).2 (C.du_bound p.1) hsmall
    exact (ne_of_gt hp) hx
  · exact product_noCrit_outer C hs0 (le_of_lt (lt_of_not_ge ht2))

theorem product_noCrit_transverse {a R c s0 s1 : ℝ} (C : ProductCutoffs a R c)
    (ha : 0 < a) (hR : 0 < R) (hc : 0 ≤ c) (hs0 : 0 < s0) (hs1 : 0 ≤ s1)
    (hsmall : (s0+s1)*a*c < R^2) {p : BirthSpace} (hy : R ≤ ‖p.2‖) :
    fderiv ℝ (productBirth C s0 s1) p ≠ 0 := by
  by_cases ht2 : |p.1| ≤ 2*a
  · intro h
    have hx := ((product_critical_iff C s0 s1 p).mp h).2
    have hq : 2*R ≤ ‖transverseD p.2‖ := by rw [transverseD_norm]; linarith
    have hp := product_transverse_positive (add_nonneg hs0.le hs1) ha hR hc ht2
      (C.u_range p.1).1 (C.u_range p.1).2 (C.dv_bound p.2) hq hsmall
    change 0 < ‖productDT C s0 s1 p‖ at hp
    rw [hx,norm_zero] at hp
    exact (lt_irrefl 0) hp
  · exact product_noCrit_outer C hs0 (le_of_lt (lt_of_not_ge ht2))

/-- Actual Fréchet critical locus, not a surrogate gradient assertion. -/
theorem product_birth_critical_exact {a R c s0 s1 r : ℝ} (C : ProductCutoffs a R c)
    (ha : 0 < a) (hR : 0 < R) (hc : 0 ≤ c) (hs0 : 0 < s0)
    (hr : 0 < r) (hra : r ≤ a) (hs1 : s1 = 3*r^2)
    (hsmallX : (1+2*c)*(s0+s1) ≤ a^2) (hsmallT : (s0+s1)*a*c < R^2)
    (p : BirthSpace) :
    fderiv ℝ (productBirth C s0 s1) p = 0 ↔ p = (r,0) ∨ p = (-r,0) := by
  have hs1nonneg : 0 ≤ s1 := by rw [hs1]; positivity
  constructor
  · intro h
    have ht : |p.1| < a := lt_of_not_ge (fun ht =>
      product_noCrit_axial C ha hc hs0 hs1nonneg hsmallX ht h)
    have hy : ‖p.2‖ < R := lt_of_not_ge (fun hy =>
      product_noCrit_transverse C ha hR hc hs0 hs1nonneg hsmallT hy h)
    obtain ⟨hux,hudx⟩ := C.u_core _ ht.le
    obtain ⟨hvy,hvdy⟩ := C.v_core _ hy.le
    obtain ⟨hx,hy'⟩ := (product_critical_iff C s0 s1 p).mp h
    have htx : 3*p.1^2-s1 = 0 := by
      simp [productDX,productSlopeX,hux,hudx,hvy] at hx
      linarith
    have hyy : p.2 = 0 := (transverseD_zero_iff _).mp (by
      simpa [productDT,hvdy] using hy')
    have hfactor : (p.1-r)*(p.1+r) = 0 := by rw [hs1] at htx; nlinarith
    rcases mul_eq_zero.mp hfactor with hp | hm
    · left
      exact Prod.ext (by linarith) hyy
    · right
      exact Prod.ext (by linarith) hyy
  · have hv := C.v_core 0 (by simpa using hR.le)
    have hq : transverseD 0 = 0 := (transverseD_zero_iff 0).mpr rfl
    rintro (rfl | rfl)
    · have hu := C.u_core r (by simpa [abs_of_pos hr] using hra)
      apply (product_critical_iff C s0 s1 _).mpr
      simp [productDX,productDT,productSlopeX,hu.1,hu.2,hv.1,hv.2,hq,hs1]
      ring
    · have hu := C.u_core (-r) (by simpa [abs_of_pos hr] using hra)
      apply (product_critical_iff C s0 s1 _).mpr
      simp [productDX,productDT,productSlopeX,hu.1,hu.2,hv.1,hv.2,hq,hs1]
      ring
end Poincare4D.B2S
