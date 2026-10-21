import StandardPairModelTarget
import Geometric23Cancellation

/-!
# CX-CLAUDE-W11 checkpoint 2: the standard geometrically cancelling 2/3 pair model (proof)

Proves `standardCancellingPairTarget`. As a corollary, combining it with checkpoint 1's dome absorption gives the model
product `slab ∪ H2 ∪ H3 ≃ₜ slab`, which fixes the lower face, preserves the base and is the identity off the compact
support.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Metric

namespace Poincare4D.Geometric23Cancellation.StandardPair

/-! ## The dome profile and the union -/

theorem continuous_φstd : Continuous φstd := by
  unfold φstd
  fun_prop

theorem φstd_nonneg (z : Base) : 0 ≤ φstd z := le_max_left _ _

theorem φstd_support (z : Base) (h : φstd z ≠ 0) : ‖z.1‖ < 2 ∧ ‖z.2‖ < 2 := by
  have hpos : 0 < min (2-‖z.1‖) (4-2*‖z.2‖) := by
    by_contra hc
    push Not at hc
    exact h (max_eq_left hc)
  exact ⟨by linarith [min_le_left (2-‖z.1‖) (4-2*‖z.2‖)],
    by linarith [min_le_right (2-‖z.1‖) (4-2*‖z.2‖)]⟩

theorem union_eq : slab Base ∪ H2 ∪ H3 = domeRegion φstd := by
  ext p
  simp only [mem_union, slab, H2, H3, domeRegion, φstd, mem_ofPred_eq]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩)
    · exact ⟨h1, le_max_of_le_left h2⟩
    · exact ⟨by linarith, le_max_of_le_right (le_min (by linarith) (by linarith))⟩
    · exact ⟨by linarith, le_max_of_le_right (le_min (by linarith [norm_nonneg p.1.1]) (by linarith))⟩
  · rintro ⟨h1, h2⟩
    by_cases ht : p.2 ≤ 0
    · exact Or.inl (Or.inl ⟨h1, ht⟩)
    · push Not at ht
      have hm : p.2 ≤ min (2-‖p.1.1‖) (4-2*‖p.1.2‖) := by
        rcases le_max_iff.1 h2 with h | h
        · linarith
        · exact h
      have ha := (le_min_iff.1 hm).1
      have hc := (le_min_iff.1 hm).2
      by_cases hs : 1 ≤ ‖p.1.1‖+p.2
      · exact Or.inl (Or.inr ⟨ht.le, hs, by linarith, by linarith⟩)
      · push Not at hs
        exact Or.inr ⟨ht.le, hs.le, by linarith⟩

/-! ## The 2-handle chart -/

/-- Explicit inverse of `chart2`. -/
def inv2 (p : Pt) : E2 × (ℝ × E2) :=
  ((‖p.1.1‖+p.2)⁻¹ • p.1.1, (‖p.1.1‖+p.2-1, (2-p.2/2)⁻¹ • p.1.2))

theorem chart2_mem {x : E2 × (ℝ × E2)} (hx : x ∈ handle2Dom) : chart2 x ∈ H2 := by
  obtain ⟨hu, hσ0, hσ1, hv⟩ := hx
  have hn : ‖(1+x.2.1) • x.1‖ = (1+x.2.1)*‖x.1‖ := norm_smul_of_nonneg (by linarith) _
  have hT0 : 0 ≤ (1-‖x.1‖)*(1+x.2.1) := mul_nonneg (by linarith) (by linarith)
  have hT2 : (1-‖x.1‖)*(1+x.2.1) ≤ 2 := by nlinarith [norm_nonneg x.1]
  have hw : 0 ≤ 2-(1-‖x.1‖)*(1+x.2.1)/2 := by linarith
  have hn2 : ‖(2-(1-‖x.1‖)*(1+x.2.1)/2) • x.2.2‖ = (2-(1-‖x.1‖)*(1+x.2.1)/2)*‖x.2.2‖ :=
    norm_smul_of_nonneg hw _
  refine ⟨hT0, ?_, ?_, ?_⟩
  · show 1 ≤ ‖(1+x.2.1) • x.1‖+(1-‖x.1‖)*(1+x.2.1)
    rw [hn]; nlinarith
  · show ‖(1+x.2.1) • x.1‖+(1-‖x.1‖)*(1+x.2.1) ≤ 2
    rw [hn]; nlinarith
  · show ‖(2-(1-‖x.1‖)*(1+x.2.1)/2) • x.2.2‖ ≤ 2-(1-‖x.1‖)*(1+x.2.1)/2
    rw [hn2]
    exact mul_le_of_le_one_right hw hv

theorem inv2_mem {p : Pt} (hp : p ∈ H2) : inv2 p ∈ handle2Dom := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hS : 0 < ‖p.1.1‖+p.2 := by linarith
  have hw : 0 < 2-p.2/2 := by linarith [norm_nonneg p.1.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ‖(‖p.1.1‖+p.2)⁻¹ • p.1.1‖ ≤ 1
    rw [norm_smul_of_nonneg (inv_nonneg.2 hS.le), inv_mul_le_iff₀ hS]
    linarith
  · show 0 ≤ ‖p.1.1‖+p.2-1
    linarith
  · show ‖p.1.1‖+p.2-1 ≤ 1
    linarith
  · show ‖(2-p.2/2)⁻¹ • p.1.2‖ ≤ 1
    rw [norm_smul_of_nonneg (inv_nonneg.2 hw.le), inv_mul_le_iff₀ hw]
    linarith

theorem chart2_sum {x : E2 × (ℝ × E2)} (hx : x ∈ handle2Dom) :
    ‖(1+x.2.1) • x.1‖+(1-‖x.1‖)*(1+x.2.1) = 1+x.2.1 := by
  rw [norm_smul_of_nonneg (by linarith [hx.2.1])]
  ring

theorem inv2_chart2 {x : E2 × (ℝ × E2)} (hx : x ∈ handle2Dom) : inv2 (chart2 x) = x := by
  have hs := chart2_sum hx
  have hσ : 0 < 1+x.2.1 := by linarith [hx.2.1]
  have hT2 : (1-‖x.1‖)*(1+x.2.1) ≤ 2 := by nlinarith [norm_nonneg x.1, hx.1, hx.2.2.1]
  have hw : (2-(1-‖x.1‖)*(1+x.2.1)/2) ≠ 0 := by linarith
  obtain ⟨u, σ, v⟩ := x
  simp only [inv2, chart2] at hs hw ⊢
  rw [hs]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (1+σ)⁻¹ • (1+σ) • u = u
    rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  · show 1+σ-1 = σ
    ring
  · show (2-(1-‖u‖)*(1+σ)/2)⁻¹ • (2-(1-‖u‖)*(1+σ)/2) • v = v
    rw [smul_smul, inv_mul_cancel₀ hw, one_smul]

theorem chart2_inv2 {p : Pt} (hp : p ∈ H2) : chart2 (inv2 p) = p := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hS : 0 < ‖p.1.1‖+p.2 := by linarith
  have hw : 0 < 2-p.2/2 := by linarith [norm_nonneg p.1.1]
  have hnorm : ‖(‖p.1.1‖+p.2)⁻¹ • p.1.1‖ = (‖p.1.1‖+p.2)⁻¹*‖p.1.1‖ :=
    norm_smul_of_nonneg (inv_nonneg.2 hS.le) _
  have hT : (1-‖(‖p.1.1‖+p.2)⁻¹ • p.1.1‖)*(1+(‖p.1.1‖+p.2-1)) = p.2 := by
    rw [hnorm]
    field_simp
    ring
  obtain ⟨⟨a, c⟩, t⟩ := p
  simp only [inv2, chart2] at hT hS hw ⊢
  refine Prod.ext (Prod.ext ?_ ?_) hT
  · show (1+(‖a‖+t-1)) • (‖a‖+t)⁻¹ • a = a
    rw [smul_smul, show 1+(‖a‖+t-1) = ‖a‖+t by ring, mul_inv_cancel₀ hS.ne', one_smul]
  · show (2-(1-‖(‖a‖+t)⁻¹ • a‖)*(1+(‖a‖+t-1))/2) • (2-t/2)⁻¹ • c = c
    rw [hT, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]

theorem continuous_chart2 : Continuous chart2 := by
  unfold chart2
  fun_prop

theorem continuous_inv2_on : Continuous fun p : H2 => inv2 (p : Pt) := by
  have hS : Continuous fun p : H2 => ‖(p : Pt).1.1‖+(p : Pt).2 := by fun_prop
  have hS0 : ∀ p : H2, ‖(p : Pt).1.1‖+(p : Pt).2 ≠ 0 := fun p => by
    have := p.2.2.1
    linarith
  have hw : Continuous fun p : H2 => 2-(p : Pt).2/2 := by fun_prop
  have hw0 : ∀ p : H2, 2-(p : Pt).2/2 ≠ 0 := fun p => by
    have h1 := p.2.2.1
    have h2 := p.2.2.2.1
    linarith [norm_nonneg (p : Pt).1.1]
  have hs : Continuous fun p : H2 => (p : Pt).1.1 := by fun_prop
  have hc : Continuous fun p : H2 => (p : Pt).1.2 := by fun_prop
  exact ((hS.inv₀ hS0).smul hs).prodMk ((hS.sub continuous_const).prodMk ((hw.inv₀ hw0).smul hc))

/-- The 2-handle chart as a homeomorphism. -/
def e2 : handle2Dom ≃ₜ H2 where
  toFun x := ⟨chart2 x, chart2_mem x.2⟩
  invFun p := ⟨inv2 p, inv2_mem p.2⟩
  left_inv x := Subtype.ext (inv2_chart2 x.2)
  right_inv p := Subtype.ext (chart2_inv2 p.2)
  continuous_toFun := (continuous_chart2.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_inv2_on.subtype_mk _

theorem attach2 : H2 ∩ slab Base = chart2 '' handle2Attach := by
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    have ht : p.2 = 0 := le_antisymm hs.2 hp.1
    have ha : 1 ≤ ‖p.1.1‖ := by have := hp.2.1; rw [ht] at this; linarith
    refine ⟨inv2 p, ⟨inv2_mem hp, ?_⟩, chart2_inv2 hp⟩
    show ‖(‖p.1.1‖+p.2)⁻¹ • p.1.1‖ = 1
    rw [ht, add_zero, norm_smul_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (by linarith)]
  · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
    refine ⟨chart2_mem hx, ?_, ?_⟩
    · show -1 ≤ (1-‖x.1‖)*(1+x.2.1)
      rw [hx1]; norm_num
    · show (1-‖x.1‖)*(1+x.2.1) ≤ 0
      rw [hx1]; norm_num

/-! ## The 3-handle chart -/

/-- Explicit inverse of `chart3`. -/
def inv3 (p : Pt) : (E2 × ℝ) × E2 := ((p.1.1, p.2), (2-p.2/2)⁻¹ • p.1.2)

theorem chart3_mem {x : (E2 × ℝ) × E2} (hx : x ∈ handle3Dom) : chart3 x ∈ H3 := by
  obtain ⟨⟨h0, h1⟩, hv⟩ := hx
  have hw : 0 ≤ 2-x.1.2/2 := by linarith [norm_nonneg x.1.1]
  refine ⟨h0, h1, ?_⟩
  show ‖(2-x.1.2/2) • x.2‖ ≤ 2-x.1.2/2
  rw [norm_smul_of_nonneg hw]
  exact mul_le_of_le_one_right hw hv

theorem inv3_mem {p : Pt} (hp : p ∈ H3) : inv3 p ∈ handle3Dom := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hw : 0 < 2-p.2/2 := by linarith [norm_nonneg p.1.1]
  refine ⟨⟨h0, h1⟩, ?_⟩
  show ‖(2-p.2/2)⁻¹ • p.1.2‖ ≤ 1
  rw [norm_smul_of_nonneg (inv_nonneg.2 hw.le), inv_mul_le_iff₀ hw]
  linarith

theorem inv3_chart3 {x : (E2 × ℝ) × E2} (hx : x ∈ handle3Dom) : inv3 (chart3 x) = x := by
  have hw : 2-x.1.2/2 ≠ 0 := by linarith [norm_nonneg x.1.1, hx.1.1, hx.1.2]
  obtain ⟨⟨a, t⟩, v⟩ := x
  simp only [inv3, chart3] at hw ⊢
  rw [smul_smul, inv_mul_cancel₀ hw, one_smul]

theorem chart3_inv3 {p : Pt} (hp : p ∈ H3) : chart3 (inv3 p) = p := by
  have hw : 2-p.2/2 ≠ 0 := by linarith [norm_nonneg p.1.1, hp.1, hp.2.1]
  obtain ⟨⟨a, c⟩, t⟩ := p
  simp only [inv3, chart3] at hw ⊢
  rw [smul_smul, mul_inv_cancel₀ hw, one_smul]

theorem continuous_chart3 : Continuous chart3 := by
  unfold chart3
  fun_prop

theorem continuous_inv3_on : Continuous fun p : H3 => inv3 (p : Pt) := by
  have hw : Continuous fun p : H3 => 2-(p : Pt).2/2 := by fun_prop
  have hw0 : ∀ p : H3, 2-(p : Pt).2/2 ≠ 0 := fun p => by
    have h1 := p.2.1
    have h2 := p.2.2.1
    linarith [norm_nonneg (p : Pt).1.1]
  have hc : Continuous fun p : H3 => (p : Pt).1.2 := by fun_prop
  have ha : Continuous fun p : H3 => ((p : Pt).1.1, (p : Pt).2) := by fun_prop
  exact ha.prodMk ((hw.inv₀ hw0).smul hc)

/-- The 3-handle chart as a homeomorphism. -/
def e3 : handle3Dom ≃ₜ H3 where
  toFun x := ⟨chart3 x, chart3_mem x.2⟩
  invFun p := ⟨inv3 p, inv3_mem p.2⟩
  left_inv x := Subtype.ext (inv3_chart3 x.2)
  right_inv p := Subtype.ext (chart3_inv3 p.2)
  continuous_toFun := (continuous_chart3.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_inv3_on.subtype_mk _

theorem attach3 : H3 ∩ (slab Base ∪ H2) = chart3 '' handle3Attach := by
  ext p
  constructor
  · rintro ⟨hp, hs | hs⟩
    · refine ⟨inv3 p, ⟨inv3_mem hp, ⟨hp.1, hp.2.1⟩, Or.inl (le_antisymm hs.2 hp.1)⟩, chart3_inv3 hp⟩
    · refine ⟨inv3 p, ⟨inv3_mem hp, ⟨hp.1, hp.2.1⟩, Or.inr (le_antisymm hp.2.1 hs.2.1)⟩, chart3_inv3 hp⟩
  · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
    refine ⟨chart3_mem hx, ?_⟩
    rcases hb.2 with h | h
    · left
      refine ⟨?_, ?_⟩
      · show -1 ≤ x.1.2
        linarith
      · show x.1.2 ≤ 0
        exact h.le
    · right
      have hw : 0 ≤ 2-x.1.2/2 := by linarith [norm_nonneg x.1.1, hb.1.2]
      refine ⟨hb.1.1, h.ge, show ‖x.1.1‖+x.1.2 ≤ 2 by linarith, ?_⟩
      show ‖(2-x.1.2/2) • x.2‖ ≤ 2-x.1.2/2
      rw [norm_smul_of_nonneg hw]
      exact mul_le_of_le_one_right hw hx.2

/-! ## The single transverse incidence -/

theorem incidence : beltSphere ∩ attachingSphere = {incidencePoint} := by
  ext p
  constructor
  · rintro ⟨⟨x, ⟨hx, hx0, hσ⟩, rfl⟩, ⟨y, ⟨hyb, hy0⟩, hyx⟩⟩
    obtain ⟨u, σ, v⟩ := x
    obtain ⟨⟨a, t⟩, w⟩ := y
    simp only at hx0 hσ hy0
    subst hx0 hy0
    have hσ0 : 0 ≤ σ := hx.2.1
    have hσ1 : σ ≤ 1 := hx.2.2.1
    simp only [chart2, chart3, norm_zero, sub_zero, one_mul, smul_zero, Prod.mk.injEq] at hyx
    obtain ⟨⟨ha, hc⟩, ht⟩ := hyx
    have hw : (2-(1+σ)/2) ≠ 0 := by linarith
    have hv : v = 0 := by
      have := hc.symm
      rcases smul_eq_zero.1 this with h | h
      · exact absurd h hw
      · exact h
    subst hv
    have hb := hyb.1.2
    simp only at hb
    rw [ht] at hb
    have hσz : σ = 0 := by
      rcases hσ with h | h | h
      · exact h
      · rw [h] at hb
        linarith [norm_nonneg a]
      · simp at h
    subst hσz
    show (((1+0) • (0:E2), (2-(1-‖(0:E2)‖)*(1+0)/2) • (0:E2)), (1-‖(0:E2)‖)*(1+0)) = incidencePoint
    simp [incidencePoint]
  · rintro rfl
    refine ⟨⟨(0, (0, 0)), ⟨⟨by simp, le_rfl, by norm_num, by simp⟩, rfl, Or.inl rfl⟩, ?_⟩,
      ⟨((0, 1), 0), ⟨⟨⟨by norm_num, by simp⟩, Or.inr (by simp)⟩, rfl⟩, ?_⟩⟩
    · simp [chart2, incidencePoint]
    · simp [chart3, incidencePoint]

/-! ## The transverse face chart -/

theorem incidencePoint_mem : incidencePoint ∈ faceChartDomain := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩ <;> simp [incidencePoint] <;> norm_num

theorem face_t {p : Pt} (hp : p ∈ faceChartDomain) : p.2 = 1-‖p.1.1‖ := by
  have h1 := hp.1.1.2.1
  have h2 := hp.1.2.2.1
  linarith

/-- The coordinate chart on the common face near the incidence point. -/
def faceChart : faceChartDomain ≃ₜ (ball (0:E2) (1/2) ×ˢ ball (0:E2) (1/2) : Set Base) where
  toFun p := ⟨(p : Pt).1, by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; exact p.2.2.1
    · rw [mem_ball_zero_iff]; exact p.2.2.2⟩
  invFun z := ⟨((z : Base), 1-‖(z : Base).1‖), by
    have ha : ‖(z : Base).1‖ < 1/2 := mem_ball_zero_iff.1 z.2.1
    have hc : ‖(z : Base).2‖ < 1/2 := mem_ball_zero_iff.1 z.2.2
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ha, hc⟩ <;> simp only <;>
      linarith [norm_nonneg (z : Base).1, norm_nonneg (z : Base).2]⟩
  left_inv p := by
    apply Subtype.ext
    show (((p : Pt).1), 1-‖(p : Pt).1.1‖) = (p : Pt)
    rw [← face_t p.2]
  right_inv z := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk
      (continuous_const.sub (continuous_norm.comp (continuous_fst.comp continuous_subtype_val)))

theorem face_belt (p : faceChartDomain) : (p : Pt) ∈ beltSphere ↔ (p : Pt).1.1 = 0 := by
  constructor
  · rintro ⟨x, ⟨hx, hx0, -⟩, hxp⟩
    rw [← hxp]
    show (1+x.2.1) • x.1 = 0
    rw [hx0, smul_zero]
  · intro ha
    have ht : (p : Pt).2 = 1 := by rw [face_t p.2, ha, norm_zero, sub_zero]
    have hc : ‖(p : Pt).1.2‖ < 1/2 := p.2.2.2
    refine ⟨(0, (0, (3/2:ℝ)⁻¹ • (p : Pt).1.2)), ⟨⟨by simp, le_rfl, by norm_num, ?_⟩, rfl, Or.inl rfl⟩, ?_⟩
    · show ‖(3/2:ℝ)⁻¹ • (p : Pt).1.2‖ ≤ 1
      rw [norm_smul_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg (p : Pt).1.2]
    · refine Prod.ext (Prod.ext ?_ ?_) ?_
      · show (1+0:ℝ) • (0:E2) = (p : Pt).1.1
        rw [ha, smul_zero]
      · show (2-(1-‖(0:E2)‖)*(1+0)/2) • ((3/2:ℝ)⁻¹ • (p : Pt).1.2) = (p : Pt).1.2
        rw [smul_smul, norm_zero]
        norm_num
      · show (1-‖(0:E2)‖)*(1+0) = (p : Pt).2
        rw [ht, norm_zero]
        norm_num

theorem face_attaching (p : faceChartDomain) : (p : Pt) ∈ attachingSphere ↔ (p : Pt).1.2 = 0 := by
  constructor
  · rintro ⟨x, ⟨-, hx0⟩, hxp⟩
    rw [← hxp]
    show (2-x.1.2/2) • x.2 = 0
    rw [hx0, smul_zero]
  · intro hc
    have ht := face_t p.2
    have ha : ‖(p : Pt).1.1‖ < 1/2 := p.2.2.1
    refine ⟨(((p : Pt).1.1, (p : Pt).2), 0), ⟨⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show (2-(p : Pt).2/2) • (0:E2) = (p : Pt).1.2
    rw [smul_zero, hc]

/-! ## The checkpoint-2 terminal -/

/-- **CX-CLAUDE-W11 checkpoint 2.** The explicit model is a standard geometrically cancelling 2/3 pair. -/
theorem standardCancellingPairTarget_holds : standardCancellingPairTarget :=
  ⟨union_eq, continuous_φstd, φstd_nonneg, φstd_support, ⟨e2, fun _ => rfl⟩, attach2,
    ⟨e3, fun _ => rfl⟩, attach3, incidence, incidencePoint_mem,
    ⟨faceChart, fun _ => rfl, face_belt, face_attaching⟩⟩

/-- **Model product.** The slab with the standard cancelling pair attached is homeomorphic to the slab. The
homeomorphism preserves the base coordinate, fixes the lower face, and is the identity where `φstd` vanishes (off a
compact set). -/
theorem standardPair_product :
    ∃ h : (slab Base ∪ H2 ∪ H3 : Set Pt) ≃ₜ slab Base,
      (∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), ((h p : Pt)).1 = (p : Pt).1) ∧
      (∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), (p : Pt).2 = -1 → (h p : Pt) = (p : Pt)) ∧
      (∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), φstd (p : Pt).1 = 0 → (h p : Pt) = (p : Pt)) := by
  obtain ⟨D⟩ : Nonempty (DomeAbsorption φstd) := ⟨domeAbsorption continuous_φstd φstd_nonneg⟩
  exact ⟨(Homeomorph.setCongr union_eq).trans D.h,
    fun p => D.base (Homeomorph.setCongr union_eq p),
    fun p hp => D.lower_fixed (Homeomorph.setCongr union_eq p) hp,
    fun p hp => D.outside_fixed (Homeomorph.setCongr union_eq p) hp⟩

end Poincare4D.Geometric23Cancellation.StandardPair

#print axioms Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget_holds
#print axioms Poincare4D.Geometric23Cancellation.StandardPair.standardPair_product
