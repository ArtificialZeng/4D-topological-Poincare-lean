import H6CModelPatches
/-! Rechecked W11 literal reference handle charts and CP2 factor maps in local RefGeometry. -/
noncomputable section
set_option autoImplicit false
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
namespace Poincare4D.Section10H6.RefGeometry
def slab (B : Type) : Set (B × ℝ) := {p | -1 ≤ p.2 ∧ p.2 ≤ 0}
def domeRegion {B : Type} (φ : B → ℝ) : Set (B × ℝ) := {p | -1 ≤ p.2 ∧ p.2 ≤ φ p.1}
abbrev Base := E2 × E2
/-- Points `((a, c), t)`. -/
abbrev Pt := Base × ℝ

/-- The model 2-handle. -/
def H2 : Set Pt :=
  {p | 0 ≤ p.2 ∧ 1 ≤ ‖p.1.1‖+p.2 ∧ ‖p.1.1‖+p.2 ≤ 2 ∧ ‖p.1.2‖ ≤ 2-p.2/2}

/-- The model 3-handle. -/
def H3 : Set Pt :=
  {p | 0 ≤ p.2 ∧ ‖p.1.1‖+p.2 ≤ 1 ∧ ‖p.1.2‖ ≤ 2-p.2/2}

/-- The dome profile. -/
def φstd (z : Base) : ℝ := max 0 (min (2-‖z.1‖) (4-2*‖z.2‖))

/-- Boxy standard 2-handle `D² × ([0,1] × D²)`. -/
def handle2Dom : Set (E2 × (ℝ × E2)) :=
  {x | ‖x.1‖ ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧ ‖x.2.2‖ ≤ 1}

/-- Its attaching region `S¹ × ([0,1] × D²)`. -/
def handle2Attach : Set (E2 × (ℝ × E2)) := {x | x ∈ handle2Dom ∧ ‖x.1‖ = 1}

/-- Its belt sphere `{0} × ∂([0,1] × D²)`. -/
def handle2Belt : Set (E2 × (ℝ × E2)) :=
  {x | x ∈ handle2Dom ∧ x.1 = 0 ∧ (x.2.1 = 0 ∨ x.2.1 = 1 ∨ ‖x.2.2‖ = 1)}

/-- The 2-handle chart. -/
def chart2 (x : E2 × (ℝ × E2)) : Pt :=
  (((1+x.2.1) • x.1, (2-(1-‖x.1‖)*(1+x.2.1)/2) • x.2.2), (1-‖x.1‖)*(1+x.2.1))

def handle3Dom : Set ((E2 × ℝ) × E2) := {x | x.1 ∈ cone3 ∧ ‖x.2‖ ≤ 1}

/-- Its attaching region `∂cone3 × D²`. -/
def handle3Attach : Set ((E2 × ℝ) × E2) := {x | x ∈ handle3Dom ∧ x.1 ∈ cone3Boundary}

/-- Its attaching sphere `∂cone3 × {0}`. -/
def handle3AttachSphere : Set ((E2 × ℝ) × E2) := {x | x.1 ∈ cone3Boundary ∧ x.2 = 0}

/-- The 3-handle chart. -/
def chart3 (x : (E2 × ℝ) × E2) : Pt := ((x.1.1, (2-x.1.2/2) • x.2), x.1.2)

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

def ψ2 : StandardHandle 2 3 ≃ₜ handle2Dom where
  toFun p := ⟨((p.1 : E2), ((cylBall.symm p.2 : cyl) : ℝ × E2)), p.1.2, (cylBall.symm p.2).2⟩
  invFun x := (⟨(x : E2 × (ℝ × E2)).1, x.2.1⟩, cylBall ⟨(x : E2 × (ℝ × E2)).2, x.2.2⟩)
  left_inv p := Prod.ext rfl (cylBall.apply_symm_apply p.2)
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show ((cylBall.symm (cylBall ⟨(x : E2 × (ℝ × E2)).2, x.2.2⟩) : cyl) : ℝ × E2) = _
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (cylBall.symm.continuous.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · exact cylBall.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- The reference 3-handle `D³ × D²` onto the boxy `handle3Dom`, normalizing the core factor. -/
def ψ3 : StandardHandle 3 2 ≃ₜ handle3Dom where
  toFun p := ⟨(((coneBall.symm p.1 : cone3) : E2 × ℝ), (p.2 : E2)), (coneBall.symm p.1).2, p.2.2⟩
  invFun x := (coneBall ⟨(x : (E2 × ℝ) × E2).1, x.2.1⟩, ⟨(x : (E2 × ℝ) × E2).2, x.2.2⟩)
  left_inv p := by
    refine Prod.ext ?_ rfl
    show coneBall ⟨((coneBall.symm p.1 : cone3) : E2 × ℝ), _⟩ = p.1
    simp
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    show ((coneBall.symm (coneBall ⟨(x : (E2 × ℝ) × E2).1, x.2.1⟩) : cone3) : E2 × ℝ) = _
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (coneBall.symm.continuous.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact coneBall.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _


/-- The metric-disk and norm-sublevel disk conventions agree. -/
def diskCell (n : ℕ) : Disk n ≃ₜ ClosedCell n :=
  Homeomorph.setCongr (by ext x; change dist x 0 ≤ 1 ↔ ‖x‖ ≤ 1; rw [dist_zero_right])
def reference2 : CompactTriadInterface.Handle 2 ≃ₜ H2 :=
  ((diskCell 2).prodCongr (diskCell 3)).trans (ψ2.trans e2)
def reference3 : CompactTriadInterface.Handle 3 ≃ₜ H3 :=
  ((diskCell 3).prodCongr (diskCell 2)).trans (ψ3.trans e3)
theorem reference2_cross (c a : Disk 2) :
    (reference2 (c,CompactTriadInterface.sphereDisk (referenceAlong.first a))).val =
      chart2 (c.val,(0,a.val)) := by
  have hb : diskCell 3 (CompactTriadInterface.sphereDisk (referenceAlong.first a)) = cylBall (cap a) := rfl
  change chart2 (c.val,(cylBall.symm (diskCell 3 (CompactTriadInterface.sphereDisk (referenceAlong.first a)))).val) = _
  rw [hb,cylBall.symm_apply_apply]
  rfl
theorem reference3_cross (c a : Disk 2) :
    (reference3 (CompactTriadInterface.sphereDisk (referenceAcross.first c),a)).val =
      chart3 ((c.val,1-‖c.val‖),a.val) := by
  have hb : diskCell 3 (CompactTriadInterface.sphereDisk (referenceAcross.first c)) = coneBall (slope c) := rfl
  change chart3 ((coneBall.symm (diskCell 3 (CompactTriadInterface.sphereDisk (referenceAcross.first c)))).val,a.val) = _
  rw [hb,coneBall.symm_apply_apply]
  rfl
theorem reference_cross (c a : Disk 2) :
    (reference3 (CompactTriadInterface.sphereDisk (referenceAcross.first c),a)).val =
      (reference2 (c,CompactTriadInterface.sphereDisk (referenceAlong.first a))).val := by
  rw [reference2_cross,reference3_cross]
  simp only [chart2,chart3,add_zero,mul_one,one_smul]
end Poincare4D.Section10H6.RefGeometry
