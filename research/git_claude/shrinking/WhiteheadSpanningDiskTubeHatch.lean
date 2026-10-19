import WhiteheadSpanningDiskTube

/-!
# The two interior hatched disks of the original clasp disk (CL-WHITEHEAD-TUBE-PREIMAGE, first milestone)

Freedman 1982, p. 407: `Δ^j_k ∩ (⋃ b)` consists of a collar on `∂Δ^j_k` "and various closed subdisks `ω`"; on these
"hatched" disks (Diagram 6.1) the level function later takes its prescribed values outside the box levels. For the
ORIGINAL tube `spanClosedTube R = tubeChart '' (univ ×ˢ closedBall 0 R)` and root's literal parametrizations

* `spanHatchLow R = (z ↦ (1/8 + wtε·wtr·Re z, 4·wtr·Im z)) '' closedBall 0 R`,
* `spanHatchHigh R = (z ↦ (2π - 1/8 - wtε·wtr·Re z, -(4·wtr·Im z))) '' closedBall 0 R`,

this file proves (for `0 ≤ R ≤ 2`, covering root's regime `0 < R ≤ 1`): they are the sets `hatchA R`, `hatchB R` of
`WhiteheadSpanningDiskTube` (`spanHatchLow_eq`, `spanHatchHigh_eq`); their images under `spanMap` are EXACTLY the
original normal cross-sections of the tube at the tips of hook A and hook B, `tubeChart '' ({cA} ×ˢ closedBall 0 R)` and
`tubeChart '' ({cB} ×ˢ closedBall 0 R)` (`spanMap_image_spanHatchLow`, `spanMap_image_spanHatchHigh`; pointwise
`spanMap_hatchLow_apply`, `spanMap_hatchHigh_apply`); they are compact, nonempty, contained in `spanInner`, disjoint from
each other, from `spanEdge` and from the four collars. Together with `spanMap_mem_tubeSet_iff` this gives
`spanDomain ∩ spanMap ⁻¹' spanClosedTube R = (collars) ∪ spanHatchLow R ∪ spanHatchHigh R`
(`spanDomain_inter_preimage_spanClosedTube`). The collar as an embedded annulus is the next milestone; nothing here is a
statement about the actual Casson handle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### Root's literal objects -/

/-- The closed original tube of source radius `R`. -/
def spanClosedTube (R : ℝ) : Set (Real.Angle × ℂ) := tubeChart '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) R)

/-- The hatched disk of the lower clasp branch (at the tip of hook A). -/
def spanHatchLow (R : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)) '' Metric.closedBall (0 : ℂ) R

/-- The hatched disk of the upper clasp branch (at the tip of hook B). -/
def spanHatchHigh (R : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))) '' Metric.closedBall (0 : ℂ) R

theorem spanClosedTube_eq_tubeSet (R : ℝ) : spanClosedTube R = tubeSet R := rfl

theorem wtε_mul_wtr : wtε * wtr = 1 / 8192 := by norm_num [wtε, wtr]
theorem four_mul_wtr : 4 * wtr = 1 / 64 := by norm_num [wtr]

theorem normSq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_mk_le {x y R : ℝ} (hR0 : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ R ^ 2) : ‖(⟨x, y⟩ : ℂ)‖ ≤ R := by
  rw [Complex.norm_def, Complex.normSq_mk]
  calc Real.sqrt (x * x + y * y) = Real.sqrt (x ^ 2 + y ^ 2) := by ring_nf
    _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h
    _ = R := Real.sqrt_sq hR0

/-! ### Equality with the sets of the exact tube pattern -/

theorem spanHatchLow_eq {R : ℝ} (hR0 : 0 ≤ R) : spanHatchLow R = hatchA R := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    refine mem_hatchA.2 ?_
    show (8192 * ((1 / 8 : ℝ) + wtε * wtr * z.re - 1 / 8)) ^ 2 + (64 * (4 * wtr * z.im)) ^ 2 ≤ R ^ 2
    rw [wtε_mul_wtr, four_mul_wtr,
      show (8192 * ((1 / 8 : ℝ) + 1 / 8192 * z.re - 1 / 8)) ^ 2 + (64 * (1 / 64 * z.im)) ^ 2 = ‖z‖ ^ 2 by
        rw [normSq_eq_re_im]; ring]
    exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  · intro hp
    refine ⟨⟨8192 * (p.1 - 1 / 8), 64 * p.2⟩, mem_closedBall_zero_iff.2 (norm_mk_le hR0 (mem_hatchA.1 hp)), ?_⟩
    show ((1 / 8 : ℝ) + wtε * wtr * (8192 * (p.1 - 1 / 8)), 4 * wtr * (64 * p.2)) = p
    rw [wtε_mul_wtr, four_mul_wtr]
    ext <;> simp

theorem spanHatchHigh_eq {R : ℝ} (hR0 : 0 ≤ R) : spanHatchHigh R = hatchB R := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    refine mem_hatchB.2 ?_
    show (8192 * (2 * π - (1 / 8 : ℝ) - wtε * wtr * z.re - (2 * π - 1 / 8))) ^ 2 + (64 * -(4 * wtr * z.im)) ^ 2 ≤
      R ^ 2
    rw [wtε_mul_wtr, four_mul_wtr,
      show (8192 * (2 * π - (1 / 8 : ℝ) - 1 / 8192 * z.re - (2 * π - 1 / 8))) ^ 2 + (64 * -(1 / 64 * z.im)) ^ 2 =
        ‖z‖ ^ 2 by rw [normSq_eq_re_im]; ring]
    exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  · intro hp
    have hh := mem_hatchB.1 hp
    refine ⟨⟨-(8192 * (p.1 - (2 * π - 1 / 8))), -(64 * p.2)⟩,
      mem_closedBall_zero_iff.2 (norm_mk_le hR0 (by nlinarith)), ?_⟩
    show (2 * π - (1 / 8 : ℝ) - wtε * wtr * -(8192 * (p.1 - (2 * π - 1 / 8))), -(4 * wtr * -(64 * p.2))) = p
    rw [wtε_mul_wtr, four_mul_wtr]
    ext <;> simp

/-! ### Exact images: the hook-tip normal cross-sections -/

theorem cA_mem_hookA : sW1 ≤ cA ∧ cA ≤ sW2 := by
  have := LH_pos
  exact ⟨by unfold cA; linarith, by rw [sW2_eq]; linarith⟩

theorem cB_mem_hookB : sW3 ≤ cB ∧ cB ≤ sW4 + 2 * π := by
  have := LH_pos
  exact ⟨by unfold cB; linarith, by rw [sW4_eq]; linarith⟩

theorem spanMap_hatchLow_apply {z : ℂ} (hz : ‖z‖ ≤ 2) :
    spanMap ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im) = tubeChart ((cA : Real.Angle), z) := by
  obtain ⟨hre1, hre2⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hφ : φA cA = 0 := by unfold φA; ring
  rw [tubeChart_hookA cA_mem_hookA.1 cA_mem_hookA.2, hφ, Real.cos_zero, Real.sin_zero, spanMap_apply,
    WI_of_le (by rw [wtε_mul_wtr]; linarith)]
  refine Prod.ext ?_ ?_
  · show (((1 / 8 : ℝ) + wtε * wtr * z.re : ℝ) : Real.Angle) =
      (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * z.re) * 1) : ℝ) : Real.Angle)
    rw [← Real.Angle.coe_add]
    congr 1
    unfold θA wtε wtr; ring
  · show (((4 * wtr * z.im : ℝ)) : ℂ) * liq = (((1 / 4 + wtr * z.re) * 0 : ℝ) : ℂ) + ((wtr * z.im : ℝ) : ℂ) * Complex.I
    unfold liq
    push_cast
    ring

theorem spanMap_hatchHigh_apply {z : ℂ} (hz : ‖z‖ ≤ 2) :
    spanMap (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im)) = tubeChart ((cB : Real.Angle), z) := by
  have hπ := pi_gt'
  obtain ⟨hre1, hre2⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hφ : φB cB = 0 := by unfold φB; ring
  rw [tubeChart_hookB cB_mem_hookB.1 cB_mem_hookB.2, hφ, Real.cos_zero, Real.sin_zero, spanMap_apply,
    WI_of_ge (by rw [wtε_mul_wtr]; linarith)]
  refine Prod.ext ?_ ?_
  · show (((2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re : ℝ)) : Real.Angle) =
      (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * z.re) * 1) : ℝ) : Real.Angle)
    rw [← Real.Angle.coe_add,
      show 2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re = (θB + -wtε * ((1 / 4 + wtr * z.re) * 1)) + 2 * π by
        unfold θB wtε wtr; ring,
      Real.Angle.coe_add _ (2 * π), Real.Angle.coe_two_pi, add_zero]
  · show (((-(4 * wtr * z.im) : ℝ)) : ℂ) * lq =
      (((1 / 4 + wtr * z.re) * 0 : ℝ) : ℂ) * Complex.I - ((wtr * z.im : ℝ) : ℂ)
    unfold lq
    push_cast
    ring

/-- **The lower hatched disk is carried onto the normal cross-section of the tube at the tip of hook A.** -/
theorem spanMap_image_spanHatchLow {R : ℝ} (hR : R ≤ 2) :
    spanMap '' spanHatchLow R = tubeChart '' ({(cA : Real.Angle)} ×ˢ Metric.closedBall (0 : ℂ) R) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hR
    exact ⟨((cA : Real.Angle), z), ⟨rfl, hz⟩, (spanMap_hatchLow_apply hz').symm⟩
  · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
    have hu' : u = (cA : Real.Angle) := hu
    subst hu'
    have hz' : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hR
    exact ⟨_, ⟨z, hz, rfl⟩, spanMap_hatchLow_apply hz'⟩

/-- **The upper hatched disk is carried onto the normal cross-section of the tube at the tip of hook B.** -/
theorem spanMap_image_spanHatchHigh {R : ℝ} (hR : R ≤ 2) :
    spanMap '' spanHatchHigh R = tubeChart '' ({(cB : Real.Angle)} ×ˢ Metric.closedBall (0 : ℂ) R) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hR
    exact ⟨((cB : Real.Angle), z), ⟨rfl, hz⟩, (spanMap_hatchHigh_apply hz').symm⟩
  · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
    have hu' : u = (cB : Real.Angle) := hu
    subst hu'
    have hz' : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hR
    exact ⟨_, ⟨z, hz, rfl⟩, spanMap_hatchHigh_apply hz'⟩

/-! ### Closed, nonempty, interior, disjoint -/

theorem continuous_hatchLowMap :
    Continuous fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im) :=
  (continuous_const.add (continuous_const.mul Complex.continuous_re)).prodMk
    (continuous_const.mul Complex.continuous_im)

theorem continuous_hatchHighMap :
    Continuous fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im)) :=
  (continuous_const.sub (continuous_const.mul Complex.continuous_re)).prodMk
    (continuous_const.mul Complex.continuous_im).neg

theorem isCompact_spanHatchLow (R : ℝ) : IsCompact (spanHatchLow R) :=
  (isCompact_closedBall (0 : ℂ) R).image continuous_hatchLowMap

theorem isCompact_spanHatchHigh (R : ℝ) : IsCompact (spanHatchHigh R) :=
  (isCompact_closedBall (0 : ℂ) R).image continuous_hatchHighMap

theorem isClosed_spanHatchLow (R : ℝ) : IsClosed (spanHatchLow R) := (isCompact_spanHatchLow R).isClosed
theorem isClosed_spanHatchHigh (R : ℝ) : IsClosed (spanHatchHigh R) := (isCompact_spanHatchHigh R).isClosed

theorem spanHatchLow_nonempty {R : ℝ} (hR0 : 0 ≤ R) : (spanHatchLow R).Nonempty :=
  ⟨_, 0, mem_closedBall_self hR0, rfl⟩

theorem spanHatchHigh_nonempty {R : ℝ} (hR0 : 0 ≤ R) : (spanHatchHigh R).Nonempty :=
  ⟨_, 0, mem_closedBall_self hR0, rfl⟩

/-- Coordinates of the points of the lower hatched disk. -/
theorem spanHatchLow_bounds {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchLow R) :
    |p.1 - 1 / 8| ≤ 1 / 4096 ∧ |p.2| ≤ 1 / 32 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hR
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz')
  obtain ⟨h3, h4⟩ := abs_le.1 ((Complex.abs_im_le_norm z).trans hz')
  show |(1 / 8 : ℝ) + wtε * wtr * z.re - 1 / 8| ≤ 1 / 4096 ∧ |4 * wtr * z.im| ≤ 1 / 32
  rw [wtε_mul_wtr, four_mul_wtr]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Coordinates of the points of the upper hatched disk. -/
theorem spanHatchHigh_bounds {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchHigh R) :
    |p.1 - (2 * π - 1 / 8)| ≤ 1 / 4096 ∧ |p.2| ≤ 1 / 32 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hR
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz')
  obtain ⟨h3, h4⟩ := abs_le.1 ((Complex.abs_im_le_norm z).trans hz')
  show |2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re - (2 * π - 1 / 8)| ≤ 1 / 4096 ∧ |-(4 * wtr * z.im)| ≤ 1 / 32
  rw [wtε_mul_wtr, four_mul_wtr, abs_neg]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem spanHatchLow_subset_spanInner {R : ℝ} (hR : R ≤ 2) : spanHatchLow R ⊆ spanInner := by
  intro p hp
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := spanHatchLow_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hc := spanCap_nonneg p.2
  refine mem_spanInner.2 ⟨by linarith, ?_, ?_⟩
  · unfold spanA; linarith
  · unfold spanB; linarith

theorem spanHatchHigh_subset_spanInner {R : ℝ} (hR : R ≤ 2) : spanHatchHigh R ⊆ spanInner := by
  intro p hp
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := spanHatchHigh_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hc := spanCap_nonneg p.2
  refine mem_spanInner.2 ⟨by linarith, ?_, ?_⟩
  · unfold spanA; linarith
  · unfold spanB; linarith

theorem disjoint_spanInner_spanEdge : Disjoint spanInner spanEdge :=
  Set.disjoint_left.2 fun _ h1 h2 => (mem_spanEdge.1 h2).2 h1

theorem disjoint_spanHatchLow_spanEdge {R : ℝ} (hR : R ≤ 2) : Disjoint (spanHatchLow R) spanEdge :=
  disjoint_spanInner_spanEdge.mono_left (spanHatchLow_subset_spanInner hR)

theorem disjoint_spanHatchHigh_spanEdge {R : ℝ} (hR : R ≤ 2) : Disjoint (spanHatchHigh R) spanEdge :=
  disjoint_spanInner_spanEdge.mono_left (spanHatchHigh_subset_spanInner hR)

theorem disjoint_spanHatchLow_spanHatchHigh {R : ℝ} (hR : R ≤ 2) :
    Disjoint (spanHatchLow R) (spanHatchHigh R) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have hπ := pi_gt'
  obtain ⟨a1, -⟩ := spanHatchLow_bounds hR h1
  obtain ⟨b1, -⟩ := spanHatchHigh_bounds hR h2
  obtain ⟨a1a, a1b⟩ := abs_le.1 a1
  obtain ⟨b1a, b1b⟩ := abs_le.1 b1
  linarith

/-- The hatched disks lie off the four collars. -/
theorem spanHatchLow_not_mem_collars {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchLow R) :
    p ∉ collarI R ∧ p ∉ collarIII R ∧ p ∉ collarA R ∧ p ∉ collarB R := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := spanHatchLow_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  have hW : WI p.1 = liq := WI_of_le (by linarith)
  have hn : ‖WI p.1‖ = 1 / 4 := by rw [hW, liq, norm_mul, Complex.norm_real, Complex.norm_I]; norm_num
  have hRw : R * wtr ≤ 1 / 128 := by unfold wtr; linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (mem_collarI.1 h).2.2.2; rw [hn] at this; linarith
  · have := (mem_collarIII.1 h).2.2.2; rw [hn] at this; linarith
  · have := (mem_collarA.1 h).2.1; unfold spanB at this; linarith
  · have := (mem_collarB.1 h).2.1; unfold spanA at this; linarith

theorem spanHatchHigh_not_mem_collars {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchHigh R) :
    p ∉ collarI R ∧ p ∉ collarIII R ∧ p ∉ collarA R ∧ p ∉ collarB R := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := spanHatchHigh_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  have hW : WI p.1 = lq := WI_of_ge (by linarith)
  have hn : ‖WI p.1‖ = 1 / 4 := by rw [hW, lq, Complex.norm_real]; norm_num
  have hRw : R * wtr ≤ 1 / 128 := by unfold wtr; linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (mem_collarI.1 h).2.2.2; rw [hn] at this; linarith
  · have := (mem_collarIII.1 h).2.2.2; rw [hn] at this; linarith
  · have := (mem_collarA.1 h).2.1; unfold spanB at this; linarith
  · have := (mem_collarB.1 h).2.1; unfold spanA at this; linarith

/-- **The exact preimage in root's form** (collars still as explicit sets; the annulus is the next milestone). -/
theorem spanDomain_inter_preimage_spanClosedTube {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    spanDomain ∩ spanMap ⁻¹' spanClosedTube R =
      (spanDomain ∩ (collarI R ∪ collarIII R ∪ collarA R ∪ collarB R)) ∪ spanHatchLow R ∪ spanHatchHigh R := by
  rw [spanHatchLow_eq hR0, spanHatchHigh_eq hR0]
  ext p
  constructor
  · rintro ⟨hp, hx⟩
    rcases (spanMap_mem_tubeSet_iff hR0 hR hp).1 hx with h | h | h | h | h | h
    · exact Or.inl (Or.inl ⟨hp, Or.inl (Or.inl (Or.inl h))⟩)
    · exact Or.inl (Or.inl ⟨hp, Or.inl (Or.inl (Or.inr h))⟩)
    · exact Or.inl (Or.inl ⟨hp, Or.inl (Or.inr h)⟩)
    · exact Or.inl (Or.inl ⟨hp, Or.inr h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((⟨hp, h⟩ | h) | h)
    · refine ⟨hp, (spanMap_mem_tubeSet_iff hR0 hR hp).2 ?_⟩
      rcases h with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hp : p ∈ spanDomain := spanInner_subset (spanHatchLow_subset_spanInner hR ((spanHatchLow_eq hR0).symm ▸ h))
      exact ⟨hp, (spanMap_mem_tubeSet_iff hR0 hR hp).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
    · have hp : p ∈ spanDomain :=
        spanInner_subset (spanHatchHigh_subset_spanInner hR ((spanHatchHigh_eq hR0).symm ▸ h))
      exact ⟨hp, (spanMap_mem_tubeSet_iff hR0 hR hp).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩

end Poincare4D.BingShrinking.Whitehead
