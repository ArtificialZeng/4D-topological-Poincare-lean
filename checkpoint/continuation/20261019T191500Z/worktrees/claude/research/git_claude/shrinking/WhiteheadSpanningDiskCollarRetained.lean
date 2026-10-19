import WhiteheadSpanningDiskCollarFiber

/-!
# The retained disk `δ R = (spanDomain \ collarSet R) ∪ innerCircle R` (CL-WHITEHEAD-COLLAR-TRUNCATION, root's form)

Root's retained set (`COLLAR-TRUNCATION.md`, integration `970f0f34`) equals the explicit open-collar truncation
`truncDisk R` (`retained_eq_truncDisk`). Both the original capsule `spanDomain` (under the profile `capsuleProfile`)
and `truncDisk R` (under `truncHalf R`) are regions under continuous profiles, so by `WhiteheadSpanningDiskCollarFiber`
they are closed disks, homeomorphic to each other (`nonempty_spanDomain_homeomorph_truncDisk`), and
`interior (truncDisk R) = truncInner R`, `frontier (truncDisk R) = truncEdge R = innerCircle R`. The inner circle is
the embedding `u ↦ collarMap R (u, 1)` of the original circle parameter, with
`spanMap (collarMap R (u, 1)) = tubeChart (u, R · collarNormal u)` at normal norm `R`. The main theorem
`collar_truncation_contract` proves root's typed contract (`whitehead-spanning-disk-build/CollarTruncContract.lean`).
Nothing here concerns heights, box levels, flatness or the actual Casson handle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Filter

/-! ### The original capsule as a region under a profile -/

/-- The half-height of the original capsule `spanDomain` over `s`. -/
def capsuleProfile (s : ℝ) : ℝ :=
  if s ≤ spanA then Real.sqrt (1 - ((spanA - s) / spanD) ^ 2)
  else if spanB ≤ s then Real.sqrt (1 - ((s - spanB) / spanD) ^ 2)
  else 1

theorem capsuleProfile_of_le {s : ℝ} (h : s ≤ spanA) :
    capsuleProfile s = Real.sqrt (1 - ((spanA - s) / spanD) ^ 2) := by
  simp only [capsuleProfile, h, ↓reduceIte]

theorem capsuleProfile_of_ge {s : ℝ} (h : spanB ≤ s) :
    capsuleProfile s = Real.sqrt (1 - ((s - spanB) / spanD) ^ 2) := by
  have : ¬ s ≤ spanA := not_le.2 (spanA_lt_spanB.trans_le h)
  simp only [capsuleProfile, this, h, ↓reduceIte]

theorem capsuleProfile_of_mem {s : ℝ} (h1 : spanA < s) (h2 : s < spanB) : capsuleProfile s = 1 := by
  simp only [capsuleProfile, not_le.2 h1, not_le.2 h2, ↓reduceIte]

theorem capsuleProfile_fiber : FiberProfile (spanA - spanD) (spanB + spanD) capsuleProfile := by
  have hD := spanD_pos
  have hAB := spanA_lt_spanB
  have hend : ∀ x : ℝ, Real.sqrt (1 - ((x - x) / spanD) ^ 2) = 1 := by
    intro x; rw [sub_self, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have hcapL : Continuous fun s : ℝ => Real.sqrt (1 - ((spanA - s) / spanD) ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_const.sub continuous_id).div_const _).pow 2))
    have hcapR : Continuous fun s : ℝ => Real.sqrt (1 - ((s - spanB) / spanD) ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_id.sub continuous_const).div_const _).pow 2))
    have hinner : Continuous fun s : ℝ => if spanB ≤ s then Real.sqrt (1 - ((s - spanB) / spanD) ^ 2) else 1 := by
      refine Continuous.if_le hcapR continuous_const continuous_const continuous_id ?_
      intro s h
      have h' : spanB = s := h
      subst h'
      rw [hend]
    show Continuous fun s : ℝ => if s ≤ spanA then Real.sqrt (1 - ((spanA - s) / spanD) ^ 2)
      else if spanB ≤ s then Real.sqrt (1 - ((s - spanB) / spanD) ^ 2) else 1
    refine Continuous.if_le hcapL hinner continuous_id continuous_const ?_
    intro s h
    have h' : s = spanA := h
    subst h'
    have hnot : ¬ spanB ≤ spanA := not_le.2 hAB
    simp only [hnot, ↓reduceIte]
    rw [hend]
  · intro s
    unfold capsuleProfile
    split_ifs
    · positivity
    · positivity
    · norm_num
  · rw [capsuleProfile_of_le (by linarith), show spanA - (spanA - spanD) = spanD by ring,
      div_self hD.ne', one_pow, sub_self, Real.sqrt_zero]
  · rw [capsuleProfile_of_ge (by linarith), show spanB + spanD - spanB = spanD by ring,
      div_self hD.ne', one_pow, sub_self, Real.sqrt_zero]
  · intro s h1 h2
    rcases le_or_gt s spanA with hs | hs
    · rw [capsuleProfile_of_le hs]
      have hX0 : 0 ≤ (spanA - s) / spanD := div_nonneg (by linarith) hD.le
      have hX1 : (spanA - s) / spanD < 1 := by rw [div_lt_one hD]; linarith
      exact Real.sqrt_pos.2 (by nlinarith)
    · rcases lt_or_ge s spanB with hs' | hs'
      · rw [capsuleProfile_of_mem hs hs']; norm_num
      · rw [capsuleProfile_of_ge hs']
        have hX0 : 0 ≤ (s - spanB) / spanD := div_nonneg (by linarith) hD.le
        have hX1 : (s - spanB) / spanD < 1 := by rw [div_lt_one hD]; linarith
        exact Real.sqrt_pos.2 (by nlinarith)

/-- The unit-cap computation. -/
theorem unit_cap_iff {X t : ℝ} (hX : 0 ≤ X) :
    X ^ 2 + t ^ 2 ≤ 1 ↔ X ≤ 1 ∧ |t| ≤ Real.sqrt (1 - X ^ 2) := by
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg t], Real.abs_le_sqrt (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have hn : 0 ≤ 1 - X ^ 2 := by nlinarith
    have h4 : |t| ^ 2 ≤ 1 - X ^ 2 := by
      calc |t| ^ 2 ≤ (Real.sqrt (1 - X ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = 1 - X ^ 2 := Real.sq_sqrt hn
    rw [sq_abs] at h4
    linarith

/-- The capsule edge inequality in terms of the cap coordinate `X = (distance to the side end)/d`. -/
theorem cap_ineq_iff {X t : ℝ} (hX : 0 ≤ X) (ht : |t| ≤ 1) :
    spanD * X ≤ spanCap t ↔ X ^ 2 + t ^ 2 ≤ 1 := by
  have hD := spanD_pos
  have hin : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.1 ht]
  unfold spanCap
  rw [mul_le_mul_iff_of_pos_left hD, Real.le_sqrt hX hin]
  constructor <;> intro h <;> linarith

/-- **The original capsule is the region under `capsuleProfile`.** -/
theorem spanDomain_eq_fiberRegion :
    spanDomain = fiberRegion (spanA - spanD) (spanB + spanD) capsuleProfile := by
  have hD := spanD_pos
  have hAB := spanA_lt_spanB
  ext ⟨s, t⟩
  rw [mem_spanDomain]
  show _ ↔ spanA - spanD ≤ s ∧ s ≤ spanB + spanD ∧ |t| ≤ capsuleProfile s
  simp only
  have hc0 := spanCap_nonneg t
  have hcD := spanCap_le t
  rcases le_or_gt s spanA with hs | hs
  · rw [capsuleProfile_of_le hs]
    have hX0 : 0 ≤ (spanA - s) / spanD := div_nonneg (by linarith) hD.le
    have hXs : spanD * ((spanA - s) / spanD) = spanA - s := mul_div_cancel₀ _ hD.ne'
    constructor
    · rintro ⟨ht, hl, -⟩
      have h1 : spanD * ((spanA - s) / spanD) ≤ spanCap t := by rw [hXs]; linarith
      obtain ⟨hX1, ht'⟩ := (unit_cap_iff hX0).1 ((cap_ineq_iff hX0 ht).1 h1)
      refine ⟨?_, by linarith, ht'⟩
      rw [div_le_one hD] at hX1; linarith
    · rintro ⟨h1, -, h3⟩
      have hX1 : (spanA - s) / spanD ≤ 1 := by rw [div_le_one hD]; linarith
      have hsq := (unit_cap_iff hX0).2 ⟨hX1, h3⟩
      have ht : |t| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ((spanA - s) / spanD)]
      have := (cap_ineq_iff hX0 ht).2 hsq
      rw [hXs] at this
      exact ⟨ht, by linarith, by linarith⟩
  · rcases lt_or_ge s spanB with hs' | hs'
    · rw [capsuleProfile_of_mem hs hs']
      constructor
      · rintro ⟨ht, -, -⟩; exact ⟨by linarith, by linarith, ht⟩
      · rintro ⟨-, -, ht⟩; exact ⟨ht, by linarith, by linarith⟩
    · rw [capsuleProfile_of_ge hs']
      have hX0 : 0 ≤ (s - spanB) / spanD := div_nonneg (by linarith) hD.le
      have hXs : spanD * ((s - spanB) / spanD) = s - spanB := mul_div_cancel₀ _ hD.ne'
      constructor
      · rintro ⟨ht, -, hu⟩
        have h1 : spanD * ((s - spanB) / spanD) ≤ spanCap t := by rw [hXs]; linarith
        obtain ⟨hX1, ht'⟩ := (unit_cap_iff hX0).1 ((cap_ineq_iff hX0 ht).1 h1)
        refine ⟨by linarith, ?_, ht'⟩
        rw [div_le_one hD] at hX1; linarith
      · rintro ⟨-, h2, h3⟩
        have hX1 : (s - spanB) / spanD ≤ 1 := by rw [div_le_one hD]; linarith
        have hsq := (unit_cap_iff hX0).2 ⟨hX1, h3⟩
        have ht : |t| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ((s - spanB) / spanD)]
        have := (cap_ineq_iff hX0 ht).2 hsq
        rw [hXs] at this
        exact ⟨ht, by linarith, by linarith⟩

/-! ### The truncated disk as a region under a profile -/

theorem truncHalf_fiber {R : ℝ} (hR : R ≤ 2) : FiberProfile (truncLeft R) (truncRight R) (truncHalf R) :=
  ⟨truncLeft_lt_truncRight hR, continuous_truncHalf hR, truncHalf_nonneg hR, truncHalf_left hR,
    truncHalf_right hR, fun _ h1 h2 => truncHalf_pos hR h1 h2⟩

theorem truncDisk_eq_fiberRegion {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    truncDisk R = fiberRegion (truncLeft R) (truncRight R) (truncHalf R) :=
  truncDisk_eq hR0 hR

/-- **Exact planar interior of the truncated disk.** -/
theorem interior_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : interior (truncDisk R) = truncInner R := by
  rw [truncDisk_eq_fiberRegion hR0 hR, interior_fiberRegion (truncHalf_fiber hR)]
  rfl

/-- **Exact planar frontier of the truncated disk.** -/
theorem frontier_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) : frontier (truncDisk R) = truncEdge R := by
  rw [truncDisk_eq_fiberRegion hR0 hR, frontier_fiberRegion (truncHalf_fiber hR)]
  rfl

/-- **The original capsule is homeomorphic to the truncated disk.** -/
theorem nonempty_spanDomain_homeomorph_truncDisk {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    Nonempty (spanDomain ≃ₜ truncDisk R) := by
  obtain ⟨e⟩ := nonempty_fiberRegion_homeomorph capsuleProfile_fiber (truncHalf_fiber hR)
  exact ⟨((Homeomorph.setCongr spanDomain_eq_fiberRegion).trans e).trans
    (Homeomorph.setCongr (truncDisk_eq_fiberRegion hR0 hR).symm)⟩

/-! ### Root's retained set -/

theorem openCollarI_subset (R : ℝ) : openCollarI R ⊆ collarI R := fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩
theorem openCollarIII_subset (R : ℝ) : openCollarIII R ⊆ collarIII R :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩
theorem openCollarA_subset (R : ℝ) : openCollarA R ⊆ collarA R := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩
theorem openCollarB_subset (R : ℝ) : openCollarB R ⊆ collarB R := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

/-- **Root's retained set is the explicit open-collar truncation.** -/
theorem retained_eq_truncDisk {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    (spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1} = truncDisk R := by
  rw [← truncEdge_eq hR hR2]
  ext p
  constructor
  · rintro (⟨hd, hnc⟩ | he)
    · refine ⟨hd, ?_⟩
      rintro (((h | h) | h) | h)
      · exact hnc (Or.inl (Or.inl (Or.inl (openCollarI_subset R h))))
      · exact hnc (Or.inl (Or.inl (Or.inr (openCollarIII_subset R h))))
      · exact hnc (Or.inl (Or.inr (openCollarA_subset R h)))
      · exact hnc (Or.inr (openCollarB_subset R h))
    · exact truncEdge_subset_truncDisk hR.le hR2 he
  · intro hp
    by_cases hc : p ∈ collarSet R
    · exact Or.inr (mem_truncEdge_of_collar hR.le hR2 hp hc)
    · exact Or.inl ⟨hp.1, hc⟩

/-! ### The inner circle -/

/-- The inner circle as a map of the original circle parameter. -/
def innerCircleMap (R : ℝ) (u : Real.Angle) : ℝ × ℝ := collarMap R (u, ⟨1, zero_le_one, le_rfl⟩)

theorem isEmbedding_innerCircleMap {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Topology.IsEmbedding (innerCircleMap R) := by
  have hc : Continuous (innerCircleMap R) :=
    (continuous_collarMap hR.le hR2).comp (continuous_id.prodMk continuous_const)
  have hinj : Function.Injective (innerCircleMap R) := fun u w huw =>
    congrArg Prod.fst (injective_collarMap hR hR2 huw)
  exact (hc.isClosedEmbedding hinj).toIsEmbedding

theorem range_innerCircleMap (R : ℝ) : Set.range (innerCircleMap R) = collarMap R '' {p | (p.2 : ℝ) = 1} := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(u, ⟨1, zero_le_one, le_rfl⟩), rfl, rfl⟩
  · rintro ⟨⟨u, ⟨v, hv0, hv1⟩⟩, hv, rfl⟩
    have hv' : v = 1 := hv
    subst hv'
    exact ⟨u, rfl⟩

theorem spanMap_innerCircleMap {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (u : Real.Angle) :
    spanMap (innerCircleMap R u) = tubeChart (u, (R : ℂ) * collarNormal u) := by
  rw [innerCircleMap, spanMap_collarMap hR.le hR2]
  show tubeChart (u, (((1 : ℝ) * R : ℝ) : ℂ) * collarNormal u) = _
  rw [one_mul]

theorem norm_inner_normal {R : ℝ} (hR : 0 < R) (u : Real.Angle) : ‖(R : ℂ) * collarNormal u‖ = R := by
  rw [norm_mul, Complex.norm_real, norm_collarNormal, mul_one, Real.norm_eq_abs, abs_of_pos hR]

/-! ### Root's contract -/

/-- **CL-WHITEHEAD-COLLAR-TRUNCATION in root's form**, for every `0 < R ≤ 2` (the statement of
`CollarTruncationContract R` with its definitions unfolded). -/
theorem collar_truncation_contract (R : ℝ) (hR : 0 < R) (hR2 : R ≤ 2) :
    (spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1} = truncDisk R ∧
    IsCompact ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) ∧
    (spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1} ⊆ spanDomain ∧
    Nonempty (spanDomain ≃ₜ ↥((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1})) ∧
    frontier ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) =
      collarMap R '' {p | (p.2 : ℝ) = 1} ∧
    interior ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) =
      ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) \ collarMap R '' {p | (p.2 : ℝ) = 1} ∧
    Topology.IsEmbedding (innerCircleMap R) ∧ Set.range (innerCircleMap R) = collarMap R '' {p | (p.2 : ℝ) = 1} ∧
    (∀ u : Real.Angle, spanMap (innerCircleMap R u) = tubeChart (u, (R : ℂ) * collarNormal u)) ∧
    (∀ u : Real.Angle, ‖(R : ℂ) * collarNormal u‖ = R) ∧
    ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) ∩ spanMap ⁻¹' spanClosedTube R =
      collarMap R '' {p | (p.2 : ℝ) = 1} ∪ spanHatchLow R ∪ spanHatchHigh R ∧
    IsCompact (spanHatchLow R) ∧ IsCompact (spanHatchHigh R) ∧
    spanHatchLow R ⊆ interior ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) ∧
    spanHatchHigh R ⊆ interior ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1}) ∧
    Disjoint (spanHatchLow R) (spanHatchHigh R) ∧
    Disjoint (spanHatchLow R) (frontier ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1})) ∧
    Disjoint (spanHatchHigh R) (frontier ((spanDomain \ collarSet R) ∪ collarMap R '' {p | (p.2 : ℝ) = 1})) := by
  have hδ := retained_eq_truncDisk hR hR2
  have hE := truncEdge_eq hR hR2
  have hint : interior (truncDisk R) = truncInner R := interior_truncDisk hR.le hR2
  have hfr : frontier (truncDisk R) = truncEdge R := frontier_truncDisk hR.le hR2
  have hdiff : truncDisk R \ truncEdge R = truncInner R := by
    have H := truncHalf_fiber hR2
    rw [truncDisk_eq_fiberRegion hR.le hR2]
    ext p
    constructor
    · rintro ⟨hp, hne⟩
      by_contra hni
      exact hne ((fiberRegion_diff_inner H).subset ⟨hp, hni⟩)
    · intro hp
      exact ⟨fiberInner_subset H hp, fun he => Set.disjoint_left.1 disjoint_fiberInner_fiberEdge hp he⟩
  rw [hδ, ← hE]
  refine ⟨rfl, isCompact_truncDisk hR.le hR2, fun p hp => hp.1, ?_, hfr, ?_, isEmbedding_innerCircleMap hR hR2,
    hE ▸ range_innerCircleMap R, spanMap_innerCircleMap hR hR2, norm_inner_normal hR,
    truncDisk_inter_preimage hR hR2, isCompact_spanHatchLow R, isCompact_spanHatchHigh R, ?_, ?_,
    disjoint_spanHatchLow_spanHatchHigh hR2, ?_, ?_⟩
  · exact nonempty_spanDomain_homeomorph_truncDisk hR.le hR2
  · rw [hint, hdiff]
  · rw [hint]; exact spanHatchLow_subset_truncInner hR2
  · rw [hint]; exact spanHatchHigh_subset_truncInner hR2
  · rw [hfr]; exact (disjoint_truncInner_truncEdge R).mono_left (spanHatchLow_subset_truncInner hR2)
  · rw [hfr]; exact (disjoint_truncInner_truncEdge R).mono_left (spanHatchHigh_subset_truncInner hR2)

end Poincare4D.BingShrinking.Whitehead
