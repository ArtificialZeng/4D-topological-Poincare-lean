import GPLOriginalInwardTorusStrip

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def boundedOffset (β : S1) (q : (ℝ × ℝ) × S1) : ℂ × ℂ :=
  ((1 + max q.1.1 (-1/2))⁻¹ • (q.2 : ℂ), (compressionPhase β q.1.2 : ℂ))

private theorem boundedOffset_continuous (β : S1) : Continuous (boundedOffset β) := by
  have hr : Continuous (fun q : (ℝ × ℝ) × S1 => 1 + max q.1.1 (-1/2)) :=
    continuous_const.add ((continuous_fst.comp continuous_fst).max continuous_const)
  have hne (q : (ℝ × ℝ) × S1) : 1 + max q.1.1 (-1/2) ≠ 0 := by
    have h := le_max_right q.1.1 (-1/2)
    linarith
  exact ((hr.inv₀ hne).smul (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_subtype_val.comp ((compressionPhase_continuous β).comp
      (continuous_snd.comp continuous_fst)))

/-- The actual rim is compact, so an open extension containing it
admits a single positive two-sided offset bound. -/
theorem row3Tube_offset_source {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph (ℂ × ℂ) X) (β : S1)
    (hrim : ∀ u : S1, ((u : ℂ), (β : ℂ)) ∈ c.source) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 7 ∧
      ∀ (u : S1) (r α : ℝ), |r| ≤ δ → |α| ≤ δ →
        ((1 + r)⁻¹ • (u : ℂ), (compressionPhase β α : ℂ)) ∈ c.source := by
  let V := boundedOffset β ⁻¹' c.source
  have hV : IsOpen V := c.open_source.preimage (boundedOffset_continuous β)
  have hK : IsCompact (univ : Set S1) := isCompact_univ
  have hW : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ (univ : Set S1) ⊆ V := by
    rintro ⟨p,u⟩ ⟨hp,_⟩
    rcases mem_singleton_iff.mp hp with rfl
    change ((1 + max (0 : ℝ) (-1/2))⁻¹ • (u : ℂ), (compressionPhase β 0 : ℂ)) ∈ c.source
    rw [max_eq_left (by norm_num), add_zero, inv_one, one_smul, compressionPhase_zero]
    exact hrim u
  obtain ⟨U, W, hU, _, h0, hWU, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV hW
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU (0,0) (h0 (mem_singleton _))
  let δ := min (ε / 2) (1 / 7)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδb : δ ≤ 1 / 7 := min_le_right _ _
  have hdε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨δ, hδ, hδb, ?_⟩
  intro u r α hr ha
  have hb : (r,α) ∈ ball ((0,0) : ℝ × ℝ) ε := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
    exact ⟨hr.trans_lt hdε, ha.trans_lt hdε⟩
  have hm := hUW ⟨hsub hb,hWU (mem_univ u)⟩
  change ((1 + max r (-1/2))⁻¹ • (u : ℂ), (compressionPhase β α : ℂ)) ∈ c.source at hm
  rwa [max_eq_left (by linarith [(abs_le.mp hr).1] : (-1 : ℝ) / 2 ≤ r)] at hm

end Poincare4D.Thm51Rows34
