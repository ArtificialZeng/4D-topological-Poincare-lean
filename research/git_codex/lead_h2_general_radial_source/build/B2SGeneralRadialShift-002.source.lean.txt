import B2SFiniteSourceShift

noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace Poincare4D.B2S

/-- On a finite set, sufficiently small common translations keep unequal radii unequal. -/
private theorem finite_unequal_radius_margin (S : Set (ℂ × ℂ)) (hS : S.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ zw ∈ S, ‖zw.1‖ ≠ ‖zw.2‖ →
      ∀ b : ℂ, ‖b‖ < ε → ‖zw.1-b‖ ≠ ‖zw.2-b‖ := by
  let T : Set (ℂ × ℂ) := {zw ∈ S | ‖zw.1‖ ≠ ‖zw.2‖}
  let gap (zw : ℂ × ℂ) : ℝ := |‖zw.1‖ - ‖zw.2‖|
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  by_cases hNonempty : T.Nonempty
  · have hContinuous : Continuous gap := (continuous_fst.norm.sub continuous_snd.norm).abs
    obtain ⟨a, ha, hmin⟩ := hT.isCompact.exists_isMinOn hNonempty hContinuous.continuousOn
    have hpos : 0 < gap a := abs_pos.mpr (sub_ne_zero.mpr ha.2)
    refine ⟨gap a / 2, half_pos hpos, ?_⟩
    intro zw hzw hne b hb he
    have hgap : gap a ≤ |‖zw.1‖ - ‖zw.2‖| := hmin ⟨hzw,hne⟩
    have hleft : |‖zw.1 - b‖ - ‖zw.1‖| ≤ ‖b‖ := by
      simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (zw.1-b) zw.1
    have hright : |‖zw.2 - b‖ - ‖zw.2‖| ≤ ‖b‖ := by
      simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (zw.2-b) zw.2
    have h₁ := abs_le.mp hleft
    have h₂ := abs_le.mp hright
    have hupper : |‖zw.1‖ - ‖zw.2‖| ≤ 2*‖b‖ :=
      abs_le.mpr ⟨by linarith [h₁.2,h₂.1], by linarith [h₁.1,h₂.2]⟩
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro zw hzw hne
    exact (hNonempty ⟨zw,hzw,hne⟩).elim

/-- Use the frozen separating-center calculation on the equal-radius pairs. -/
private theorem small_nonzero_center_for_equal_radii (n : ℕ) (p q : Fin n → ℂ)
    (hne : ∀ i, p i ≠ q i) (heq : ∀ i, ‖p i‖ = ‖q i‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℂ, ‖b‖ < ε ∧ b ≠ 0 ∧ ∀ i, ‖p i-b‖ ≠ ‖q i-b‖ := by
  by_cases h : Nonempty (Fin n)
  · obtain ⟨b,hb,hsep⟩ := exists_small_separating_center n p q hne hε
    obtain ⟨i⟩ := h
    refine ⟨b,hb,?_,hsep⟩
    intro hz
    exact hsep i (by simpa only [hz,sub_zero] using heq i)
  · refine ⟨((ε/2 : ℝ) : ℂ),?_,?_,fun i => (h ⟨i⟩).elim⟩
    · simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)] using half_lt_self hε
    · exact_mod_cast (half_pos hε).ne'

/-- One compactly supported source diffeomorphism separates the radii of all
off-diagonal double pairs of the actual map on the closed disk. -/
theorem exists_general_radial_source_shift {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    (D : DiskInput L) (g : ℂ → L)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (hdoubles : {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧
      zw.1 ≠ zw.2 ∧ g zw.1 = g zw.2}.Finite) :
    ∃ (b : ℂ) (ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (K : Set ℂ),
      b ≠ 0 ∧ IsCompact K ∧ K ⊆ ball 0 1 ∧
      (∀ z ∉ K, ψ z = z) ∧ (∀ z : ℂ, ‖ψ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z : Circle, ψ z.val = z.val) ∧
      (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → z ≠ w → g z = g w →
        ψ z = z-b ∧ ψ w = w-b) ∧
      (∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → z ≠ w → g z = g w → ‖ψ z‖ ≠ ‖ψ w‖) := by
  classical
  let S : Set (ℂ × ℂ) := {zw | ‖zw.1‖ < 1 ∧ ‖zw.2‖ < 1 ∧ zw.1 ≠ zw.2 ∧ g zw.1 = g zw.2}
  have hS : S.Finite := hdoubles.subset (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1,h.2.2.2⟩)
  let T : Set (ℂ × ℂ) := {zw ∈ S | ‖zw.1‖ = ‖zw.2‖}
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  let : Fintype S := hS.fintype
  let : Fintype T := hT.fintype
  let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let eT : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let p (i : Fin (Fintype.card S)) := (eS i).val.1
  let q (i : Fin (Fintype.card S)) := (eS i).val.2
  let p₀ (i : Fin (Fintype.card T)) := (eT i).val.1
  let q₀ (i : Fin (Fintype.card T)) := (eT i).val.2
  obtain ⟨δ,hδ,hshift⟩ := finite_source_shift _ p q
    (fun i => (eS i).property.1) (fun i => (eS i).property.2.1)
  obtain ⟨ε,hε,hmargin⟩ := finite_unequal_radius_margin S hS
  obtain ⟨b,hb,hb₀,hsep⟩ := small_nonzero_center_for_equal_radii _ p₀ q₀
    (fun i => (eT i).property.1.2.2.1) (fun i => (eT i).property.2) (lt_min hδ hε)
  obtain ⟨ψ,K,hK,hinside,hfixed,hdisk,hcircle,hpoints⟩ :=
    hshift b (hb.trans_le (min_le_left _ _))
  have htranslate (s : S) : ψ s.val.1 = s.val.1-b ∧ ψ s.val.2 = s.val.2-b := by
    simpa [p,q] using hpoints (eS.symm s)
  have hEqualSep (t : T) : ‖t.val.1-b‖ ≠ ‖t.val.2-b‖ := by
    simpa [p₀,q₀] using hsep (eT.symm t)
  have hborder (z : ℂ) : ‖ψ z‖ = 1 ↔ ‖z‖ = 1 := by
    constructor
    · intro hz
      let z' : Circle := ⟨ψ z,mem_sphere_zero_iff_norm.mpr hz⟩
      have he : ψ z = z := ψ.injective (hcircle z')
      simpa only [he] using hz
    · intro hz
      let z' : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
      have he : ψ z = z := hcircle z'
      simpa only [he] using hz
  refine ⟨b,ψ,K,hb₀,hK,hinside,hfixed,hdisk,hcircle,?_,?_⟩
  · intro z w hz hw hne hg
    exact htranslate ⟨(z,w),hz,hw,hne,hg⟩
  · intro z w hz hw hne hg
    by_cases hzlt : ‖z‖ < 1
    · by_cases hwlt : ‖w‖ < 1
      · have hs : (z,w) ∈ S := ⟨hzlt,hwlt,hne,hg⟩
        obtain ⟨hz',hw'⟩ := htranslate ⟨(z,w),hs⟩
        change ψ z = z-b at hz'
        change ψ w = w-b at hw'
        rw [hz',hw']
        by_cases he : ‖z‖ = ‖w‖
        · exact hEqualSep ⟨(z,w),hs,he⟩
        · exact hmargin (z,w) hs he b (hb.trans_le (min_le_right _ _))
      · have hw1 : ‖w‖ = 1 := le_antisymm hw (le_of_not_gt hwlt)
        intro he
        exact hzlt.ne ((hborder z).mp (he.trans ((hborder w).mpr hw1)))
    · have hz1 : ‖z‖ = 1 := le_antisymm hz (le_of_not_gt hzlt)
      by_cases hwlt : ‖w‖ < 1
      · intro he
        exact hwlt.ne ((hborder w).mp (he.symm.trans ((hborder z).mpr hz1)))
      · have hw1 : ‖w‖ = 1 := le_antisymm hw (le_of_not_gt hwlt)
        let z' : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz1⟩
        let w' : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr hw1⟩
        have hD : D.F z'.val = D.F w'.val := (hboundary z').symm.trans (hg.trans (hboundary w'))
        exact (hne (congrArg Subtype.val (D.boundary_embedding.injective hD))).elim

end Poincare4D.B2S
