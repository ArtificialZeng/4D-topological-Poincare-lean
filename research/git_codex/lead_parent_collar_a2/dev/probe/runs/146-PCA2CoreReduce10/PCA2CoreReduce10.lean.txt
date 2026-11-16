import PCA2CoreOutside10
import PCA2ConeFar10
import PCA2InjFinal

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

theorem core_ne_endpoint (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    {ε₀ : ℝ} (T : PreparedTube sign k ε₀) (N : ℕ) (q r : ℂ × ℂ)
    (hq : ParentCond T q) (hr : ParentCond T r) (hc : CoreCond sign k q)
    (hnc : ¬CoreCond sign k r) (ht : 0 ≤ q.1.re ∧ q.1.re < 1)
    (he : r.1.re = 0 ∨ r.1.re = 1/2) : pieceMap T.coordinates N q ≠ pieceMap T.coordinates N r := by
  rcases he with he | he
  · let r₁ : ℂ × ℂ := (r.1+1,r.2)
    have hr₁ : ParentCond T r₁ := by simpa [ParentCond,r₁,parentSide,SmoothStageLead.seamModel] using hr
    have hnc₁ : ¬CoreCond sign k r₁ := by simpa [CoreCond,r₁] using hnc
    have ht₁ : r₁.1.re ∈ Icc (1/2 : ℝ) 1 := by simp [r₁,he]; norm_num
    intro hh
    apply core_ne_outside_piece hγ T.coordinates N q r₁ hq hr₁ hc hnc₁ ht ht₁
    exact hh.trans (pieceMap_periodic T.coordinates N r).symm
  · exact core_ne_outside_piece hγ T.coordinates N q r hq hr hc hnc ht ⟨by rw [he],by rw [he]; norm_num⟩

theorem strict_cone_ne_outside_value {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q : ℂ × ℂ)
    (hq : ParentCond T q) (hc : ¬CoreCond sign k q) (hs : ConeCond T j q)
    (hpos : 0 < jSide j*(q.1.re-jTau j)) (o : FiniteKinkPorts.Outside n) :
    pieceMap T.coordinates N q ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨hm,hG⟩ := pieceMap_cone_formula T.coordinates N j q hq (parent_noncore_depth T.coordinates q hq hc) hs.1 hs.2
  have hOK := cone_angles_produced T j q hq hs.1 hs.2
  have hB : 0 < (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re :=
    (by norm_num [normalRadius] : (0 : ℝ) < normalRadius).trans hOK.1
  rw [hG]
  apply cdisk_in_ne_lower
  simpa [jDisk,dist_eq_norm,Real.norm_eq_abs,norm_expI,abs_of_pos hB] using
    (cone_base_port T j q hq hs).2 hpos

theorem core_outside_ne_strict_cone {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q r : ℂ × ℂ)
    (hq : ParentCond T q) (hr : ParentCond T r) (hc : CoreCond sign k q)
    (hnc : ¬CoreCond sign k r) (ht : 0 ≤ q.1.re ∧ q.1.re < 1)
    (hout : q.1.re = 0 ∨ 1/2 ≤ q.1.re) (hs : ConeCond T j r)
    (hpos : 0 < jSide j*(r.1.re-jTau j)) : pieceMap T.coordinates N q ≠ pieceMap T.coordinates N r := by
  have hh : ∃ o : FiniteKinkPorts.Outside n, pieceMap T.coordinates N q = FiniteKinkPlumbing.outsideInclusion sign o := by
    rcases hout with hz | hl
    · let q₁ : ℂ × ℂ := (q.1+1,q.2)
      have hq₁ : ParentCond T q₁ := by simpa [ParentCond,q₁,parentSide,SmoothStageLead.seamModel] using hq
      have hc₁ : CoreCond sign k q₁ := by simpa [CoreCond,q₁] using hc
      have ht₁ : q₁.1.re ∈ Icc (1/2 : ℝ) 1 := by simp [q₁,hz]; norm_num
      obtain ⟨o,_,ho⟩ := core_outside_formula T.coordinates N q₁ hq₁ hc₁ ht₁
      exact ⟨o,(pieceMap_periodic T.coordinates N q).symm.trans ho⟩
    · obtain ⟨o,_,ho⟩ := core_outside_formula T.coordinates N q hq hc ⟨hl,ht.2.le⟩
      exact ⟨o,ho⟩
  obtain ⟨o,ho⟩ := hh
  intro he
  exact strict_cone_ne_outside_value T N j r hr hnc hs hpos o (he.symm.trans ho)

/-- The only core/noncore subcase not yet proved here: local-interior core against an
open cone phase at zero depth, beyond the closed normal disk. -/
def CoreConeInteriorCase {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : Prop :=
  ∀ (j : Bool) (q r : ℂ × ℂ), ParentCond T q → ParentCond T r → CoreCond sign k q →
    q.1.re ∈ Ioo (0 : ℝ) (1/2) → r.1.im = 0 → ExplicitFiniteGeneratorTubes.radius sign k < ‖r.2‖ →
    0 < jSide j*(r.1.re-jTau j) → jSide j*(r.1.re-jTau j) < T.coordinates.η →
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N r

theorem coreOther_of_interior (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    {ε₀ : ℝ} (T : PreparedTube sign k ε₀) (N : ℕ) (hI : CoreConeInteriorCase T N) : CoreOtherCase T N := by
  apply coreOther_of_zero_annulus T N
  intro q r hq hr ht ht' hc hzero hann hnl
  have hnc : ¬CoreCond sign k r := fun h => (not_le.mpr hann) h.2
  by_cases hout : 1/2 ≤ r.1.re
  · exact core_ne_outside_piece hγ T.coordinates N q r hq hr hc hnc ht ⟨hout,ht'.2.le⟩
  by_cases hz : r.1.re = 0
  · exact core_ne_endpoint hγ T N q r hq hr hc hnc ht (Or.inl hz)
  have hrpos : 0 < r.1.re := lt_of_le_of_ne ht'.1 (Ne.symm hz)
  have hhalf : r.1.re < 1/2 := lt_of_not_ge hout
  have hs : ∃ j : Bool, 0 < jSide j*(r.1.re-jTau j) ∧ jSide j*(r.1.re-jTau j) < T.coordinates.η := by
    by_cases hl : r.1.re < T.coordinates.η
    · exact ⟨false,by simpa [jSide,jTau] using hrpos,by simpa [jSide,jTau] using hl⟩
    · refine ⟨true,?_,?_⟩
      · simp only [jSide,jTau,ite_true,neg_one_mul]; linarith
      · have hh : 1/2-T.coordinates.η < r.1.re := lt_of_not_ge (fun hu => hnl ⟨le_of_not_gt hl,hu⟩)
        simp only [jSide,jTau,ite_true,neg_one_mul]; linarith
  obtain ⟨j,hpos,hsmall⟩ := hs
  by_cases hqo : q.1.re = 0 ∨ 1/2 ≤ q.1.re
  · exact core_outside_ne_strict_cone T N j q r hq hr hc hnc ht hqo ⟨hpos.le,hsmall⟩ hpos
  · have hql : q.1.re ∈ Ioo (0 : ℝ) (1/2) := by
      push Not at hqo
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hqo.1),hqo.2⟩
    exact hI j q r hq hr hc hql hzero hann hpos hsmall

end Poincare4D.ParentCollarLead.PCA2
