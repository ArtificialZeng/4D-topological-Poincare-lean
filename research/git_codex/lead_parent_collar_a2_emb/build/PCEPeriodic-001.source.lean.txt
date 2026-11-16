import PCEAgree

noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace Poincare4D.ParentCollarLead.PCE
open PCA2 ThreeStageSmoothAtlas

/-- Subtract an integer from the lifted phase. -/
def phaseShift (m : ℤ) (q : ℂ × ℂ) : ℂ × ℂ := (q.1-(m : ℂ),q.2)
theorem phaseReduce_shift (m : ℤ) (q : ℂ × ℂ) : phaseReduce (phaseShift m q) = phaseReduce q := by
  simp [phaseReduce,phaseShift,Int.fract_sub_intCast]
theorem pieceMap_shift {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (m : ℤ) (q : ℂ × ℂ) :
    pieceMap C N (phaseShift m q) = pieceMap C N q := by
  rw [← pieceMap_phaseReduce C N (phaseShift m q),phaseReduce_shift,pieceMap_phaseReduce]

/-- The two pinned endpoint formulas have the same value on the periodic seam. -/
theorem seam_formula_agreement {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : closedOutside T.coordinates)
    (hphase : q.val.1.re = 1) :
    ∃ q₀ : closedCone T.coordinates false,
      q₀.val = phaseShift 1 q ∧ outsideFormula T.coordinates q = conePoint T false q₀ := by
  have hparent : phaseShift 1 q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε := by
    simpa [phaseShift,parentSide,SmoothStageLead.seamModel] using q.property.1
  have hzero : (phaseShift 1 q).1.re = 0 := by simp [phaseShift,hphase]
  let q₀ : closedCone T.coordinates false := ⟨phaseShift 1 q,hparent,by
    simp [jSide,jTau,hzero,T.coordinates.η_pos.le]⟩
  refine ⟨q₀,rfl,?_⟩
  exact (pieceMap_eq_outsideFormula T.coordinates N q).symm.trans
    ((pieceMap_shift T.coordinates N 1 q).symm.trans (pieceMap_eq_conePoint T N false q₀))

abbrev ParentDomain {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k) :=
  parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε
def phaseBand {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k) (a b : ℝ) : Set (ParentDomain C) :=
  {q | a ≤ q.val.1.re ∧ q.val.1.re ≤ b}
theorem isClosed_phaseBand {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (a b : ℝ) : IsClosed (phaseBand C a b) := by
  have hc : Continuous (fun q : ParentDomain C => q.val.1.re) := by fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

def shiftParent {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k)
    (m : ℤ) (q : ParentDomain C) : ParentDomain C := ⟨phaseShift m q,by
      simpa [phaseShift,parentSide,SmoothStageLead.seamModel] using q.property⟩
theorem continuous_shiftParent {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (m : ℤ) : Continuous (shiftParent C m) := by
  apply Continuous.subtype_mk
  dsimp only [phaseShift]
  fun_prop

theorem continuousOn_shifted_band {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ)
    (hf : ContinuousOn (fun q : ParentDomain C => pieceMap C N q) (phaseBand C 0 1)) (m : ℤ) :
    ContinuousOn (fun q : ParentDomain C => pieceMap C N q) (phaseBand C m (m+1)) := by
  have hm : MapsTo (shiftParent C m) (phaseBand C m (m+1)) (phaseBand C 0 1) := by
    intro q hq
    change 0 ≤ (phaseShift m q).1.re ∧ (phaseShift m q).1.re ≤ 1
    simp only [phaseShift,Complex.sub_re,Complex.intCast_re]
    exact ⟨sub_nonneg.mpr hq.1,by linarith [hq.2]⟩
  have hc := hf.comp (continuous_shiftParent C m).continuousOn hm
  exact hc.congr (fun q _ => (pieceMap_shift C N m q).symm)

/-- Two adjacent translated closed strips remove the discontinuity of phaseReduce. -/
theorem continuous_parent_of_band {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ)
    (hf : ContinuousOn (fun q : ParentDomain C => pieceMap C N q) (phaseBand C 0 1)) :
    Continuous (fun q : ParentDomain C => pieceMap C N q) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let m : ℤ := ⌊q.val.1.re⌋
  have hlo : (m : ℝ) ≤ q.val.1.re := Int.floor_le _
  have hhi : q.val.1.re < (m : ℝ)+1 := Int.lt_floor_add_one _
  have hc₀ := continuousOn_shifted_band C N hf (m-1)
  have hc₁ := continuousOn_shifted_band C N hf m
  have hc := hc₀.union_of_isClosed hc₁ (isClosed_phaseBand C _ _) (isClosed_phaseBand C _ _)
  have hq : q ∈ phaseBand C (m : ℝ) (m+1) := ⟨hlo,hhi.le⟩
  have hcoord : Continuous (fun r : ParentDomain C => r.val.1.re) := by fun_prop
  let W : Set (ParentDomain C) := {r | (m : ℝ)-1 < r.val.1.re ∧ r.val.1.re < (m : ℝ)+1}
  have hW : IsOpen W := (isOpen_lt continuous_const hcoord).inter (isOpen_lt hcoord continuous_const)
  have hqin : q ∈ W := ⟨by linarith,hhi⟩
  have hsub : W ⊆ phaseBand C (↑(m-1)) (↑(m-1)+1) ∪ phaseBand C (m : ℝ) (m+1) := by
    intro r hr
    rcases le_total r.val.1.re (m : ℝ) with h | h
    · left
      change (↑(m-1) : ℝ) ≤ r.val.1.re ∧ r.val.1.re ≤ ↑(m-1)+1
      simp only [Int.cast_sub,Int.cast_one]
      exact ⟨hr.1.le,by linarith⟩
    · exact Or.inr ⟨h,hr.2.le⟩
  exact (hc q (Or.inr hq)).continuousAt (Filter.mem_of_superset (hW.mem_nhds hqin) hsub)

end Poincare4D.ParentCollarLead.PCE
