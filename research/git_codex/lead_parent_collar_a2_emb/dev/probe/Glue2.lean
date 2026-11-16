import PCEPeriodic

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCE
open PCA2 ThreeStageSmoothAtlas

theorem continuousOn_pieceMap_cone {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) :
    ContinuousOn (pieceMap T.coordinates N) (closedCone T.coordinates j) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun q : closedCone T.coordinates j => pieceMap T.coordinates N q) = conePoint T j :=
    funext (pieceMap_eq_conePoint T N j)
  change Continuous (fun q : closedCone T.coordinates j => pieceMap T.coordinates N q)
  rw [he]
  exact continuous_conePoint T j

theorem continuousOn_pieceMap_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) : ContinuousOn (pieceMap C N) (closedLocal C) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun q : closedLocal C => pieceMap C N q) = localFormula C := funext (pieceMap_eq_localFormula C N)
  change Continuous (fun q : closedLocal C => pieceMap C N q)
  rw [he]
  exact continuous_localFormula C

theorem continuousOn_pieceMap_outside {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) : ContinuousOn (pieceMap C N) (closedOutside C) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun q : closedOutside C => pieceMap C N q) = outsideFormula C := funext (pieceMap_eq_outsideFormula C N)
  change Continuous (fun q : closedOutside C => pieceMap C N q)
  rw [he]
  exact continuous_outsideFormula C

/-- Four relatively closed phase pieces cover the fundamental interval, retaining the full core.
The finite gluing lemma is ContinuousOn.union_of_isClosed. -/
theorem continuousOn_fundamental {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) :
    ContinuousOn (fun q : ParentDomain T.coordinates => pieceMap T.coordinates N q)
      (phaseBand T.coordinates 0 1) := by
  let C := T.coordinates
  let f : ParentDomain C → FiniteKinkPlumbing.Space sign := fun q => pieceMap C N q
  have h0 : ContinuousOn f (phaseBand C 0 C.η) :=
    (continuousOn_pieceMap_cone T N false).comp continuous_subtype_val.continuousOn (fun q hq =>
      ⟨q.property,by simpa [jSide,jTau,phaseBand] using hq⟩)
  have h1 : ContinuousOn f (phaseBand C C.η (1/2-C.η)) :=
    (continuousOn_pieceMap_local C N).comp continuous_subtype_val.continuousOn (fun q hq => ⟨q.property,hq⟩)
  have h2 : ContinuousOn f (phaseBand C (1/2-C.η) (1/2)) := by
    apply (continuousOn_pieceMap_cone T N true).comp continuous_subtype_val.continuousOn
    intro q hq
    refine ⟨q.property,?_⟩
    simp only [jSide,jTau,↓reduceIte,neg_one_mul]
    exact ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have h3 : ContinuousOn f (phaseBand C (1/2) 1) :=
    (continuousOn_pieceMap_outside C N).comp continuous_subtype_val.continuousOn (fun q hq => ⟨q.property,hq⟩)
  have h01 := h0.union_of_isClosed h1 (isClosed_phaseBand C _ _) (isClosed_phaseBand C _ _)
  have h012 := h01.union_of_isClosed h2
    ((isClosed_phaseBand C _ _).union (isClosed_phaseBand C _ _)) (isClosed_phaseBand C _ _)
  have hall := h012.union_of_isClosed h3
    (((isClosed_phaseBand C _ _).union (isClosed_phaseBand C _ _)).union (isClosed_phaseBand C _ _))
    (isClosed_phaseBand C _ _)
  have hcover : ((phaseBand C 0 C.η ∪ phaseBand C C.η (1/2-C.η)) ∪
      phaseBand C (1/2-C.η) (1/2)) ∪ phaseBand C (1/2) 1 = phaseBand C 0 1 := by
    ext q
    have hη := C.η_pos
    have hsmall := C.η_small
    constructor
    · rintro (((h | h) | h) | h) <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · intro h
      by_cases h0 : q.val.1.re ≤ C.η
      · exact Or.inl (Or.inl (Or.inl ⟨h.1,h0⟩))
      · by_cases h1 : q.val.1.re ≤ 1/2-C.η
        · exact Or.inl (Or.inl (Or.inr ⟨(lt_of_not_ge h0).le,h1⟩))
        · by_cases h2 : q.val.1.re ≤ 1/2
          · exact Or.inl (Or.inr ⟨(lt_of_not_ge h1).le,h2⟩)
          · exact Or.inr ⟨(lt_of_not_ge h2).le,h.2⟩
  rwa [hcover] at hall

/-- Whole-parent continuity of every actually produced map. -/
theorem continuousProduced_holds (hJ : junctionSmallTarget) : ContinuousProduced hJ := by
  intro n sign k N ε₀ hε₀
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_parent_of_band _ N (continuousOn_fundamental (chosenTube hJ sign k ε₀ hε₀) N)

/-- The requested embedding theorem, with exactly the junction and injectivity inputs. -/
theorem embProduced_of_inj (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ) : EmbProduced hJ :=
  embProduced_of_inj_of_continuous hJ hI (continuousProduced_holds hJ)

end Poincare4D.ParentCollarLead.PCE
