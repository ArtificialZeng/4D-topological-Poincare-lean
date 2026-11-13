import PCTSOffTubesChosen

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)

/-- Every point of the original tube is the exact trace of a closed-core source point.
The source count N may differ from the count used to parameterize the attach map. -/
theorem tube_core_preimage {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    ∃ q : ℂ × ℂ, q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∧
      q.1.im = 0 ∧ q.2 = p.2 ∧ pieceMap C N q = ExplicitFiniteGeneratorTubes.tube sign k p := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep p.1
  change (t : loopCircle) = p.1 at ht
  let q : ℂ × ℂ := ((t : ℂ), p.2)
  have hw : ‖(p.2 : ℂ)‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k :=
    mem_closedBall_zero_iff.mp p.2.2
  have hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε := by
    refine ⟨⟨?_, ?_, Or.inl (by simp [q])⟩, by simp [q]⟩
    · simpa [q] using C.ε_pos
    · change ‖(p.2 : ℂ)‖ < ExplicitFiniteGeneratorTubes.radius sign k + C.ε
      linarith [C.ε_pos]
  obtain ⟨a, ha, hn, he⟩ := pieceMap_trace C N q hq (by simp [q]) hw
  refine ⟨q, hq, by simp [q], rfl, he.trans ?_⟩
  change ExplicitFiniteGeneratorTubes.tube sign k
    (FiniteOuterCoordinates.torusCoordinates N _ _ a) = _
  apply congrArg (ExplicitFiniteGeneratorTubes.tube sign k)
  apply Prod.ext
  · change FiniteOuterCoordinates.circleCoordinate N a.1 = p.1
    rw [ha, Homeomorph.apply_symm_apply]
    exact ht
  · apply Subtype.ext
    change (BoundaryTubeMarking.diskScale normalRadius (ExplicitFiniteGeneratorTubes.radius sign k)
      (by norm_num) (ExplicitFiniteGeneratorTubes.radius_pos sign k) a.2 : ℂ) = (p.2 : ℂ)
    rw [BoundaryTubeMarking.diskScale_coe, hn]
    change (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) •
      ((normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • (p.2 : ℂ)) = _
    rw [smul_smul]
    have hs : ExplicitFiniteGeneratorTubes.radius sign k / normalRadius *
        (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) = 1 := by
      field_simp [ExplicitFiniteGeneratorTubes.radius_pos sign k |>.ne', normalRadius]
    rw [hs, one_smul]

end PCTS

/-- Annular exclusion reduces to the same actual fundamental injectivity predicate
already required by A2. No independent tube-separation assumption remains. -/
theorem offTubesAnnulusProduced_of_inj (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ) : PCA2.OffTubesAnnulusProduced hJ := by
  intro n sign k N ε₀ hε₀ q hq hz hζ count k' a he
  have hk := PCTS.produced_attach_label hJ sign k N ε₀ hε₀ q hq count k' a he
  subst k'
  let p := FiniteOuterCoordinates.torusCoordinates (count k)
    (ExplicitFiniteGeneratorTubes.radius sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k) a
  obtain ⟨q', hq', hz', hw, he'⟩ :=
    PCTS.tube_core_preimage (PCA2.chosenTube hJ sign k ε₀ hε₀).coordinates N p
  have hm : PCA2.producedMap hJ sign k N ε₀ hε₀ q = PCA2.producedMap hJ sign k N ε₀ hε₀ q' :=
    he.trans he'.symm
  have hcoord := (PCA2.inj_of_fundamental hJ hI sign k N ε₀ hε₀ q q' hq hq' hm).1
  have hle : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k := by
    rw [← hcoord, hw]
    exact mem_closedBall_zero_iff.mp p.2.2
  exact (not_le_of_gt hζ) hle

end Poincare4D.ParentCollarLead
