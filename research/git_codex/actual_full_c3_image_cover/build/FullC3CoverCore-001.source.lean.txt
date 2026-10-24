import FullC3CoverTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualFullC3ImageCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- Compact angular parameter chooses ONE positive time width and ONE finite family.
The original circle lift and original truncC3Map are retained exactly. -/
theorem uniform_zero_cover (hzero : zeroAngleCoverInput)
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ (t : I), (t : ℝ) ≤ η → ∀ ht : (t : ℝ) ≤ t₁, ∀ y,
          truncC3Map T w (Sum.inr ⟨(t, y), ht⟩) ∈ ⋃ i, e i '' K i := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  classical
  choose r hr n e K he hK hc using fun a : Icc (0 : ℝ) 1 => hzero T hT w a.1 a.2
  let U : Icc (0 : ℝ) 1 → Set ℝ := fun a => {τ | |τ-a.1| < r a}
  have ho (a : Icc (0 : ℝ) 1) : IsOpen (U a) :=
    isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
  have hU : Icc (0 : ℝ) 1 ⊆ ⋃ a, U a := by
    intro τ hτ
    exact mem_iUnion.mpr ⟨⟨τ, hτ⟩, by change |τ-τ| < r ⟨τ,hτ⟩; simpa using hr ⟨τ,hτ⟩⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U ho hU
  obtain ⟨η, hη, hη1, hηr⟩ :=
    ActualChildBoundaryPieceCover.finite_width s r (fun a _ => hr a)
  let J := Σ a : s, Fin (n a.1)
  let E := Fintype.equivFin J
  let e₀ : J → ℂ → ieSet T (T.children 1 w).1 := fun j => e j.1.1 j.2
  let K₀ : J → Set ℂ := fun j => K j.1.1 j.2
  refine ⟨η, hη, hη1, Fintype.card J, (fun i => e₀ (E.symm i)),
    (fun i => K₀ (E.symm i)), (fun i => he _ _), (fun i => hK _ _), ?_⟩
  intro t htη ht y
  let x : loopCircle := FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w) y
  let τ : ℝ := (AddCircle.equivIco 1 0 x : ℝ)
  have hτ : τ ∈ Ico (0 : ℝ) 1 := by simpa [τ] using (AddCircle.equivIco 1 0 x).2
  have hco : (τ : loopCircle) = x := (AddCircle.equivIco 1 0).symm_apply_apply x
  have hback : (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle) = y := by
    rw [hco]; exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm_apply_apply y
  obtain ⟨a, has, hτa⟩ := mem_iUnion₂.mp (hs ⟨hτ.1, hτ.2.le⟩)
  have hca := hc a t (le_trans htη (hηr a has)) τ (le_of_lt hτa) ht
  rw [hback] at hca
  obtain ⟨i, hi⟩ := mem_iUnion.mp hca
  refine mem_iUnion.mpr ⟨E ⟨⟨a,has⟩,i⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply, e₀, K₀] using hi

/-- Conditional compactness assembly. The two displayed geometric inputs must
still be proved separately; no claim that the full target has been discharged. -/
theorem fullC3ImageCover_of_inputs (hzero : zeroAngleCoverInput)
    (hpositive : ActualPositiveTimeCylinderCover.positiveTimeCylinderCoverTarget) :
    fullC3ImageCoverTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  classical
  obtain ⟨η, hη, _hη1, nZ, eZ, KZ, heZ, hKZ, hZ⟩ := uniform_zero_cover hzero T hT w
  obtain ⟨nP, eP, KP, heP, hKP, hP⟩ := hpositive T w η hη
  obtain ⟨nC, eC, KC, heC, hKC, hC⟩ :=
    ActualWholeChildImageCover.wholeChildImageCover_range T hT w
  let J := Fin nC ⊕ (Fin nZ ⊕ Fin nP)
  let e₀ : J → ℂ → ieSet T (T.children 1 w).1 := Sum.elim eC (Sum.elim eZ eP)
  let K₀ : J → Set ℂ := Sum.elim KC (Sum.elim KZ KP)
  have he₀ (j : J) : ContMDiff IPlane JFour ∞ (e₀ j) := by
    rcases j with i | (i | i)
    · exact heC i
    · exact heZ i
    · exact heP i
  have hK₀ (j : J) : IsCompact (K₀ j) := by
    rcases j with i | (i | i)
    · exact hKC i
    · exact hKZ i
    · exact hKP i
  have hcover : range (truncC3Map T w) ⊆ ⋃ j, e₀ j '' K₀ j := by
    rintro z ⟨p, rfl⟩
    rcases p with p | ⟨⟨t,y⟩,ht⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hC ⟨p,rfl⟩)
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · by_cases h : (t : ℝ) ≤ η
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (hZ t h ht y)
        exact mem_iUnion.mpr ⟨Sum.inr (Sum.inl i), hi⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (hP t (le_of_lt (lt_of_not_ge h)) ht y)
        exact mem_iUnion.mpr ⟨Sum.inr (Sum.inr i), hi⟩
  let E := Fintype.equivFin J
  refine ⟨Fintype.card J, (fun i => e₀ (E.symm i)), (fun i => K₀ (E.symm i)),
    (fun i => he₀ (E.symm i)), (fun i => hK₀ (E.symm i)), ?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hz)
  exact mem_iUnion.mpr ⟨E j, by simpa only [Equiv.symm_apply_apply] using hj⟩
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.uniform_zero_cover
#print axioms Poincare4D.ActualFullC3ImageCover.fullC3ImageCover_of_inputs
