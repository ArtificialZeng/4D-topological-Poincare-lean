import H1I3MarkedAnnulusFromLocalStrips

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

def LocalMarkedStrip.narrow {width v : ℝ} (B : LocalMarkedStrip E K width)
    (hv : 0 < v) (h : v ≤ width) : LocalMarkedStrip E K v := by
  have hs : B.angles ×ˢ Icc 0 v ⊆ B.angles ×ˢ Icc 0 width :=
    fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans h⟩
  have hu : UniqueMDiffOn radialModel (B.angles ×ˢ Icc 0 v) :=
    B.angles_open.uniqueMDiffOn.prod (uniqueDiffOn_Icc hv).uniqueMDiffOn
  refine ⟨B.angles,B.angles_open,B.read,B.boundary,B.smooth.mono hs,?_,B.inj.mono hs,?_,?_⟩
  · intro z hz
    rw [((B.smooth z (hs hz)).mdifferentiableWithinAt (by simp)).mfderivWithin_mono (hu z hz) hs]
    exact B.rank z (hs hz)
  · intro z hz hpositive
    exact B.interior z (hs hz) hpositive
  · intro z hz hside
    obtain ⟨a,ha,hd⟩ := B.inward z hz hside
    exact ⟨a,ha,hd.mono (Icc_subset_Icc_right h)⟩

private theorem positive_common_width {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) : ∃ v > 0, ∀ i ∈ I, v ≤ w i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨v,hv,h⟩ := ih
    refine ⟨min (w i) v,lt_min (hw i) hv,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h j hj)

/-- A compatible covering may have varying widths, for example the original
two signed tip boxes. Compactness extracts a finite subcover with one positive width. -/
theorem original_annulus_of_variable_local_strips
    {ι : Type*} (width : ι → ℝ) (hw : ∀ i, 0 < width i) (B : ∀ i, LocalMarkedStrip E K (width i))
    (cover : ∀ z : Circle, ∃ i, z ∈ (B i).angles)
    (overlap : ∀ i j (z : Circle × ℝ), z.1 ∈ (B i).angles → z.1 ∈ (B j).angles →
      z.2 ∈ Icc 0 (min (width i) (width j)) → (B i).read z = (B j).read z) :
    Nonempty (OriginalMarkedAnnulus E K) := by
  have hc : (univ : Set Circle) ⊆ ⋃ i, (B i).angles :=
    fun z _ => mem_iUnion.mpr (cover z)
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun i => (B i).angles)
    (fun i => (B i).angles_open) hc
  obtain ⟨v,hv,hvw⟩ := positive_common_width I width hw
  let B' (i : I) := (B i.val).narrow hv (hvw i.val i.property)
  have hc' (z : Circle) : ∃ i : I, z ∈ (B' i).angles := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI (mem_univ z))
    obtain ⟨hih,hz⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,hih⟩,hz⟩
  have ho' (i j : I) (z : Circle × ℝ) (hi : z.1 ∈ (B' i).angles)
      (hj : z.1 ∈ (B' j).angles) (hz : z.2 ∈ Icc 0 v) : (B' i).read z = (B' j).read z :=
    overlap i j z hi hj ⟨hz.1,le_min (hz.2.trans (hvw i i.property)) (hz.2.trans (hvw j j.property))⟩
  obtain ⟨M,_,_⟩ := original_annulus_of_matched_local_strips E K hv B' hc' ho'
  exact ⟨M⟩

end Poincare4D.H1.Handle.I3AttachingAnnulus
