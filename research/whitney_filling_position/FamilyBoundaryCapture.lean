import FamilyPreClearingCapture

/-! A stationary member may contain the Whitney upper arc, whereas extra
obstacles may avoid the entire prescribed boundary. Both actual geometric
contracts produce their own initial compact capture. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyFillingPosition
open Set Filter Metric Topology Function
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization CleanArcRealization
open scoped ContDiff Manifold

/-- A closed obstacle disjoint from the actual boundary image has a genuine
open source collar avoiding it. No interior capture is assumed. -/
theorem exists_boundary_disjoint_capture
    {N : Type*} [TopologicalSpace N] (f : N → FourSpace) (hf : IsClosedMap f)
    (σ : Plane → FourSpace) (hσ : Continuous σ)
    (hdisjoint : Disjoint (σ '' halfBoundary) (range f))
    (d : Plane → FourSpace) (Jd : Set Plane) (hJd : IsOpen Jd)
    (hΓJ : halfBoundary ⊆ Jd) (hagree : EqOn d σ Jd) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ openHalfDisk ∧
      ∀ z ∈ openHalfDisk, d z ∈ range f → z ∈ K := by
  have hclosed : IsClosed (range f) := by
    simpa only [image_univ] using hf univ isClosed_univ
  let B : Set Plane := Jd ∩ σ ⁻¹' (range f)ᶜ
  have hB : IsOpen B := hJd.inter (hclosed.isOpen_compl.preimage hσ)
  have hΓB : halfBoundary ⊆ B := by
    intro z hz
    exact ⟨hΓJ hz, fun hm => disjoint_left.mp hdisjoint ⟨z,hz,rfl⟩ hm⟩
  let K := closedHalfDisk \ B
  have hK : IsCompact K := isCompact_closedHalfDisk.diff hB
  have hKU : K ⊆ openHalfDisk := by
    intro z hz
    by_contra hu
    exact hz.2 (hΓB (closedHalfDisk_diff_openHalfDisk ▸
      (show z ∈ closedHalfDisk \ openHalfDisk from ⟨hz.1,hu⟩)))
  refine ⟨K,hK,hKU,?_⟩
  intro z hz hhit
  refine ⟨openHalfDisk_subset_closedHalfDisk hz,?_⟩
  intro hb
  exact hb.2 ((hagree hb.1) ▸ hhit)

/-- Actual boundary-band members and whole-boundary-disjoint closed obstacles
share one compact initial capture. An arbitrary obstacle is not permitted. -/
theorem exists_family_boundary_capture
    {ι H N : Type*} [Finite ι]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : ι → N → FourSpace) (hf : ∀ i, IsClosedMap (f i))
    {σ : Plane → FourSpace} (hσ : ContDiff ℝ ∞ σ)
    (hkind : ∀ i, Nonempty (PreClearingBandData I (f i) σ) ∨
      Disjoint (σ '' halfBoundary) (range (f i)))
    (d : Plane → FourSpace) (Jd : Set Plane) (hJd : IsOpen Jd)
    (hΓJ : halfBoundary ⊆ Jd) (hagree : EqOn d σ Jd) :
    ∃ K₀ : Set Plane, IsCompact K₀ ∧ K₀ ⊆ openHalfDisk ∧
      ∀ i z, z ∈ openHalfDisk → ∀ u, d z = f i u → z ∈ K₀ := by
  classical
  have hex (i : ι) : ∃ K : Set Plane, IsCompact K ∧ K ⊆ openHalfDisk ∧
      ∀ z ∈ openHalfDisk, d z ∈ range (f i) → z ∈ K := by
    rcases hkind i with hb | hdisjoint
    · rcases hb with ⟨b⟩
      obtain ⟨_,K,_,_,_,hK,hKU,_,hcapture,_⟩ :=
        exists_preclearing_boundary_capture (f i) b.closedMap b.a hσ
          b.smoothχ b.smoothS b.movingClean b.stationaryClean b.cornerMinus b.cornerPlus
          b.target b.formula b.J b.openJ b.intervalJ b.shared b.fullFiber b.diameterAvoid
          d Jd hJd hΓJ hagree
      exact ⟨K,hK,hKU,hcapture⟩
    · exact exists_boundary_disjoint_capture (f i) (hf i) σ hσ.continuous
        hdisjoint d Jd hJd hΓJ hagree
  choose K hK hKU hcapture using hex
  refine ⟨⋃ i, K i, isCompact_iUnion hK, iUnion_subset hKU, ?_⟩
  intro i z hz u he
  exact mem_iUnion.mpr ⟨i, hcapture i z hz ⟨u,he.symm⟩⟩

end Poincare4D.WhitneyFillingPosition
