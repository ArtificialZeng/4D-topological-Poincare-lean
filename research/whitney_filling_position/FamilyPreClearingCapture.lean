import PreClearingBoundaryCapture

/-! Finite families of actual boundary bands give a common initial compact
capture. Every per-member assumption is original boundary-band geometry;
no capture or cleaned-interior conclusion is included among the inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.WhitneyFillingPosition
open Set Filter Metric Topology Function
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Exactly the per-surface raw inputs of the actual boundary-band capture
construction. The moving boundary map is shared by the family. -/
structure PreClearingBandData
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (I : ModelWithCorners ℝ Plane H) (f : N → FourSpace) (σ : Plane → FourSpace) where
  closedMap : IsClosedMap f
  a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞
  χ : Plane → FourSpace
  S : Plane → FourSpace
  smoothχ : ContDiff ℝ ∞ χ
  smoothS : ContDiff ℝ ∞ S
  movingClean : ∀ t∈Icc (-1 : ℝ) 1, LinearIndependent ℝ (boundaryColumns σ χ t)
  stationaryClean : ∀ t∈Icc (-1 : ℝ) 1,
    LinearIndependent ℝ (boundaryColumns (σ ∘ UpperArc.radial) S t)
  cornerMinus : 0 < volumeCovector (boundaryColumns σ χ (-1))
    (fderiv ℝ S (-1 : Plane) Complex.I)
  cornerPlus : 0 < volumeCovector (boundaryColumns σ χ 1)
    (fderiv ℝ S (1 : Plane) Complex.I)
  target : ∀ t∈Icc (-1 : ℝ) 1, (t : Plane)∈a.target
  formula : ∀ u∈a.target, S u = f (a.symm u)
  J : Set ℝ
  openJ : IsOpen J
  intervalJ : Icc (-1 : ℝ) 1 ⊆ J
  shared : ∀ t∈J, S (t : Plane) = σ (UpperArc.circle t)
  fullFiber : ∀ t∈Icc (-1 : ℝ) 1, ∀ x : N,
    f x = σ (UpperArc.circle t) → x∈a.source ∧ a x = (t : Plane)
  diameterAvoid : ∀ t∈Ioo (-1 : ℝ) 1, σ (t : Plane)∉range f

/-- A finite union of the compact cores actually constructed from the raw
boundary bands captures every original interior hit of every family member.
This also covers an empty family and does not require boundary injectivity. -/
theorem exists_family_preclearing_capture
    {ι H N : Type*} [Finite ι]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : ι → N → FourSpace) {σ : Plane → FourSpace} (hσ : ContDiff ℝ ∞ σ)
    (data : ∀ i, PreClearingBandData I (f i) σ)
    (d : Plane → FourSpace) (Jd : Set Plane) (hJd : IsOpen Jd)
    (hΓJ : halfBoundary ⊆ Jd) (hagree : EqOn d σ Jd) :
    ∃ K₀ : Set Plane, IsCompact K₀ ∧ K₀ ⊆ openHalfDisk ∧
      ∀ i z, z ∈ openHalfDisk → ∀ u, d z = f i u → z ∈ K₀ := by
  classical
  have hex (i : ι) : ∃ K : Set Plane, IsCompact K ∧ K ⊆ openHalfDisk ∧
      ∀ z ∈ openHalfDisk, d z ∈ range (f i) → z ∈ K := by
    let b := data i
    obtain ⟨_,K,_,_,_,hK,hKU,_,hcapture,_⟩ :=
      exists_preclearing_boundary_capture (f i) b.closedMap b.a hσ
        b.smoothχ b.smoothS b.movingClean b.stationaryClean b.cornerMinus b.cornerPlus
        b.target b.formula b.J b.openJ b.intervalJ b.shared b.fullFiber b.diameterAvoid
        d Jd hJd hΓJ hagree
    exact ⟨K,hK,hKU,hcapture⟩
  choose K hK hKU hcapture using hex
  refine ⟨⋃ i, K i, isCompact_iUnion hK, iUnion_subset hKU, ?_⟩
  intro i z hz u he
  exact mem_iUnion.mpr ⟨i, hcapture i z hz ⟨u,he.symm⟩⟩

end Poincare4D.WhitneyFillingPosition
