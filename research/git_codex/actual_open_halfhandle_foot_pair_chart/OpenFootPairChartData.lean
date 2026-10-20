import CompactFootStraightening

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open NativeArcNormalLift ActualWholeHalfhandleAmbientFeet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A genuine open native pair chart around the entire previously chosen foot.
The real time may change; all normal and native interval labels are fixed.
The physical map is the old chart after the TRUE native inverse. -/
structure OpenFootPairChart
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (retained : Set X) (r c : ℝ) where
  coordinates : PartialDiffeomorph arcEndModel arcEndModel ArcEndParameters ArcEndParameters ∞
  chart : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞
  source_old : coordinates.source ⊆ old.source
  chart_eq : chart = coordinates.symm.trans old
  forward_labels : ∀ z, (coordinates z).1.2=z.1.2 ∧ (coordinates z).2=z.2
  inverse_labels : ∀ z ∈ coordinates.target,
    (coordinates.symm z).1.2=z.1.2 ∧ (coordinates.symm z).2=z.2
  whole_foot : ∀ y : FootParameters r,
    footAmbient c y ∈ chart.source ∧ chart (footAmbient c y)=old (footAmbient c y) ∧
      old (footAmbient c y) ∈ chart.target
  retained_iff : ∀ z ∈ chart.source,
    chart z ∈ retained ↔ if c=0 then z.1.1≤0 else 1≤z.1.1

namespace OpenFootPairChart
variable {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A : Set X} {r c : ℝ} (B : OpenFootPairChart old A r c)

/-- The native physical face is preserved setwise by the coordinate change. -/
theorem coordinates_face_iff (z : ArcEndParameters) : (B.coordinates z).2=0 ↔ z.2=0 := by
  rw [(B.forward_labels z).2]

theorem inverse_face_iff (z : ArcEndParameters) (hz : z ∈ B.coordinates.target) :
    (B.coordinates.symm z).2=0 ↔ z.2=0 := by
  rw [(B.inverse_labels z hz).2]

theorem old_foot_subset_target :
    (old '' Set.range (footAmbient c : FootParameters r → ArcEndParameters)) ⊆ B.chart.target := by
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  exact (B.whole_foot y).2.2

end OpenFootPairChart
end Poincare4D.ActualOpenHalfhandleFootPairChart
