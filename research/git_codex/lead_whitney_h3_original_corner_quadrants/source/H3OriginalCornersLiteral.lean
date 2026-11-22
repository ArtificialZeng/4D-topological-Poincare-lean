import H3CornerNeighborhood

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalCorner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

theorem ActualCorner.selected_sheets (C : BPairCertificate B first second χd χa ud vd ua va)
    {r : Bool} {G : ActualGerms C r} (M : ActualCorner C r G) :
    letI := (T.Nsmooth i 7).charts
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ M.model.radius ∧ ε ≤ 1 ∧
      ∀ z ∈ ball (0 : ℂ) ε, ∀ w ∈ ball (0 : ℂ) ε,
        (M.model.chart (z, w) ∈ range (B.d k) ↔ w = 0) ∧
        (M.model.chart (z, w) ∈ range (B.a j) ↔ z = 0) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  exact M.model.selectedSheetGerm (original_descending_embedding B k).isEmbedding
    (original_ascending_embedding B j).isEmbedding M.descSource.chart M.ascSource.chart
    M.descSource.origin M.ascSource.origin
    (fun z => congrArg (B.d k) (M.descSource.formula z).symm)
    (fun z => congrArg (B.a j) (M.ascSource.formula z).symm)

/-- Literal two-corner consumer. At the first corner the parameters on the
actual arcs are `s, 1-t`; at the second they are `1-s, t`. -/
theorem original_corners_literal (C : BPairCertificate B first second χd χa ud vd ua va)
    (G₀ : ActualGerms C false) (G₁ : ActualGerms C true) :
    letI := (T.Nsmooth i 7).charts
    IsClosedEmbedding (physicalCircle C.pair) ∧
    ∃ (M₀ : ActualCorner C false G₀) (M₁ : ActualCorner C true G₁),
      (∀ s : unitInterval, s.val < M₀.model.radius →
        M₀.model.chart ((s.val : ℂ), 0) = B.d k (C.descending.arc s)) ∧
      (∀ t : unitInterval, t.val < M₀.model.radius →
        M₀.model.chart (0, (t.val : ℂ)) = B.a j (C.ascending.arc (unitInterval.symm t))) ∧
      (∀ s : unitInterval, s.val < M₁.model.radius →
        M₁.model.chart ((s.val : ℂ), 0) = B.d k (C.descending.arc (unitInterval.symm s))) ∧
      (∀ t : unitInterval, t.val < M₁.model.radius →
        M₁.model.chart (0, (t.val : ℂ)) = B.a j (C.ascending.arc t)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨M₀, M₁⟩ := actualCornerTarget_holds C G₀ G₁
  refine ⟨C.circle.embedded, M₀, M₁, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hm : (s.val : ℂ) ∈ ball 0 M₀.model.radius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg s.property.1] using hs
    rw [M₀.model.desc_axis _ hm]
    exact congrArg (B.d k) (nativeRead_axis C.descending false s)
  · intro t ht
    have hm : (t.val : ℂ) ∈ ball 0 M₀.model.radius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg t.property.1] using ht
    rw [M₀.model.asc_axis _ hm]
    exact congrArg (B.a j) (nativeRead_axis C.ascending true t)
  · intro s hs
    have hm : (s.val : ℂ) ∈ ball 0 M₁.model.radius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg s.property.1] using hs
    rw [M₁.model.desc_axis _ hm]
    exact congrArg (B.d k) (nativeRead_axis C.descending true s)
  · intro t ht
    have hm : (t.val : ℂ) ∈ ball 0 M₁.model.radius := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg t.property.1] using ht
    rw [M₁.model.asc_axis _ hm]
    exact congrArg (B.a j) (nativeRead_axis C.ascending false t)

end Poincare4D.H3.OriginalCorner
