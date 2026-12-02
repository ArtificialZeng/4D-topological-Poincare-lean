import H3OriginalMiddleTubes

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner

namespace Poincare4D.H3.OriginalMiddleEdge

theorem SheetTube.literal_sheet_smooth {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {f : C(Sphere2, X)} {χ : NativeChart} {γ : ℝ → ℂ} {δ r : ℝ} {V : Set X}
    (N : SheetTube f χ γ δ r V) :
    ContMDiffOn IPlane JFour ∞ (sheetRead f χ) N.base :=
  N.extension.smooth.contMDiffOn.congr fun _z hz =>
    (N.extension.agrees_on_disk (Metric.ball_subset_closedBall (N.base_in_disk hz))).symm

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true} {δ : ℝ} {V : OriginalRooms C δ}

/-- The actual native chart and its inverse read the literal physical
Whitney boundary. The ascending physical half uses the reversing parameter. -/
theorem middle_tubes_circle_reads (F : OriginalTubes V) (t : unitInterval)
    (ht : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      t.val ∈ Ioo F.lower F.upper) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    let d := physicalCircle C.pair (((descHalf t : unitInterval) : ℝ) : loopCircle)
    let a := physicalCircle C.pair (((ascHalf (unitInterval.symm t) : unitInterval) : ℝ) : loopCircle)
    F.descending.chart (descCurve C t.val,0) = d ∧
    F.descending.chart.symm d = (descCurve C t.val,0) ∧
    F.ascending.chart (ascCurve C t.val,0) = a ∧
    F.ascending.chart.symm a = (ascCurve C t.val,0) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  have hd := F.descending.axis _ (F.supported ht).2.1
  have ha := F.ascending.axis _ (F.supported ht).2.2
  rw [← desc_boundary_read C t, ← asc_boundary_read C t]
  exact ⟨hd.1,hd.2,ha.1,ha.2⟩

theorem middle_tubes_corner_reads (F : OriginalTubes V)
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    (align : CornerAlignment N₀ N₁ δ) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    (∀ t : unitInterval, t.val ∈ Ioo F.lower F.upper ∩ firstBand N₀.model.radius →
      F.descending.chart (descCurve C t.val,0) = N₀.model.chart ((t.val : ℂ),0) ∧
      F.ascending.chart (ascCurve C t.val,0) = N₀.model.chart (0,(t.val : ℂ))) ∧
    ∀ t : unitInterval, t.val ∈ Ioo F.lower F.upper ∩ secondBand N₁.model.radius →
      F.descending.chart (descCurve C t.val,0) =
        N₁.model.chart ((((unitInterval.symm t).val : ℝ) : ℂ),0) ∧
      F.ascending.chart (ascCurve C t.val,0) =
        N₁.model.chart (0,(((unitInterval.symm t).val : ℝ) : ℂ)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨_,_,_,_,_,_,_,hLeft,hRight⟩ := align
  constructor
  · intro t ht
    have hd := (F.descending.axis _ (F.supported ht.1).2.1).1
    have ha := (F.ascending.axis _ (F.supported ht.1).2.2).1
    exact ⟨hd.trans (hLeft t ht.2).1.symm,ha.trans (hLeft t ht.2).2.symm⟩
  · intro t ht
    have hd := (F.descending.axis _ (F.supported ht.1).2.1).1
    have ha := (F.ascending.axis _ (F.supported ht.1).2.2).1
    exact ⟨hd.trans (hRight t ht.2).1.symm,ha.trans (hRight t ht.2).2.symm⟩

theorem middle_tubes_avoid_opposite (F : OriginalTubes V) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    Disjoint F.descending.chart.target (sheetFamily B.a) ∧
    Disjoint F.ascending.chart.target (sheetFamily B.d) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  exact ⟨V.d_off.mono_left F.descending.target_in_room,V.a_off.mono_left F.ascending.target_in_room⟩

end Poincare4D.H3.OriginalMiddleEdge
