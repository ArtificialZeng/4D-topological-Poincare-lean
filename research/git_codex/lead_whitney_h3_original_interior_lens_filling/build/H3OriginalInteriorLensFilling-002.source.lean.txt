import H3OriginalInteriorLensFillingRaw
import H3OriginalLensFilling
import RetainedWhitneyInteriorFillingCore

noncomputable section
set_option autoImplicit false

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.WholeWhitneyCollar (Plane Lens lensDiam lensUpper)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.WhitneyBoundaryCircle (firstHalf secondHalf)
open Poincare4D.ActualRetainedWhitneyInteriorFilling (retainedWhitneyInteriorFillingTarget_holds)

namespace Poincare4D.H3.OriginalSheetPair

private theorem cornerChartPoint_interior {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {M : PartialDiffeomorph IFour JFour Four X ∞} {z : Four} (hz : z ∈ M.source) :
    JFour.IsInteriorPoint (M z) :=
  ((PartialDiffeomorph.isLocalDiffeomorphAt IFour JFour ∞ M hz).isInteriorPoint_iff
    (by simp)).mp BoundarylessManifold.isInteriorPoint

private theorem real_mem_ball (t : unitInterval) {r : ℝ} (h : t.val < r) :
    (t.val : ℂ) ∈ ball (0 : ℂ) r := by
  simpa only [mem_ball, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg t.property.1] using h

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true} {δ : ℝ}

/-- The actual two physical edges lie in native interior through the complete
cover by the two original corner bands and the selected closed middle trim. -/
theorem originalLensBoundary_interior
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    (V : OriginalRooms C δ) (A : CornerAlignment N₀ N₁ δ)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) V.rd)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) V.ra) :
    letI := (T.Nsmooth i 7).charts
    ∀ t : unitInterval,
      JFour.IsInteriorPoint (sheetRead (B.d k) χd (descCurve C t.val)) ∧
      JFour.IsInteriorPoint (sheetRead (B.a j) χa (ascCurve C t.val)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨_, _, _, _, cover, _, _, firstRead, secondRead⟩ := A
  intro t
  rcases cover t.property with (hFirst | hMiddle) | hSecond
  · have ht := real_mem_ball t hFirst.2
    have hz := mem_ball_self (x := (0 : ℂ)) N₀.model.radius_pos
    rw [← (firstRead t hFirst).1, ← (firstRead t hFirst).2]
    exact ⟨cornerChartPoint_interior (N₀.model.square_mem _ ht _ hz),
      cornerChartPoint_interior (N₀.model.square_mem _ hz _ ht)⟩
  · exact ⟨Ad.interior _ (ball_subset_closedBall (V.d_room.curve_in_disk ⟨t.val,hMiddle,rfl⟩)),
      Aa.interior _ (ball_subset_closedBall (V.a_room.curve_in_disk ⟨t.val,hMiddle,rfl⟩))⟩
  · have htime : (unitInterval.symm t).val < N₁.model.radius := by
      change 1 - t.val < N₁.model.radius
      have h := hSecond.2
      change 1 - N₁.model.radius < t.val at h
      linarith
    have ht := real_mem_ball (unitInterval.symm t) htime
    have hz := mem_ball_self (x := (0 : ℂ)) N₁.model.radius_pos
    rw [← (secondRead t hSecond).1, ← (secondRead t hSecond).2]
    exact ⟨cornerChartPoint_interior (N₁.model.square_mem _ ht _ hz),
      cornerChartPoint_interior (N₁.model.square_mem _ hz _ ht)⟩

/-- Keep the caller's original disk, lens comparison and filling, while moving
the interior of that very filling by a homotopy fixed near the full frontier. -/
theorem originalInteriorLensFilling_holds
    (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F : C(Lens,T.N i 7))
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁) (V : OriginalRooms C δ) :
    originalInteriorLensFillingTarget C χ D F N₀ N₁ V := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  intro seed A Ad Aa
  have hInterior := originalLensBoundary_interior N₀ N₁ V A Ad Aa
  let L := sheetRead (B.d k) χd ∘ descCurve C
  let U := sheetRead (B.a j) χa ∘ ascCurve C
  obtain ⟨hCircleD,hCircleA⟩ := physicalCircle_retained_half_reads B C.pair
  have hDesc (t : unitInterval) : F (lensDiam t) = L t.val := by
    rw [seed.2.2.2.1 t, ← hCircleD t]
    exact (desc_boundary_read C t).symm
  have hAsc (t : unitInterval) : F (lensUpper t) = U t.val := by
    change F (lensUpper t) = sheetRead (B.a j) χa (ascCurve C t.val)
    rw [seed.2.2.2.2 t, ← hCircleA t, asc_boundary_read C t]
    apply congrArg (physicalCircle C.pair)
    apply congrArg (fun a : ℝ => (a : loopCircle))
    change 1 - t.val / 2 = (1 - t.val + 1) / 2
    ring
  obtain ⟨F', O, hO, hFront, hAll, hGerm, hDiam, hUpper, H, hEnds, hFixed⟩ :=
    retainedWhitneyInteriorFillingTarget_holds (T.N i 7) L U F hDesc hAsc
      (fun t => (hInterior t).1) (fun t => (hInterior t).2)
  let H' : F.Homotopy F' := ⟨H, fun z => (hEnds z).1, fun z => (hEnds z).2⟩
  exact ⟨F', O, H', hO, hFront, hAll, hGerm,
    fun t => (hDiam t).trans ((hDesc t).symm.trans (seed.2.2.2.1 t)),
    fun t => (hUpper t).trans ((hAsc t).symm.trans (seed.2.2.2.2 t)),
    hFixed⟩

end Poincare4D.H3.OriginalSheetPair
