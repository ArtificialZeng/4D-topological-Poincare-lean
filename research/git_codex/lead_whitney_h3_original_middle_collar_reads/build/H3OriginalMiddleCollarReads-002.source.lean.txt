import H3MiddleCollarConvexCore
import H3OriginalInteriorLensFilling
import H3OriginalLensFilling

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.WholeWhitneyCollar (Lens lens lensDiam lensUpper)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.CollarFillingInsertion (lens_frontier_iff)

namespace Poincare4D.H3.OriginalMiddleEdge

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va} {δ : ℝ} {V : OriginalRooms C δ}

/-- Use the selected original tube on each side. These are the exact strip
reads at the chosen compact overlap, with the same caller's lens boundary. -/
theorem original_middle_convex_strips (Tubes : OriginalTubes V)
    (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F F' : C(Lens,T.N i 7))
    (seed : ChosenOriginalLensFilling C χ D F)
    (hFixed : ∀ z : Lens, z.val ∈ frontier lens → F' z = F z)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hK : Icc a b ⊆ J)
    (hJ : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      J ⊆ Ioo Tubes.lower Tubes.upper)
    {r : ℝ} {Cd Md Ca Ma : StripPoint → T.N i 7} {θd θa : ℝ → ℝ} {nd na : ℝ → ℂ}
    (hd : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      PhysicalStripOverlap Tubes.descending.chart (sheetRead (B.d k) χd ∘ descCurve C)
        J r Cd Md θd nd)
    (ha : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      PhysicalStripOverlap Tubes.ascending.chart (sheetRead (B.a j) χa ∘ ascCurve C)
        J r Ca Ma θa na) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    convexPhysicalStripResult Tubes.descending.chart (range (B.d k)) (descCurve C)
      (sheetRead (B.d k) χd ∘ descCurve C) a b J r Cd Md θd nd ∧
    convexPhysicalStripResult Tubes.ascending.chart (range (B.a j)) (ascCurve C)
      (sheetRead (B.a j) χa ∘ ascCurve C) a b J r Ca Ma θa na ∧
    ∀ t : unitInterval,
      F' (lensDiam t) = sheetRead (B.d k) χd (descCurve C t.val) ∧
      F' (lensUpper t) = sheetRead (B.a j) χa (ascCurve C t.val) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  refine ⟨convex_physical_seam Tubes.d_read hab hK hJ hd,
    convex_physical_seam Tubes.a_read hab hK hJ ha,?_⟩
  obtain ⟨hDesc,hAsc⟩ := physicalCircle_retained_half_reads B C.pair
  intro t
  have hDiam := hFixed (lensDiam t) ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl))
  have hUpper := hFixed (lensUpper t) ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl))
  constructor
  · rw [hDiam, seed.2.2.2.1 t, ← hDesc t]
    exact (desc_boundary_read C t).symm
  · rw [hUpper, seed.2.2.2.2 t, ← hAsc t, asc_boundary_read C t]
    apply congrArg (physicalCircle C.pair)
    apply congrArg (fun x : ℝ => (x : loopCircle))
    change 1 - t.val / 2 = (1 - t.val + 1) / 2
    ring

end Poincare4D.H3.OriginalMiddleEdge
