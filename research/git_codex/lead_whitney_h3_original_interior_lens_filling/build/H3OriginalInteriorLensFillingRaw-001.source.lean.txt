import H3OriginalLensFillingRaw
import H3MiddleCornerAlignment
import H3MiddleDiskAdmission

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper BoundaryComparison)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

/-- The pointwise equations of the existing lens filling, with all three maps fixed. -/
def ChosenOriginalLensFilling (C : BPairCertificate B first second χd χa ud vd ua va)
    (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F : C(Lens,T.N i 7)) : Prop :=
  BoundaryComparison χ ∧
  (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
    physicalCircle C.pair (retainedWhitneyCircleRead z)) ∧
  (∀ z : Lens, F z = D (χ z)) ∧
  (∀ t : unitInterval, F (lensDiam t) = B.d C.pair.k (C.pair.dArc t)) ∧
  (∀ t : unitInterval, F (lensUpper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t)))

/-- Interiorize the caller's lens filling, keeping its whole frontier germ fixed. -/
def originalInteriorLensFillingTarget (C : BPairCertificate B first second χd χa ud vd ua va)
    (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F : C(Lens,T.N i 7))
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    {δ : ℝ} (V : OriginalRooms C δ) : Prop :=
  letI := (T.Nsmooth i 7).charts
  ChosenOriginalLensFilling C χ D F →
  CornerAlignment N₀ N₁ δ →
  DiskAdmission (sheetRead (B.d k) χd) V.rd →
  DiskAdmission (sheetRead (B.a j) χa) V.ra →
  ∃ (F' : C(Lens,T.N i 7)) (O : Set Plane) (H : F.Homotopy F'),
    IsOpen O ∧ frontier lens ⊆ O ∧
    (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
    (∀ z : Lens, z.val ∈ O → F' z = F z) ∧
    (∀ t : unitInterval, F' (lensDiam t) = B.d C.pair.k (C.pair.dArc t)) ∧
    (∀ t : unitInterval, F' (lensUpper t) =
      B.a C.pair.j (C.pair.aArc (unitInterval.symm t))) ∧
    (∀ t : unitInterval, ∀ z : Lens, z.val ∈ O → H (t,z) = F z)

end Poincare4D.H3.OriginalSheetPair
