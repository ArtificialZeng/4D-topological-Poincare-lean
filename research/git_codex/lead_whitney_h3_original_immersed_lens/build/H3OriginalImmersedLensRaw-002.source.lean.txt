import H3PastedSelectedSheetReads
import NativeWhitneyCollarToImmersionCore

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper lensDiam lensUpper)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

/-- The installed selected-sheet read fixes the open neighborhood, pasted
map, and interiorized filling as parameters. -/
structure OriginalCollarRead (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) (D' : C(Lens,T.N i 7))
    (H : Plane → T.N i 7) (W : Set Plane) : Prop where
  open_room : IsOpen W
  frontier_in : frontier lens ⊆ W
  embedded : IsEmbedding (fun z : W => H z.val)
  smooth : letI := (T.Nsmooth i 7).charts; ContMDiffOn planeModel JFour ∞ H W
  regular : letI := (T.Nsmooth i 7).charts
    ∀ z ∈ W, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)
  contact : ∀ z ∈ W, LensSheetRead (range (B.d k)) (range (B.a j)) (H z) z
  lens_contact : ∀ z ∈ W ∩ lens, H z ∈ range (B.d k) ∪ range (B.a j) ↔ z ∈ frontier lens
  filling_agreement : EqOn (H ∘ Subtype.val) D' (Subtype.val ⁻¹' frontier lens)

structure ImmersedLensRead (C : BPairCertificate B first second χd χa ud vd ua va)
    (D' : C(Lens,T.N i 7)) (H : Plane → T.N i 7) (W : Set Plane)
    (d : Plane → T.N i 7) (V : Set Plane) : Prop where
  smooth : letI := (T.Nsmooth i 7).charts; ContMDiff planeModel JFour ∞ d
  ambient_interior : letI := (T.Nsmooth i 7).charts; ∀ z, JFour.IsInteriorPoint (d z)
  rank : letI := (T.Nsmooth i 7).charts; ∀ z ∈ lens, Injective (mfderiv planeModel JFour d z)
  open_room : IsOpen V
  frontier_in : frontier lens ⊆ V
  in_original_room : V ⊆ W
  retained : EqOn d H V
  embedded_collar : IsEmbedding (fun z : V => d z.val)
  contact : ∀ z ∈ V, LensSheetRead (range (B.d k)) (range (B.a j)) (d z) z
  lens_contact : ∀ z ∈ V ∩ lens, d z ∈ range (B.d k) ∪ range (B.a j) ↔ z ∈ frontier lens
  interior_disjoint :
    Disjoint (d '' (V ∩ interior lens)) (range (B.d k) ∪ range (B.a j))
  filling_read : EqOn (d ∘ Subtype.val) D' (Subtype.val ⁻¹' frontier lens)
  lower_read : ∀ t : unitInterval, d (diam t) = B.d C.pair.k (C.pair.dArc t)
  upper_read : ∀ t : unitInterval, d (upper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))
  relative : letI := (T.Nsmooth i 7).charts; ∃ K : C(unitInterval × Lens,T.N i 7),
    (∀ z : Lens, K (0,z) = D' z ∧ K (1,z) = d z.val) ∧
    (∀ p, JFour.IsInteriorPoint (K p)) ∧
    ∀ t (z : Lens), z.val ∈ frontier lens → K (t,z) = D' z

/-- Actual downstream H3 read on the native closed polynomial lens, in the
specified level of the same RawMiddle and in its actual smooth atlas. -/
def OriginalRawMiddleImmersedLensTarget (C : BPairCertificate B first second χd χa ud vd ua va)
    (D' : C(Lens,T.N i 7)) (H : Plane → T.N i 7) (W : Set Plane) : Prop :=
  ∃ (d : Plane → T.N i 7) (V : Set Plane), ImmersedLensRead C D' H W d V

end Poincare4D.H3.OriginalImmersedLens
