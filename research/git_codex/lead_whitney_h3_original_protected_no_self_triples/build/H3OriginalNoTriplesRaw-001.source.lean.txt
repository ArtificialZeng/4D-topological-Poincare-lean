import H3OriginalProtectedSelfBuffer
import FiniteTripleExclusionTarget

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates)
open Poincare4D.ActualImmersionSelfPairs
open Poincare4D.ActualFiniteTripleExclusion (selfTriples)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalImmersedLens

/-- The compact support and actual relative homotopy both refer to the
specified source maps. The homotopy is valued in the native ambient interior. -/
def InteriorReplacement {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f g : ℂ → X) (U : Set ℂ) : Prop :=
  ∃ J : Set ℂ, IsCompact J ∧ J ⊆ U ∧
    (∀ z, z ∉ J → g =ᶠ[𝓝 z] f) ∧
    ∃ L : C(unitInterval × ℂ,X),
      (∀ z, L (0,z) = f z ∧ L (1,z) = g z) ∧
      (∀ p, JFour.IsInteriorPoint (L p)) ∧
      ∀ t z, z ∉ U → L (t,z) = f z

abbrev lensCoordinates : Set ℂ := planeCoordinates ⁻¹' lens

def lensMovable (K : Set Plane) : Set ℂ :=
  (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

/-- A downstream read of the literal whole lens, carrying the same
chosen compact collar and the same original marking and filling. -/
structure NoSelfTriplesLensRead (C : BPairCertificate B first second χd χa ud vd ua va)
    (D' : C(Lens,T.N i 7)) (H : Plane → T.N i 7) (W : Set Plane)
    (d : Plane → T.N i 7) (V K : Set Plane) (γ : ℂ → T.N i 7) : Prop where
  smooth : letI := (T.Nsmooth i 7).charts; ContMDiff IPlane JFour ∞ γ
  ambient_interior : letI := (T.Nsmooth i 7).charts; ∀ z, JFour.IsInteriorPoint (γ z)
  rank : letI := (T.Nsmooth i 7).charts; ∀ z ∈ lensCoordinates, Injective (mfderiv IPlane JFour γ z)
  plane_rank : letI := (T.Nsmooth i 7).charts
    ∀ z ∈ lens, Injective (mfderiv planeModel JFour (γ ∘ planeCoordinates.symm) z)
  complementary : letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    NativeSelfTransverse γ lensCoordinates
  triples_empty : selfTriples γ lensCoordinates = ∅
  no_three_lens_preimages : ∀ x y z : Lens,
    γ (planeCoordinates.symm x.val) = γ (planeCoordinates.symm y.val) →
    γ (planeCoordinates.symm x.val) = γ (planeCoordinates.symm z.val) →
    x = y ∨ x = z ∨ y = z
  pairs_finite : (selfPairs γ lensCoordinates).Finite
  pair_swap : ActualPairInvolution γ lensCoordinates
  images_finite : (doublePointImages γ lensCoordinates).Finite
  compact_collar : IsCompact K
  frontier_in : frontier lens ⊆ interior K
  inside_collar : K ⊆ V
  inside_original_room : V ⊆ W
  embedded_compact : IsClosedEmbedding (fun z : K => γ (planeCoordinates.symm z.val))
  open_buffer : ∃ O : Set Plane, IsOpen O ∧ K ⊆ O ∧ O ⊆ V ∧
    EqOn (γ ∘ planeCoordinates.symm) H O ∧
    IsEmbedding (fun z : O => γ (planeCoordinates.symm z.val)) ∧
    (∀ z ∈ O, LensSheetRead (range (B.d k)) (range (B.a j)) (γ (planeCoordinates.symm z)) z) ∧
    ∀ z ∈ O ∩ lens, γ (planeCoordinates.symm z) ∈ range (B.d k) ∪ range (B.a j) ↔
      z ∈ frontier lens
  lower_read : ∀ t : unitInterval,
    γ (planeCoordinates.symm (diam t)) = B.d C.pair.k (C.pair.dArc t)
  upper_read : ∀ t : unitInterval,
    γ (planeCoordinates.symm (upper t)) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))
  relative : letI := (T.Nsmooth i 7).charts
    InteriorReplacement (d ∘ planeCoordinates) γ (lensMovable K)
  filling_homotopy : letI := (T.Nsmooth i 7).charts
    ∃ L : C(unitInterval × Lens,T.N i 7),
      (∀ z : Lens, L (0,z) = D' z ∧ L (1,z) = γ (planeCoordinates.symm z.val)) ∧
      (∀ p, JFour.IsInteriorPoint (L p)) ∧
      ∀ t (z : Lens), z.val ∈ frontier lens → L (t,z) = D' z

end Poincare4D.H3.OriginalImmersedLens
