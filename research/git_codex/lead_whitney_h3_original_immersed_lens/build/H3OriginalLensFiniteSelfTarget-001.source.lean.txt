import H3OriginalImmersedLens
import ActualSelfPairsTarget
import SourceCoordinates

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates rank_to_complex)
open Poincare4D.ActualImmersionSelfPairs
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
  {C : BPairCertificate B first second χd χa ud vd ua va}


/-- Real-linear ambient coordinates on the same polynomial lens give the
literal complex source needed by the self-pair supplier. -/
theorem original_complex_lens_read {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V : Set Plane} (h : ImmersedLensRead C D' H W d V) :
    letI := (T.Nsmooth i 7).charts
    let β := d ∘ planeCoordinates
    ContMDiff IPlane JFour ∞ β ∧
    (∀ z, JFour.IsInteriorPoint (β z)) ∧
    (∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour β z)) ∧
    (∀ t : unitInterval, β (planeCoordinates.symm (diam t)) = B.d C.pair.k (C.pair.dArc t) ∧
      β (planeCoordinates.symm (upper t)) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  refine ⟨h.smooth.comp planeCoordinates.contDiff.contMDiff,fun z => h.ambient_interior _,
    fun z hz => rank_to_complex d z h.smooth.contMDiffAt (h.rank _ hz),?_⟩
  intro t
  simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using
    And.intro (h.lower_read t) (h.upper_read t)

/-- Next relative finite self-pair obligation for the same immersed original lens.
The compact protected source lies in the very collar returned by immersion.
Both full-sheet incidence tests are retained there. -/
def OriginalProtectedFiniteSelfTarget (C : BPairCertificate B first second χd χa ud vd ua va)
    {D' : C(Lens,T.N i 7)} {H d : Plane → T.N i 7} {W V : Set Plane}
    (_h : ImmersedLensRead C D' H W d V) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let S : Set ℂ := planeCoordinates ⁻¹' lens
  ∃ (K : Set Plane) (β : ℂ → T.N i 7),
    IsCompact K ∧ frontier lens ⊆ interior K ∧ K ⊆ V ∧
    IsClosedEmbedding (fun z : K => β (planeCoordinates.symm z.val)) ∧
    ContMDiff IPlane JFour ∞ β ∧ (∀ z, JFour.IsInteriorPoint (β z)) ∧
    (∀ z ∈ S, Injective (mfderiv IPlane JFour β z)) ∧
    NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
    ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
    EqOn (β ∘ planeCoordinates.symm) H K ∧
    (∀ z ∈ K, LensSheetRead (range (B.d k)) (range (B.a j)) (β (planeCoordinates.symm z)) z) ∧
    Disjoint ((β ∘ planeCoordinates.symm) '' (K ∩ interior lens)) (range (B.d k) ∪ range (B.a j)) ∧
    (∀ t : unitInterval, β (planeCoordinates.symm (diam t)) = B.d C.pair.k (C.pair.dArc t) ∧
      β (planeCoordinates.symm (upper t)) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))) ∧
    ∃ (J : Set ℂ) (L : C(unitInterval × ℂ,T.N i 7)),
      IsCompact J ∧ J ⊆ (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) ∧
      (∀ z, z ∉ J → β =ᶠ[𝓝 z] d ∘ planeCoordinates) ∧
      (∀ z, L (0,z) = d (planeCoordinates z) ∧ L (1,z) = β z) ∧
      (∀ p, JFour.IsInteriorPoint (L p)) ∧
      ∀ t z, z ∉ (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) →
        L (t,z) = d (planeCoordinates z)

end Poincare4D.H3.OriginalImmersedLens
