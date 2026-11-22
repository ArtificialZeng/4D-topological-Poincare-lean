import H3OriginalLensFiniteSelfTarget
import NativeWhitneyInteriorSelfTransCore

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates)
open Poincare4D.ActualNativeWhitneyInteriorSelfTrans (nativeWhitneyInteriorSelfTransTarget_holds)
open Poincare4D.WholeWhitneyCollar (Plane Lens lens diam upper lensDiam lensUpper)
open Poincare4D.CollarFillingInsertion (lens_frontier_iff)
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

/-- Relative self-transversality of the exact original immersed lens in
its actual N7 atlas, retaining both original sphere incidences. -/
theorem original_protected_finite_self_holds
    {D' : C(Lens,T.N i 7)} {H d : Plane → T.N i 7} {W V : Set Plane}
    (h : ImmersedLensRead C D' H W d V) :
    OriginalProtectedFiniteSelfTarget C h := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨K,β,hK,hFront,hKV,hEmb,hSmooth,hInterior,hRank,hTrans,hPairs,hSwap,hImages,hKeep,
    J,L,hJ,hSupport,hGerm,hEnds,hHomInterior,hFix⟩ :=
    nativeWhitneyInteriorSelfTransTarget_holds (T.N i 7) d V h.smooth h.ambient_interior
      h.rank h.open_room h.frontier_in h.embedded_collar
  refine ⟨K,β,hK,hFront,hKV,hEmb,hSmooth,hInterior,hRank,hTrans,hPairs,hSwap,hImages,?_,?_,?_,?_,
    J,L,hJ,hSupport,hGerm,hEnds,hHomInterior,hFix⟩
  · intro z hz
    exact (hKeep z hz).trans (h.retained (hKV hz))
  · intro z hz
    rw [hKeep z hz]
    exact h.contact z (hKV hz)
  · apply Set.disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    change β (planeCoordinates.symm z) ∈ range (B.d k) ∪ range (B.a j) at hx
    rw [hKeep z hz.1] at hx
    exact Set.disjoint_left.mp h.interior_disjoint ⟨z,⟨hKV hz.1,hz.2⟩,rfl⟩ hx
  · intro t
    have hLower : diam (t : ℝ) ∈ K := interior_subset
      (hFront ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)))
    have hUpper : upper (t : ℝ) ∈ K := interior_subset
      (hFront ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)))
    exact ⟨(hKeep _ hLower).trans (h.lower_read t),
      (hKeep _ hUpper).trans (h.upper_read t)⟩

end Poincare4D.H3.OriginalImmersedLens
