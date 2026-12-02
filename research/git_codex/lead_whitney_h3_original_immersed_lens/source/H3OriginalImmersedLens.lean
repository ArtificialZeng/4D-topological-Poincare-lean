import H3OriginalImmersedLensRaw

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper lensDiam lensUpper)
open Poincare4D.ActualNativeWhitneyCollarToImmersion (nativeWhitneyCollarToImmersionTarget_holds)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.CollarFillingInsertion (lens_frontier_iff)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeLens
open Poincare4D.H3.OriginalNativeUpper (FourPatchCollar)

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
  {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}

/-- Use the caller's exact open contact collar and interiorized lens. All
selected-sheet conclusions follow by evaluating the retained equality. -/
theorem immerse_same_contact_collar (C : BPairCertificate B first second χd χa ud vd ua va)
    (D' : C(Lens,T.N i 7)) (H : Plane → T.N i 7) (W : Set Plane)
    (hW : OriginalCollarRead B k j D' H W)
    (hD' : letI := (T.Nsmooth i 7).charts; ∀ z : Lens, JFour.IsInteriorPoint (D' z))
    (hLower : ∀ t : unitInterval, D' (lensDiam t) = B.d C.pair.k (C.pair.dArc t))
    (hUpper : ∀ t : unitInterval, D' (lensUpper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))) :
    OriginalRawMiddleImmersedLensTarget C D' H W := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨d,V,hd,hdI,hdR,hV,hFront,hVW,hEq,hEmb,hA,hB,K,hKEnd,hKI,hKFix⟩ :=
    nativeWhitneyCollarToImmersionTarget_holds (T.N i 7) D' W H
      hW.open_room hW.frontier_in hW.smooth (fun z hz => (hW.regular z hz).1)
      hW.embedded hD' (fun z hz => hW.filling_agreement hz)
  have hContact (z : Plane) (hz : z ∈ V ∩ lens) :
      d z ∈ range (B.d k) ∪ range (B.a j) ↔ z ∈ frontier lens := by
    rw [hEq hz.1]
    exact hW.lens_contact z ⟨hVW hz.1,hz.2⟩
  refine ⟨d,V,⟨hd,hdI,hdR,hV,hFront,hVW,hEq,hEmb,?_,hContact,?_,?_,
    (fun t => (hA t).trans (hLower t)),(fun t => (hB t).trans (hUpper t)),K,hKEnd,hKI,hKFix⟩⟩
  · intro z hz
    rw [hEq hz]
    exact hW.contact z (hVW hz)
  · apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hSheets
    have hf := (hContact z ⟨hz.1,interior_subset hz.2⟩).mp hSheets
    exact hf.2 hz.2
  · intro z hz
    exact (hEq (hFront hz)).trans (hW.filling_agreement hz)

/-- Consume the accepted contact result on the actual four-patch data,
keeping the existing interiorized filling and actual corner and disk radii. -/
theorem immersed_lens_from_four_patches (Q : CornerPair N₀ N₁)
    (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7) (hH : FourPatchCollar Q Tubes H)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra)
    {χ : Lens ≃ₜ ClosedDisk} {D : C(ClosedDisk,T.N i 7)} {D₀ D' : C(Lens,T.N i 7)}
    (hSeed : ChosenOriginalLensFilling C χ D D₀)
    {O : Set Plane} (hO : frontier lens ⊆ O)
    (hFixed : ∀ z : Lens, z.val ∈ O → D' z = D₀ z)
    (hD' : letI := (T.Nsmooth i 7).charts; ∀ z : Lens, JFour.IsInteriorPoint (D' z)) :
    ∃ W, OriginalCollarRead B k j D' H W ∧ OriginalRawMiddleImmersedLensTarget C D' H W := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨W,hOpen,hFront,hEmb,hSmooth,hRank,hContact,hLens,hAgree⟩ :=
    original_h3_pasted_collar_selected_sheet_reads Q Tubes H hH hRa hSeed hO hFixed
  have hW : OriginalCollarRead B k j D' H W :=
    ⟨hOpen,hFront,hEmb,hSmooth,hRank,hContact,hLens,hAgree⟩
  have hA (t : unitInterval) :
      D' (lensDiam t) = B.d C.pair.k (C.pair.dArc t) :=
    (hFixed _ (hO ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)))).trans (hSeed.2.2.2.1 t)
  have hB (t : unitInterval) :
      D' (lensUpper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t)) :=
    (hFixed _ (hO ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)))).trans (hSeed.2.2.2.2 t)
  exact ⟨W,hW,immerse_same_contact_collar C D' H W hW hD' hA hB⟩

end Poincare4D.H3.OriginalImmersedLens
