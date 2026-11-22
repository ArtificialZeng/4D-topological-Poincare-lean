import H3NativeFourPatch
import H3OriginalInteriorLensFilling

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.CollarFillingInsertion (frontier_lens_edges)
open Poincare4D.WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalNativeUpper

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
  {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}

/-- The four patches read the original filling on the whole lens frontier,
and therefore read any chosen interiorization fixed near that frontier. -/
theorem four_patch_agrees_with_chosen_filling (Q : CornerPair N₀ N₁)
    (F : OriginalTubes Q.rooms) (H : Plane → T.N i 7) (hH : FourPatchCollar Q F H)
    {χ : Lens ≃ₜ ClosedDisk} {D : C(ClosedDisk,T.N i 7)} {D₀ D' : C(Lens,T.N i 7)}
    (hSeed : ChosenOriginalLensFilling C χ D D₀)
    {O : Set Plane} (hO : frontier lens ⊆ O) (hFixed : ∀ z : Lens, z.val ∈ O → D' z = D₀ z) :
    EqOn (H ∘ Subtype.val) D' (Subtype.val ⁻¹' frontier lens) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRead,_⟩ := hH
  intro z hz
  rw [hFixed z (hO hz)]
  obtain ⟨t,ht | ht⟩ := frontier_lens_edges hz
  · have he : z = lensDiam t := Subtype.ext ht
    rw [he]
    exact (hRead t.val t.property).1.trans
      ((native_lens_boundary_read C t).1.trans (hSeed.2.2.2.1 t).symm)
  · have he : z = lensUpper t := Subtype.ext ht
    rw [he]
    exact (hRead t.val t.property).2.trans
      ((native_lens_boundary_read C t).2.trans (hSeed.2.2.2.2 t).symm)

/-- The original disks and endpoint admissions give the four exact patches
and a collar reading the very same interiorized filling on its frontier. -/
theorem four_patch_collar_with_original_interior_filling (Q : CornerPair N₀ N₁)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) Q.rooms.rd)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra)
    (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (D₀ : C(Lens,T.N i 7))
    (hSeed : ChosenOriginalLensFilling C χ D D₀) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    ∃ (F : OriginalTubes Q.rooms) (H : Plane → T.N i 7)
      (D' : C(Lens,T.N i 7)) (O : Set Plane) (K : D₀.Homotopy D'),
      FourPatchCollar Q F H ∧ IsOpen O ∧ frontier lens ⊆ O ∧
      (∀ z : Lens, JFour.IsInteriorPoint (D' z)) ∧
      (∀ z : Lens, z.val ∈ O → D' z = D₀ z) ∧
      (∀ t : unitInterval, D' (lensDiam t) = B.d C.pair.k (C.pair.dArc t)) ∧
      (∀ t : unitInterval, D' (lensUpper t) = B.a C.pair.j (C.pair.aArc (unitInterval.symm t))) ∧
      (∀ t : unitInterval, ∀ z : Lens, z.val ∈ O → K (t,z) = D₀ z) ∧
      EqOn (H ∘ Subtype.val) D' (Subtype.val ⁻¹' frontier lens) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨F,_,_,hLower⟩ := original_native_lens_lower_edge Q Ad Aa
  obtain ⟨H,hH⟩ := four_patches_from_original_edge_jets Q F hLower (upper_edge_jet_from_original_tube Q F)
  obtain ⟨D', O, K, hOpen, hFront, hInt, hFixed, hDiam, hUpper, hHom⟩ :=
    originalInteriorLensFilling_holds χ D D₀ N₀ N₁ Q.rooms hSeed Q.aligned Ad Aa
  exact ⟨F,H,D',O,K,hH,hOpen,hFront,hInt,hFixed,hDiam,hUpper,hHom,
    four_patch_agrees_with_chosen_filling Q F H hH hSeed hFront hFixed⟩

end Poincare4D.H3.OriginalNativeUpper
