import H3OriginalImmersedLens

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper lensDiam lensUpper)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeLens
open Poincare4D.H3.OriginalNativeUpper (FourPatchCollar four_patch_collar_with_original_interior_filling)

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

/-- The caller's filling homotopy followed by the native immersion homotopy
is fixed on the original marked frontier. -/
theorem immersed_lens_homotopy_from_original_filling
    {D₀ D' : C(Lens,T.N i 7)} {H : Plane → T.N i 7} {W V : Set Plane}
    {d : Plane → T.N i 7} (hd : ImmersedLensRead C D' H W d V)
    (K₀ : D₀.Homotopy D')
    (hK₀ : ∀ t (z : Lens), z.val ∈ frontier lens → K₀ (t,z) = D₀ z) :
    ∃ K : C(unitInterval × Lens,T.N i 7),
      (∀ z : Lens, K (0,z) = D₀ z ∧ K (1,z) = d z.val) ∧
      ∀ t (z : Lens), z.val ∈ frontier lens → K (t,z) = D₀ z := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨K,hEnd,_,hRel⟩ := hd.relative
  let dLens : C(Lens,T.N i 7) :=
    ⟨d ∘ Subtype.val, hd.smooth.continuous.comp continuous_subtype_val⟩
  let K' : D'.Homotopy dLens :=
    ⟨K,fun z => (hEnd z).1,fun z => (hEnd z).2⟩
  let joined := K₀.trans K'
  refine ⟨joined.toContinuousMap,fun z => ⟨joined.map_zero_left z,joined.map_one_left z⟩,?_⟩
  intro t z hz
  change (K₀.trans K') (t,z) = D₀ z
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hK₀ _ z hz
  · exact (hRel _ z hz).trans (K₀.map_one_left z ▸ hK₀ 1 z hz)

/-- The installed disk admissions construct the original four-patch collar
and the interiorization of the caller's filling. Use that same filling,
map and selected-contact room in the native immersion step. -/
theorem original_rawMiddle_immersed_lens (Q : CornerPair N₀ N₁)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) Q.rooms.rd)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra)
    (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (D₀ : C(Lens,T.N i 7))
    (hSeed : ChosenOriginalLensFilling C χ D D₀) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    ∃ (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7)
      (D' : C(Lens,T.N i 7)) (O W V : Set Plane) (d : Plane → T.N i 7)
      (K₀ : D₀.Homotopy D') (K : C(unitInterval × Lens,T.N i 7)),
      FourPatchCollar Q Tubes H ∧
      IsOpen O ∧ frontier lens ⊆ O ∧
      (∀ z : Lens, JFour.IsInteriorPoint (D' z)) ∧
      (∀ z : Lens, z.val ∈ O → D' z = D₀ z) ∧
      (∀ t (z : Lens), z.val ∈ O → K₀ (t,z) = D₀ z) ∧
      OriginalCollarRead B k j D' H W ∧ ImmersedLensRead C D' H W d V ∧
      (∀ z : Lens, K (0,z) = D₀ z ∧ K (1,z) = d z.val) ∧
      (∀ t (z : Lens), z.val ∈ frontier lens → K (t,z) = D₀ z) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨Tubes,H,D',O,K₀,hH,hOpen,hFront,hInt,hFix,_,_,hHom,_⟩ :=
    four_patch_collar_with_original_interior_filling Q Ad Aa χ D D₀ hSeed
  obtain ⟨W,hW,d,V,hd⟩ := immersed_lens_from_four_patches Q Tubes H hH hRa hSeed hFront hFix hInt
  obtain ⟨K,hKEnd,hKFix⟩ := immersed_lens_homotopy_from_original_filling hd K₀
    (fun t z hz => hHom t z (hFront hz))
  exact ⟨Tubes,H,D',O,W,V,d,K₀,K,hH,hOpen,hFront,hInt,hFix,hHom,hW,hd,hKEnd,hKFix⟩

end Poincare4D.H3.OriginalImmersedLens
