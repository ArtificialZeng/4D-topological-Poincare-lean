import H3SelectedSphereSmooth

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates isCompact_lens compact_coordinate_preimage)
open Poincare4D.WholeWhitneyCollar (Plane Lens lens)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}

/-- The accepted mixed result on the same chosen collar, with only the
native source smooth germs still required of the two fixed maps. -/
theorem original_mixed_on_chosen_collar_of_sheet_germs {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V K : Set Plane} {γ : ℂ → T.N i 7}
    (h : ImmersedLensRead C D' H W d V)
    (hNo : NoSelfTriplesLensRead C D' H W d V K γ)
    (hSmooth : letI := (T.Nsmooth i 7).charts
      ∀ b s, ContMDiffAt SphereModel JFour ∞ (selectedOriginalSheet B k j b) s) :
    let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
    ∃ β : ℂ → T.N i 7, NoSelfTriplesLensRead C D' H W d V K β ∧
      ∀ b, OriginalInteriorMixedRead β (selectedOriginalSheet B k j b) :=
  original_mixed_on_chosen_collar h hNo (selectedSphereAdmission_of_native_germs B k j hSmooth)

theorem original_protected_mixed_of_fixed_factor_germs {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V : Set Plane}
    (h : ImmersedLensRead C D' H W d V) (G : OriginalSelectedFactorGerms B k j) :
    let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
    ∃ (K : Set Plane) (β : ℂ → T.N i 7), NoSelfTriplesLensRead C D' H W d V K β ∧
      ∀ b, OriginalInteriorMixedRead β (selectedOriginalSheet B k j b) :=
  original_protected_mixed_transversality_holds h (selectedSphereAdmission_of_fixed_factor_germs G)

/-- The part of the original lens outside a chosen full-contact buffer. -/
def originalMixedCore (O : Set Plane) : Set ℂ := planeCoordinates ⁻¹' (lens \ O)

/-- Compact preimages on the original spheres contain all old interior
incidences. Any open neighborhoods of these preimages can be enforced for
a further read by a single open target condition on the compact core and
pointwise agreement on the chosen whole contact buffer. -/
theorem original_mixed_compact_contact_window {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V K : Set Plane} {γ : ℂ → T.N i 7}
    (hNo : NoSelfTriplesLensRead C D' H W d V K γ) :
    ∃ O : Set Plane, IsOpen O ∧ K ⊆ O ∧ IsCompact (originalMixedCore O) ∧
      originalMixedCore O ⊆ interiorLensCoordinates ∧
      (∀ b, IsCompact ((selectedOriginalSheet B k j b) ⁻¹' (γ '' originalMixedCore O))) ∧
      (∀ (G : Bool → Set Sphere2), (∀ b, IsOpen (G b)) →
        (∀ b, (selectedOriginalSheet B k j b) ⁻¹' (γ '' originalMixedCore O) ⊆ G b) →
        ∃ M : Set (T.N i 7), IsOpen M ∧ MapsTo γ (originalMixedCore O) M ∧
          ∀ β : ℂ → T.N i 7, EqOn β γ (planeCoordinates ⁻¹' O) →
            MapsTo β (originalMixedCore O) M →
            ∀ b, originalInteriorMixedPairs β (selectedOriginalSheet B k j b) ⊆
              originalMixedCore O ×ˢ G b) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨O,hO,hKO,_,_,_,_,hContact⟩ := hNo.open_buffer
  have hFront : frontier lens ⊆ O := hNo.frontier_in.trans (interior_subset.trans hKO)
  have hCore : IsCompact (originalMixedCore O) :=
    compact_coordinate_preimage (isCompact_lens.diff hO)
  have hCoreI : originalMixedCore O ⊆ interiorLensCoordinates := by
    intro z hz
    by_contra hi
    exact hz.2 (hFront ⟨subset_closure hz.1,hi⟩)
  let f := selectedOriginalSheet B k j
  have hf (b : Bool) : Continuous (f b) := by
    cases b
    · exact (B.d k).continuous
    · exact (B.a j).continuous
  have hClosed : IsClosed (γ '' originalMixedCore O) :=
    (hCore.image hNo.smooth.continuous).isClosed
  refine ⟨O,hO,hKO,hCore,hCoreI,
    fun b => (hClosed.preimage (hf b)).isCompact,?_⟩
  intro G hG hGpre
  let M := ((f false '' (G false)ᶜ) ∪ (f true '' (G true)ᶜ))ᶜ
  have hbad (b : Bool) : IsClosed (f b '' (G b)ᶜ) :=
    (((hG b).isClosed_compl.isCompact).image (hf b)).isClosed
  have hAvoid (b : Bool) {z : T.N i 7} (hz : z ∈ M) {y : Sphere2} (he : f b y = z) :
      y ∈ G b := by
    by_contra hy
    have hb : z ∈ f b '' (G b)ᶜ := ⟨y,hy,he⟩
    exact hz (by cases b
                 · exact Or.inl hb
                 · exact Or.inr hb)
  refine ⟨M,((hbad false).union (hbad true)).isOpen_compl,?_,?_⟩
  · intro z hz hBad
    have hHit (b : Bool) (hb : γ z ∈ f b '' (G b)ᶜ) : False := by
      obtain ⟨s,hs,he⟩ := hb
      apply hs (hGpre b ?_)
      change f b s ∈ γ '' originalMixedCore O
      rw [he]
      exact mem_image_of_mem γ hz
    exact hBad.elim (hHit false) (hHit true)
  · intro β hFixed hMaps b xy hxy
    obtain ⟨hxI, he⟩ := hxy
    have hxCore : xy.1 ∈ originalMixedCore O := by
      have hxL : planeCoordinates xy.1 ∈ lens := interior_subset hxI
      refine ⟨hxL,?_⟩
      intro hxO
      have hMem : γ xy.1 ∈ range (B.d k) ∪ range (B.a j) := by
        have h' : γ xy.1 = f b xy.2 := (hFixed hxO).symm.trans he
        cases b
        · exact Or.inl ⟨xy.2,h'.symm⟩
        · exact Or.inr ⟨xy.2,h'.symm⟩
      have hex := (hContact (planeCoordinates xy.1) ⟨hxO,hxL⟩)
      rw [planeCoordinates.symm_apply_apply] at hex
      exact (hex.mp hMem).2 hxI
    exact ⟨hxCore,hAvoid b (hMaps hxCore) he.symm⟩

end Poincare4D.H3.OriginalImmersedLens
