import H3OriginalInteriorTripleStep
import H3OriginalTripleLensHomotopy

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualCollarImmersionBridge (planeCoordinates compact_coordinate_preimage isCompact_lens rank_to_plane)
open Poincare4D.ActualImmersionSelfPairs
open Poincare4D.ActualFiniteTripleExclusion (selfTriples)
open Poincare4D.CollarFillingInsertion (lens_frontier_iff)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper lensDiam lensUpper)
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

private theorem protected_sources_subset (K : Set Plane) (hFront : frontier lens ⊆ interior K) :
    lensCoordinates \ lensMovable K ⊆ planeCoordinates ⁻¹' K := by
  intro z hz
  by_cases hi : planeCoordinates z ∈ interior lens
  · by_contra hn
    exact hz.2 ⟨hi,hn⟩
  · change planeCoordinates z ∈ K
    exact interior_subset (hFront ⟨subset_closure hz.1,hi⟩)

private theorem distinct_lens_triple_impossible {X : Type} {γ : ℂ → X}
    (hNone : selfTriples γ lensCoordinates = ∅) (x y z : Lens)
    (hxy : γ (planeCoordinates.symm x.val) = γ (planeCoordinates.symm y.val))
    (hxz : γ (planeCoordinates.symm x.val) = γ (planeCoordinates.symm z.val)) :
    x = y ∨ x = z ∨ y = z := by
  by_cases h₁ : x = y
  · exact Or.inl h₁
  by_cases h₂ : x = z
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : y = z
  · exact Or.inr (Or.inr h₃)
  have hS (u : Lens) : planeCoordinates.symm u.val ∈ lensCoordinates := by
    change planeCoordinates (planeCoordinates.symm u.val) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact u.property
  have hn {u v : Lens} (h : u ≠ v) : planeCoordinates.symm u.val ≠ planeCoordinates.symm v.val :=
    fun he => h (Subtype.ext (planeCoordinates.symm.injective he))
  have hm : (planeCoordinates.symm x.val,planeCoordinates.symm y.val,planeCoordinates.symm z.val)
      ∈ selfTriples γ lensCoordinates :=
    ⟨hS x,hS y,hS z,hn h₁,hn h₂,hn h₃,hxy,hxz⟩
  exfalso
  simp only [hNone,mem_empty_iff_false] at hm

/-- Remove triples from the actual finite-self map, with the caller's
chosen compact collar fixed. Protected injectivity follows from the
literal collar equation on the same source coordinates. -/
theorem original_no_self_triples_on_chosen_collar {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V : Set Plane} (h : ImmersedLensRead C D' H W d V)
    (K : Set Plane) (β : ℂ → T.N i 7)
    (hK : IsCompact K) (hFront : frontier lens ⊆ interior K) (hKV : K ⊆ V)
    (hd : letI := (T.Nsmooth i 7).charts; ContMDiff IPlane JFour ∞ β)
    (hint : letI := (T.Nsmooth i 7).charts; ∀ z, JFour.IsInteriorPoint (β z))
    (hRank : letI := (T.Nsmooth i 7).charts
      ∀ z ∈ lensCoordinates, Injective (mfderiv IPlane JFour β z))
    (hTrans : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold
      NativeSelfTransverse β lensCoordinates)
    (hKeep : EqOn (β ∘ planeCoordinates.symm) H K)
    (hIncoming : letI := (T.Nsmooth i 7).charts
      InteriorReplacement (d ∘ planeCoordinates) β (lensMovable K)) :
    ∃ γ : ℂ → T.N i 7, NoSelfTriplesLensRead C D' H W d V K γ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  have hS : IsCompact lensCoordinates := compact_coordinate_preimage isCompact_lens
  have hU : IsOpen (lensMovable K) :=
    (isOpen_interior.preimage planeCoordinates.continuous).sdiff
      (hK.isClosed.preimage planeCoordinates.continuous)
  have hProt := protected_sources_subset K hFront
  have hRead (z : ℂ) (hz : z ∈ planeCoordinates ⁻¹' K) : β z = d (planeCoordinates z) := by
    have he : β (planeCoordinates.symm (planeCoordinates z)) = H (planeCoordinates z) := hKeep hz
    rw [planeCoordinates.symm_apply_apply] at he
    exact he.trans (h.retained (hKV hz)).symm
  have hProtected : InjOn β (lensCoordinates \ lensMovable K) := by
    intro z hz w hw he
    apply planeCoordinates.injective
    exact congrArg Subtype.val (h.embedded_collar.injective
      (a₁ := ⟨planeCoordinates z,hKV (hProt hz)⟩) (a₂ := ⟨planeCoordinates w,hKV (hProt hw)⟩)
      ((hRead z (hProt hz)).symm.trans (he.trans (hRead w (hProt hw)))))
  obtain ⟨γ,hγ,hγInt,hγRank,hγTrans,hNone,hPairs,hSwap,hImages,hRep⟩ :=
    finite_triple_exclusion_after_interior_replacement (h.smooth.continuous.comp planeCoordinates.continuous)
      hd hint hS hU hRank hTrans hProtected hIncoming
  have hHom := no_triples_homotopy_from_interior_filling h hγ hRep
  obtain ⟨J,hJ,hJU,hGerm,L,hEnds,hInt,hFix⟩ := hRep
  let O := V ∩ planeCoordinates.symm ⁻¹' Jᶜ
  obtain ⟨hO,hKO,hOV,hOEq,hOEmb,hOContact,hOLens,_,_,_⟩ :=
    original_protected_collar_open_buffer h hKV hFront hJ hJU hGerm hFix
  have hKread (z : Plane) (hz : z ∈ K) : γ (planeCoordinates.symm z) = d z :=
    (hOEq (hKO hz)).trans (h.retained (hKV hz)).symm
  have hKEmb : IsClosedEmbedding (fun z : K => γ (planeCoordinates.symm z.val)) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hE := hOEmb.comp (IsEmbedding.inclusion hKO)
    exact hE.continuous.isClosedEmbedding hE.injective
  refine ⟨γ, {
    smooth := hγ
    ambient_interior := hγInt
    rank := hγRank
    plane_rank := ?_
    complementary := hγTrans
    triples_empty := hNone
    no_three_lens_preimages := distinct_lens_triple_impossible hNone
    pairs_finite := hPairs
    pair_swap := hSwap
    images_finite := hImages
    compact_collar := hK
    frontier_in := hFront
    inside_collar := hKV
    inside_original_room := h.in_original_room
    embedded_compact := hKEmb
    open_buffer := ⟨O,hO,hKO,hOV,hOEq,hOEmb,hOContact,hOLens⟩
    lower_read := ?_
    upper_read := ?_
    relative := ⟨J,hJ,hJU,hGerm,L,hEnds,hInt,hFix⟩
    filling_homotopy := hHom }⟩
  · intro z hz
    apply rank_to_plane γ hγ z
    apply hγRank
    change planeCoordinates (planeCoordinates.symm z) ∈ lens
    rwa [planeCoordinates.apply_symm_apply]
  · intro t
    have hM : diam (t : ℝ) ∈ K := interior_subset
      (hFront ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)))
    exact (hKread _ hM).trans (h.lower_read t)
  · intro t
    have hM : upper (t : ℝ) ∈ K := interior_subset
      (hFront ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)))
    exact (hKread _ hM).trans (h.upper_read t)

/-- Consume the integrated finite-self producer and retain its exact first
chosen compact collar throughout the triple step. -/
theorem original_protected_no_self_triples_holds {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V : Set Plane} (h : ImmersedLensRead C D' H W d V) :
    ∃ (K : Set Plane) (γ : ℂ → T.N i 7), NoSelfTriplesLensRead C D' H W d V K γ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨K,β,hK,hFront,hKV,_,hSmooth,hInt,hRank,hTrans,_,_,_,hKeep,_,_,_,
    J,L,hJ,hJU,hGerm,hEnds,hInterior,hFix⟩ := original_protected_finite_self_holds h
  obtain ⟨γ,hγ⟩ := original_no_self_triples_on_chosen_collar h K β hK hFront hKV
    hSmooth hInt hRank hTrans hKeep ⟨J,hJ,hJU,hGerm,L,hEnds,hInterior,hFix⟩
  exact ⟨K,γ,hγ⟩

end Poincare4D.H3.OriginalImmersedLens
