import H3OriginalMixedInteriorStep
import ActualSelfPairsFinal

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.ActualCollarImmersionBridge
  (planeCoordinates rank_to_plane isCompact_lens compact_coordinate_preimage)
open Poincare4D.ActualImmersionSelfPairs
open Poincare4D.ActualFiniteTripleExclusion (selfTriples)
open Poincare4D.WholeWhitneyCollar (Plane Lens lens diam upper lensDiam lensUpper)
open Poincare4D.CollarFillingInsertion (isClosed_lens lens_frontier_iff)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalImmersedLens

private theorem no_three_lens_preimages_of_empty {X : Type} {β : ℂ → X}
    (h : selfTriples β lensCoordinates = ∅) (x y z : Lens)
    (hxy : β (planeCoordinates.symm x.val) = β (planeCoordinates.symm y.val))
    (hxz : β (planeCoordinates.symm x.val) = β (planeCoordinates.symm z.val)) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! hn
  have hS (u : Lens) : planeCoordinates.symm u.val ∈ lensCoordinates := by
    change planeCoordinates (planeCoordinates.symm u.val) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact u.property
  have hne {u v : Lens} (h' : u ≠ v) : planeCoordinates.symm u.val ≠ planeCoordinates.symm v.val :=
    fun he => h' (Subtype.ext (planeCoordinates.symm.injective he))
  have hmem : (planeCoordinates.symm x.val,planeCoordinates.symm y.val,planeCoordinates.symm z.val)
      ∈ selfTriples β lensCoordinates :=
    ⟨hS x,hS y,hS z,hne hn.1,hne hn.2.1,hne hn.2.2,hxy,hxz⟩
  simp only [h,mem_empty_iff_false] at hmem

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C₀ : BPairCertificate B first second χd χa ud vd ua va}

/-- Relative mixed transversality on the actual interior, with the entire
chosen compact collar and a fixed open neighborhood. Both selected
spheres retain their original source and native derivatives. -/
theorem original_mixed_on_chosen_collar {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V K : Set Plane} {γ : ℂ → T.N i 7}
    (h : ImmersedLensRead C₀ D' H W d V)
    (hNo : NoSelfTriplesLensRead C₀ D' H W d V K γ)
    (hSheet : SelectedSphereAdmission B k j) :
    letI := (T.Nsmooth i 7).charts
    ∃ β : ℂ → T.N i 7, NoSelfTriplesLensRead C₀ D' H W d V K β ∧
      ∀ b, OriginalInteriorMixedRead β (selectedOriginalSheet B k j b) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨O,hO,hKO,hOV,hOH,hOEmb,hOContact,hOLens⟩ := hNo.open_buffer
  obtain ⟨P₁,hP₁,hKP₁,hP₁O,hP₁c⟩ :=
    exists_open_between_and_isCompact_closure hNo.compact_collar hO hKO
  obtain ⟨P₂,hP₂,hP₁P₂,hP₂O,hP₂c⟩ :=
    exists_open_between_and_isCompact_closure hP₁c hO hP₁O
  let S := lensCoordinates
  let C := planeCoordinates ⁻¹' (lens \ P₂)
  let A := planeCoordinates ⁻¹' ((closure P₂ ∩ lens) \ P₁)
  let F := lensMovable (closure P₁)
  have hFP₁ : frontier lens ⊆ P₁ := hNo.frontier_in.trans (interior_subset.trans hKP₁)
  have hFP₂ : frontier lens ⊆ P₂ := hFP₁.trans (subset_closure.trans hP₁P₂)
  have hP₁sub : P₁ ⊆ O := subset_closure.trans hP₁O
  have hS : IsCompact S := compact_coordinate_preimage isCompact_lens
  have hC : IsCompact C := compact_coordinate_preimage (isCompact_lens.diff hP₂)
  have hCS : C ⊆ S := fun _ hz => hz.1
  have hA : IsCompact A :=
    compact_coordinate_preimage ((hP₂c.inter_right isClosed_lens).diff hP₁)
  have hCF : C ⊆ F := by
    intro z hz
    refine ⟨?_,fun hcl => hz.2 (hP₁P₂ hcl)⟩
    by_contra hn
    exact hz.2 (hFP₂ ⟨subset_closure hz.1,hn⟩)
  have hF : IsOpen F :=
    (isOpen_interior.preimage planeCoordinates.continuous).sdiff
      (isClosed_closure.preimage planeCoordinates.continuous)
  have hFF₀ : F ⊆ lensMovable K := fun _ hz =>
    ⟨hz.1,fun hk => hz.2 (subset_closure (hKP₁ hk))⟩
  let sheet := selectedOriginalSheet B k j
  have noOldHit (z : ℂ) (hz : planeCoordinates z ∈ O) (hL : planeCoordinates z ∈ lens)
      (hn : planeCoordinates z ∉ frontier lens) (b : Bool) (y : Sphere2) : γ z ≠ sheet b y := by
    intro he
    have hUnion : γ z ∈ range (B.d k) ∪ range (B.a j) := by
      cases b
      · exact Or.inl ⟨y,he.symm⟩
      · exact Or.inr ⟨y,he.symm⟩
    have hExact := (hOLens (planeCoordinates z) ⟨hz,hL⟩)
    rw [planeCoordinates.symm_apply_apply] at hExact
    exact hn (hExact.mp hUnion)
  have hAvoid (z : ℂ) (hz : z ∈ A) (b : Bool) (y : Sphere2) : γ z ≠ sheet b y :=
    noOldHit z (hP₂O hz.1.1) hz.1.2 (fun hfront => hz.2 (hFP₁ hfront)) b y
  obtain ⟨β,hβ,hβI,hβR,hβT,hβN,hFixed,hRel,hNewAvoid,hMix⟩ :=
    two_sphere_mixed_after_interior_replacement sheet hSheet.1 hSheet.2
      (h.smooth.continuous.comp planeCoordinates.continuous) hNo.smooth hNo.ambient_interior
      hS hC hCS hCF hF hFF₀ hA hNo.rank hNo.complementary hNo.triples_empty hAvoid hNo.relative
  have hHit (z : ℂ) (hz : z ∈ interiorLensCoordinates) (b : Bool) (y : Sphere2)
      (he : β z = sheet b y) : z ∈ C := by
    have hzL : planeCoordinates z ∈ lens := interior_subset hz
    by_contra hn
    have hQ : planeCoordinates z ∈ P₂ := by
      by_contra hQ
      exact hn ⟨hzL,hQ⟩
    by_cases hx : planeCoordinates z ∈ P₁
    · have hf : β z = γ z := hFixed (fun hm : z ∈ F => hm.2 (subset_closure hx))
      exact noOldHit z (hP₁sub hx) hzL (fun hb => hb.2 hz) b y (hf.symm.trans he)
    · exact hNewAvoid z ⟨⟨subset_closure hQ,hzL⟩,hx⟩ b y he
  have hKeep (z : Plane) (hz : z ∈ P₁) :
      β (planeCoordinates.symm z) = γ (planeCoordinates.symm z) := by
    apply hFixed
    intro hm
    apply hm.2
    change planeCoordinates (planeCoordinates.symm z) ∈ closure P₁
    rw [planeCoordinates.apply_symm_apply]
    exact subset_closure hz
  have hEmb : IsEmbedding (fun z : P₁ => β (planeCoordinates.symm z.val)) := by
    have he : (fun z : P₁ => β (planeCoordinates.symm z.val)) =
        fun z : P₁ => γ (planeCoordinates.symm z.val) := funext fun z => hKeep _ z.property
    rw [he]
    exact hOEmb.comp (IsEmbedding.inclusion hP₁sub)
  have hKEmb : IsClosedEmbedding (fun z : K => β (planeCoordinates.symm z.val)) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hNo.compact_collar
    have he := hEmb.comp (IsEmbedding.inclusion hKP₁)
    exact he.continuous.isClosedEmbedding he.injective
  have hPair := (finiteTransverseSelfPairsTarget_holds (T.N i 7) β hβ S hS hβR
    (fun z _ => hβI z) hβT).2
  refine ⟨β,⟨hβ,hβI,hβR,?_,hβT,hβN,no_three_lens_preimages_of_empty hβN,
    hPair.1,hPair.2.1,hPair.2.2,hNo.compact_collar,hNo.frontier_in,hNo.inside_collar,
    hNo.inside_original_room,hKEmb,?_,?_,?_,hRel,
    no_triples_homotopy_from_interior_filling h hβ hRel⟩,?_⟩
  · intro z hz
    apply rank_to_plane β hβ z
    apply hβR
    change planeCoordinates (planeCoordinates.symm z) ∈ lens
    rwa [planeCoordinates.apply_symm_apply]
  · refine ⟨P₁,hP₁,hKP₁,hP₁sub.trans hOV,
      (fun z hz => (hKeep z hz).trans (hOH (hP₁sub hz))),hEmb,?_,?_⟩
    · intro z hz
      rw [hKeep z hz]
      exact hOContact z (hP₁sub hz)
    · intro z hz
      rw [hKeep z hz.1]
      exact hOLens z ⟨hP₁sub hz.1,hz.2⟩
  · intro t
    exact (hKeep _ (hFP₁ ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)))).trans (hNo.lower_read t)
  · intro t
    exact (hKeep _ (hFP₁ ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)))).trans (hNo.upper_read t)
  · intro b
    have hf : (originalInteriorMixedPairs β (sheet b)).Finite := by
      apply (hMix b).2.subset
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact ⟨hHit x hx b y hy,hy⟩
    exact ⟨(fun x hx y he => (hMix b).1 x (hHit x hx b y he.symm) y he),
      hf,(hf.image Prod.fst).image β⟩

/-- The previously proved original whole-lens packet followed by the
selected-sphere relative mixed step. -/
theorem original_protected_mixed_transversality_holds {D' : C(Lens,T.N i 7)}
    {H d : Plane → T.N i 7} {W V : Set Plane} (h : ImmersedLensRead C₀ D' H W d V)
    (hSheet : SelectedSphereAdmission B k j) :
    letI := (T.Nsmooth i 7).charts
    ∃ (K : Set Plane) (β : ℂ → T.N i 7), NoSelfTriplesLensRead C₀ D' H W d V K β ∧
      ∀ b, OriginalInteriorMixedRead β (selectedOriginalSheet B k j b) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨K,γ,hγ⟩ := original_protected_no_self_triples_holds h
  obtain ⟨β,hβ,hMix⟩ := original_mixed_on_chosen_collar h hγ hSheet
  exact ⟨K,β,hβ,hMix⟩

end Poincare4D.H3.OriginalImmersedLens
