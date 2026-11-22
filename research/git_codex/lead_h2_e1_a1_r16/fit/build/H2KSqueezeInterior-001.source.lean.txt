import H2KRawFaces

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

theorem open_image_in_open_range {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsEmbedding f) {S : Set A} {V : Set B}
    (hS : IsOpen S) (hV : IsOpen V) (hVr : V ⊆ range f) (hSV : f '' S ⊆ V) :
    IsOpen (f '' S) := by
  obtain ⟨T,hT,hST⟩ := hf.isInducing.isOpen_iff.mp hS
  have he : f '' S = T ∩ V := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,hSV (mem_image_of_mem _ hz)⟩
      rwa [← hST] at hz
    · rintro ⟨hx,hxV⟩
      obtain ⟨q,rfl⟩ := hVr hxV
      have hs : q ∈ S := by rw [← hST]; exact hx
      exact mem_image_of_mem _ hs
  rw [he]
  exact hT.inter hV

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def cylinderCoords (x : W U) : P × ℝ := (x.val.1,level U x)

theorem cylinderCoords_embedding : IsEmbedding (cylinderCoords (U := U)) :=
  (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal (p := (· ∈ Icc (0:ℝ) 1)))).comp IsEmbedding.subtypeVal

theorem cylinderCoords_has_middle :
    (univ : Set P) ×ˢ Ioo (0:ℝ) 1 ⊆ range (cylinderCoords (U := U)) := by
  rintro ⟨p,t⟩ ⟨_,h⟩
  exact ⟨⟨(p,⟨t,h.1.le,h.2.le⟩),Or.inl h.2⟩,rfl⟩

theorem smoothTrack_interior (O : AnchoredOutput seed) (i : ℕ)
    {S : Set (W U)} (hS : S ⊆ whole O i) {x : S}
    (hx : x.val ∈ interior S) (hl : level U x.val ∈ Ioo (0:ℝ) 1) :
    smoothTrack O i (1,⟨x.val,hS x.property⟩) ∈ interior (smoothImage O i hS) := by
  let c := cylinderCoords (U := U)
  let G := interior S ∩ level U ⁻¹' Ioo (0:ℝ) 1
  let E : (P × ℝ) ≃ₜ (P × ℝ) :=
    (Homeomorph.refl P).prodCongr (squeezeIso (squeezeScale_pos O i)).toHomeomorph
  have hG : IsOpen G := isOpen_interior.inter (isOpen_Ioo.preimage (continuous_level U))
  have hG' : IsOpen (c '' G) := open_image_in_open_range cylinderCoords_embedding hG
    (isOpen_univ.prod isOpen_Ioo) cylinderCoords_has_middle (by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨mem_univ _,hp.2⟩)
  let D : Set (W U) := c ⁻¹' (E '' (c '' G))
  have hD : IsOpen D := ((E.isOpenMap _ hG')).preimage cylinderCoords_embedding.continuous
  have he (p : whole O i) : c (smoothTrack O i (1,p)) = E (c p.val) := by
    apply Prod.ext
    · rfl
    · exact smoothTrack_finish_level O i p
  have hs : D ⊆ smoothImage O i hS := by
    rintro y ⟨_,⟨p,hp,rfl⟩,hy⟩
    have hpS := interior_subset hp.1
    refine ⟨⟨p,hpS⟩,cylinderCoords_embedding.injective ?_⟩
    change c (smoothTrack O i (1,⟨p,hS hpS⟩)) = c y
    rwa [he]
  refine (interior_maximal hs hD) ?_
  change c (smoothTrack O i (1,⟨x.val,hS x.property⟩)) ∈ E '' (c '' G)
  rw [he]
  exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hx,hl⟩)

end Poincare4D.H2K
