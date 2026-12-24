import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.MicrobundleGerms
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.LocallyFiniteGermPasting

noncomputable section

/-! Actual representatives of Milnor's bundle map-germs. A representative is
defined near the entire section, covers a specified base map, and is injective
within each fibre. It is not assumed to be a local homeomorphism. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
open Set Topology
open scoped ContinuousMap

variable {E B B' B'' T T' T'' : Type*}
  [TopologicalSpace E] [Zero E]
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace T'']

/-- A chosen representative, not a quotient by equality of germs. Shrinking its
source is allowed and does not change its section or underlying base map. -/
structure BundleMapRepresentative (ξ : Microbundle E B T)
    (η : Microbundle E B' T') (f : C(B, B')) where
  source : Set T
  open_source : IsOpen source
  section_mem_source : ∀ b, ξ.sectionMap b ∈ source
  toFun : T → T'
  continuousOn_toFun : ContinuousOn toFun source
  map_section : ∀ b, toFun (ξ.sectionMap b) = η.sectionMap (f b)
  projection_eq : ∀ z ∈ source, η.projection (toFun z) = f (ξ.projection z)
  fibre_injective : ∀ b, InjOn toFun (source ∩ ξ.projection ⁻¹' {b})

namespace BundleMapRepresentative
variable {ξ : Microbundle E B T} {η : Microbundle E B' T'}
  {ζ : Microbundle E B'' T''} {f : C(B, B')} {g : C(B', B'')}

def identity (ξ : Microbundle E B T) :
    BundleMapRepresentative ξ ξ (ContinuousMap.id B) where
  source := univ
  open_source := isOpen_univ
  section_mem_source _ := mem_univ _
  toFun := id
  continuousOn_toFun := continuous_id.continuousOn
  map_section _ := rfl
  projection_eq _ _ := rfl
  fibre_injective _ := Function.injective_id.injOn

def restrict (F : BundleMapRepresentative ξ η f) (U : Set T)
    (hU : IsOpen U) (hsub : U ⊆ F.source)
    (hs : ∀ b, ξ.sectionMap b ∈ U) : BundleMapRepresentative ξ η f where
  source := U
  open_source := hU
  section_mem_source := hs
  toFun := F.toFun
  continuousOn_toFun := F.continuousOn_toFun.mono hsub
  map_section := F.map_section
  projection_eq z hz := F.projection_eq z (hsub hz)
  fibre_injective b := (F.fibre_injective b).mono (inter_subset_inter_left _ hsub)

/-- Composition really shrinks the source so every intermediate representative
is defined. Fibrewise injectivity does not require an injective base map. -/
def comp (G : BundleMapRepresentative η ζ g) (F : BundleMapRepresentative ξ η f) :
    BundleMapRepresentative ξ ζ (g.comp f) where
  source := F.source ∩ F.toFun ⁻¹' G.source
  open_source := F.continuousOn_toFun.isOpen_inter_preimage F.open_source G.open_source
  section_mem_source b := ⟨F.section_mem_source b,
    by change F.toFun (ξ.sectionMap b) ∈ G.source
       rw [F.map_section]
       exact G.section_mem_source (f b)⟩
  toFun := G.toFun ∘ F.toFun
  continuousOn_toFun := G.continuousOn_toFun.comp
    (F.continuousOn_toFun.mono inter_subset_left) (fun _ h ↦ h.2)
  map_section b := by simp only [Function.comp_apply, F.map_section, G.map_section,
    ContinuousMap.comp_apply]
  projection_eq z hz := (G.projection_eq _ hz.2).trans (congrArg g (F.projection_eq z hz.1))
  fibre_injective b := by
    intro x hx y hy he
    apply F.fibre_injective b ⟨hx.1.1, hx.2⟩ ⟨hy.1.1, hy.2⟩
    apply G.fibre_injective (f b) ⟨hx.1.2, ?_⟩ ⟨hy.1.2, ?_⟩ he
    · simp only [mem_preimage, mem_singleton_iff, F.projection_eq x hx.1.1,
        show ξ.projection x = b from hx.2]
    · simp only [mem_preimage, mem_singleton_iff, F.projection_eq y hy.1.1,
        show ξ.projection y = b from hy.2]

theorem injOn_of_injective_base (F : BundleMapRepresentative ξ η f)
    (hf : Function.Injective f) : InjOn F.toFun F.source := by
  intro x hx y hy he
  have hbase : ξ.projection x = ξ.projection y := hf (by
    rw [← F.projection_eq x hx, ← F.projection_eq y hy, he])
  exact F.fibre_injective (ξ.projection x) ⟨hx, rfl⟩ ⟨hy, hbase.symm⟩ he

end BundleMapRepresentative

/-- Existing germ equivalences supply genuine bundle-map representatives. -/
def GermEquiv.toBundleMapRepresentative {ξ : Microbundle E B T}
    {η : Microbundle E B T'} (F : GermEquiv ξ η) :
    BundleMapRepresentative ξ η (ContinuousMap.id B) where
  source := F.chart.source
  open_source := F.chart.open_source
  section_mem_source := F.section_mem_source
  toFun := F.chart
  continuousOn_toFun := F.chart.continuousOn
  map_section := F.map_section
  projection_eq := F.projection_eq
  fibre_injective _ := F.chart.injOn.mono inter_subset_left

namespace BundleMapRepresentative

/-- Once actual openness has been proved, an identity-base representative is
an equivalence of germs. Openness is an explicit residual input here; Milnor
6.4 must provide it for Euclidean fibres. -/
def toGermEquivOfOpen {ξ : Microbundle E B T} {η : Microbundle E B T'}
    (F : BundleMapRepresentative ξ η (ContinuousMap.id B))
    (ho : IsOpenMap (F.source.domRestrict F.toFun)) : GermEquiv ξ η := by
  classical
  by_cases hT : IsEmpty T
  · letI := hT
    letI : IsEmpty B := (ξ.sectionMap : B → T).isEmpty
    letI : IsEmpty T' := (η.projection : T' → B).isEmpty
    exact { chart := Homeomorph.empty.toOpenPartialHomeomorph
            section_mem_source := fun b ↦ isEmptyElim b
            map_section := fun b ↦ isEmptyElim b
            projection_eq := fun z ↦ isEmptyElim z }
  · letI : Nonempty T := not_isEmpty_iff.mp hT
    let e := (F.injOn_of_injective_base Function.injective_id).toPartialEquiv F.toFun F.source
    exact { chart := OpenPartialHomeomorph.ofContinuousOpenRestrict e
              F.continuousOn_toFun ho F.open_source
            section_mem_source := F.section_mem_source
            map_section := F.map_section
            projection_eq := F.projection_eq }

/-- Milnor 6.6 at the level of actual representatives. The common open source
and continuous global map are produced from the closed-cover data. All section,
projection and fibre-injectivity properties are inherited on the same source. -/
theorem exists_pasting {ι : Type*} (ξ : Microbundle E B T)
    (η : Microbundle E B' T') (f : C(B, B'))
    (C : ι → Set B) (hC : ∀ i, IsClosed (C i)) (hfin : LocallyFinite C)
    (hcover : ⋃ i, C i = univ)
    (V : ι → Set T) (hV : ∀ i, IsOpen (V i))
    (hsV : ∀ i b, b ∈ C i → ξ.sectionMap b ∈ V i)
    (W : ι → ι → Set T) (hW : ∀ i j, IsOpen (W i j))
    (hsW : ∀ i j b, b ∈ C i → b ∈ C j → ξ.sectionMap b ∈ W i j)
    (F : ι → T → T')
    (hF : ∀ i, ContinuousOn (F i) (ξ.projection ⁻¹' C i ∩ V i))
    (hFs : ∀ i b, b ∈ C i → F i (ξ.sectionMap b) = η.sectionMap (f b))
    (hFp : ∀ i z, ξ.projection z ∈ C i → z ∈ V i →
      η.projection (F i z) = f (ξ.projection z))
    (hFi : ∀ i b, b ∈ C i → InjOn (F i) (V i ∩ ξ.projection ⁻¹' {b}))
    (heq : ∀ i j z, ξ.projection z ∈ C i → ξ.projection z ∈ C j →
      z ∈ V i → z ∈ V j → z ∈ W i j → F i z = F j z) :
    ∃ G : BundleMapRepresentative ξ η f,
      ∀ i z, z ∈ G.source → ξ.projection z ∈ C i → G.toFun z = F i z := by
  classical
  obtain ⟨U, hU, hsU, hUV, _hUW, G, hG⟩ :=
    MicrobundleHomotopy.exists_continuous_section_germ_pasting
      ξ.projection ξ.sectionMap ξ.projection.continuous ξ.projection_section
      C hC hfin hcover V hV hsV W hW hsW F hF heq
  let g : T → T' := fun z ↦ if hz : z ∈ U then G ⟨z, hz⟩
    else η.sectionMap (f (ξ.projection z))
  have hg (z : U) : g z.val = G z := by simp only [g, dite_eq_left z.property]
  have hgF (i : ι) (z : T) (hz : z ∈ U) (hzi : ξ.projection z ∈ C i) :
      g z = F i z := (hg ⟨z, hz⟩).trans (hG i ⟨z, hz⟩ hzi)
  have hc : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr (fun z ↦ (hg z).symm)
  let R : BundleMapRepresentative ξ η f :=
    { source := U
      open_source := hU
      section_mem_source := hsU
      toFun := g
      continuousOn_toFun := hc
      map_section := by
        intro b
        obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover b
        exact (hgF i (ξ.sectionMap b) (hsU b)
          (by simpa only [ξ.projection_section] using hi)).trans (hFs i b hi)
      projection_eq := by
        intro z hz
        obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover (ξ.projection z)
        rw [hgF i z hz hi]
        exact hFp i z hi (hUV i z hz hi)
      fibre_injective := by
        intro b x hx y hy hxy
        obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover b
        have hxi : ξ.projection x ∈ C i := by rwa [show ξ.projection x = b from hx.2]
        have hyi : ξ.projection y ∈ C i := by rwa [show ξ.projection y = b from hy.2]
        exact hFi i b hi ⟨hUV i x hx.1 hxi, hx.2⟩ ⟨hUV i y hy.1 hyi, hy.2⟩
          ((hgF i x hx.1 hxi).symm.trans (hxy.trans (hgF i y hy.1 hyi))) }
  exact ⟨R, hgF⟩

end BundleMapRepresentative
end PunctureSmoothing.Microbundle
