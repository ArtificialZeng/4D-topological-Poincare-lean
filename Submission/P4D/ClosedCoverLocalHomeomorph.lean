import Submission.P4D.Port436
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Constructions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function

namespace LashofRegularTimePasting

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict both source and target using the actual target preimage. -/
def preimageRestriction (f : X → Y) (K : Set Y) : (f ⁻¹' K) → K :=
  fun x => ⟨f x.val,x.property⟩

private theorem closed_complement_piece (f : X → Y) (K : Set Y) (hK : IsClosed K)
    (hf : IsOpenMap (preimageRestriction f K)) (U : Set X) (hU : IsOpen U) :
    IsClosed (K ∩ (f '' U)ᶜ) := by
  have he : (Subtype.val : K → Y) ''
      ((preimageRestriction f K '' ((Subtype.val : (f ⁻¹' K) → X) ⁻¹' U))ᶜ) =
      K ∩ (f '' U)ᶜ := by
    ext y
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.property,?_⟩
      rintro ⟨x,hx,hxy⟩
      apply hy
      refine ⟨⟨x,?_⟩,hx,Subtype.ext hxy⟩
      change f x ∈ K
      rw [hxy]
      exact y.property
    · rintro ⟨hy,hout⟩
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      rintro ⟨x,hx,heq⟩
      exact hout ⟨x.val,hx,congrArg (fun z : K => z.val) heq⟩
  rw [← he]
  exact hK.isClosedMap_subtype_val _
    (hf _ (hU.preimage continuous_subtype_val)).isClosed_compl

private theorem openMap_of_closed_cover (f : X → Y) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hcover : ∀ y, y ∈ K ∨ y ∈ L)
    (hfK : IsOpenMap (preimageRestriction f K))
    (hfL : IsOpenMap (preimageRestriction f L)) : IsOpenMap f := by
  intro U hU
  have he : (f '' U)ᶜ = (K ∩ (f '' U)ᶜ) ∪ (L ∩ (f '' U)ᶜ) := by
    ext y
    constructor
    · intro hy
      rcases hcover y with h | h
      · exact Or.inl ⟨h,hy⟩
      · exact Or.inr ⟨h,hy⟩
    · rintro (hy | hy) <;> exact hy.2
  apply isClosed_compl_iff.mp
  rw [he]
  exact (closed_complement_piece f K hK hfK U hU).union
    (closed_complement_piece f L hL hfL U hU)

private theorem local_branch_inj (f : X → Y) (hc : Continuous f) (K : Set Y)
    (hK : IsClosed K) (hf : IsLocalHomeomorph (preimageRestriction f K)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f (U ∩ f ⁻¹' K) := by
  by_cases hx : f x ∈ K
  · obtain ⟨V,hV,hxV,hVi⟩ := hf.isLocallyInjective ⟨x,hx⟩
    obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
    refine ⟨U,hU,hxV,?_⟩
    intro y hy z hz he
    exact congrArg (fun u : f ⁻¹' K => u.val)
      (hVi (show (⟨y,hy.2⟩ : f ⁻¹' K) ∈ Subtype.val ⁻¹' U from hy.1)
        (show (⟨z,hz.2⟩ : f ⁻¹' K) ∈ Subtype.val ⁻¹' U from hz.1) (Subtype.ext he))
  · refine ⟨(f ⁻¹' K)ᶜ,(hK.preimage hc).isOpen_compl,hx,?_⟩
    intro y hy z _ _
    exact False.elim (hy.1 hy.2)

/-- Actual closed-cover descent of local homeomorphisms. The source pieces are
PREIMAGES of the two closed target pieces, preventing cross-piece collisions. -/
theorem localHomeomorph_of_closed_cover (f : X → Y) (hc : Continuous f)
    (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (hcover : ∀ y, y ∈ K ∨ y ∈ L)
    (hfK : IsLocalHomeomorph (preimageRestriction f K))
    (hfL : IsLocalHomeomorph (preimageRestriction f L)) : IsLocalHomeomorph f := by
  have ho := openMap_of_closed_cover f K L hK hL hcover hfK.isOpenMap hfL.isOpenMap
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨U,hU,hxU,hUi⟩ := local_branch_inj f hc K hK hfK x
  obtain ⟨V,hV,hxV,hVi⟩ := local_branch_inj f hc L hL hfL x
  refine ⟨U ∩ V,(hU.inter hV).mem_nhds ⟨hxU,hxV⟩,
    .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_
      (ho.comp (hU.inter hV).isOpenMap_subtype_val)⟩
  intro y z he
  change f y.val = f z.val at he
  apply Subtype.ext
  rcases hcover (f y.val) with hy | hy
  · exact hUi ⟨y.property.1,hy⟩ ⟨z.property.1,(show f z.val ∈ K from he ▸ hy)⟩ he
  · exact hVi ⟨y.property.2,hy⟩ ⟨z.property.2,(show f z.val ∈ L from he ▸ hy)⟩ he

end LashofRegularTimePasting
