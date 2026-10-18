import OuterAnnulus

/-! Attach the actual radial annulus to the entire constructed page.
The exact cross fibers are proved. This is an embedding of the specified
adjunction, not yet a local-flatness or compressed-disk theorem. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CassonOuterAnnulus
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open Round4ActualOutsidePage Round4ActualLocalPage

def annulusPort (z : OuterCircle) : RadialAnnulus := (z,0)

def pageOuterPort (negative : Bool) (z : OuterCircle) : PageDomain negative :=
  adjunctionLower (i := pagePorts negative) basePorts (outerBase z)

abbrev ExtendedPageDomain (negative : Bool) :=
  AdjunctionSpace annulusPort (pageOuterPort negative)

variable (negative : Bool) (f : C(outsideBase,Circle))
  (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a)

theorem pageEmbedding_outerPort (z : OuterCircle) :
    pageEmbedding negative f hf (pageOuterPort negative z) =
      outsideGraph negative f (outerBase z) := rfl

/-- The two whole pieces meet exactly along the intended outer graph circle. -/
theorem annulus_page_cross_fiber (p : RadialAnnulus) (q : PageDomain negative) :
    radialAnnulus negative f p = pageEmbedding negative f hf q ↔
      ∃ z : OuterCircle, annulusPort z = p ∧ pageOuterPort negative z = q := by
  constructor
  · intro he
    have hm : radialAnnulus negative f p ∈ range (pageEmbedding negative f hf) := ⟨q,he.symm⟩
    rw [range_pageEmbedding] at hm
    rcases hm with ⟨a,ha⟩ | ⟨z,hz⟩
    · exact (radialAnnulus_ne_localPage negative f p a ha.symm).elim
    · obtain ⟨ht,hbase⟩ := (radialAnnulus_outsideGraph_iff negative f p z).mp hz.symm
      refine ⟨p.1,Prod.ext rfl ht.symm,?_⟩
      apply (pageEmbedding_isClosedEmbedding negative f hf).injective
      rw [pageEmbedding_outerPort,hbase]
      exact hz.trans he
  · rintro ⟨z,rfl,rfl⟩
    rw [pageEmbedding_outerPort]
    exact radialAnnulus_zero negative f z

private def extendedRep :
    C(RadialAnnulus ⊕ PageDomain negative,BoundarySpace negative) :=
  ⟨Sum.elim (radialAnnulus negative f) (pageEmbedding negative f hf),
    Continuous.sumElim (radialAnnulus negative f).continuous
      (pageEmbedding negative f hf).continuous⟩

private def extendedHomeomorph :
    ExtendedPageDomain negative ≃ₜ range (extendedRep negative f hf) := by
  let F : RadialAnnulus ⊕ PageDomain negative → range (extendedRep negative f hf) :=
    fun p => ⟨extendedRep negative f hf p,mem_range_self p⟩
  have hF : Continuous F := (extendedRep negative f hf).continuous.subtype_mk _
  have hq : IsQuotientMap F := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨z,p,rfl⟩; exact ⟨p,rfl⟩) hF
  exact adjunctionHomeomorphOfFibers annulusPort (pageOuterPort negative) F hq
    (fun _ _ he => (radialAnnulus_isClosedEmbedding negative f).injective
      (congrArg Subtype.val he))
    (fun x y he => (pageEmbedding_isClosedEmbedding negative f hf).injective
      (show pageEmbedding negative f hf x = pageEmbedding negative f hf y from
        congrArg (fun z : range (extendedRep negative f hf) => (z : BoundarySpace negative)) he))
    (fun p q => by
      constructor
      · intro he
        exact (annulus_page_cross_fiber negative f hf p q).mp (congrArg Subtype.val he)
      · intro he
        exact Subtype.ext ((annulus_page_cross_fiber negative f hf p q).mpr he))

def extendedPageEmbedding : C(ExtendedPageDomain negative,BoundarySpace negative) :=
  ⟨fun p => (extendedHomeomorph negative f hf p : BoundarySpace negative),
    continuous_subtype_val.comp (extendedHomeomorph negative f hf).continuous⟩

theorem extendedPageEmbedding_isClosedEmbedding :
    IsClosedEmbedding (extendedPageEmbedding negative f hf) :=
  (isCompact_range (extendedRep negative f hf).continuous).isClosed.isClosedEmbedding_subtypeVal.comp
    (extendedHomeomorph negative f hf).isClosedEmbedding

theorem extendedPageEmbedding_annulus (p : RadialAnnulus) :
    extendedPageEmbedding negative f hf
      (adjunctionCell annulusPort (pageOuterPort negative) p) = radialAnnulus negative f p := rfl

theorem extendedPageEmbedding_page (q : PageDomain negative) :
    extendedPageEmbedding negative f hf
      (adjunctionLower (i := annulusPort) (pageOuterPort negative) q) =
      pageEmbedding negative f hf q := rfl

theorem range_extendedPageEmbedding :
    range (extendedPageEmbedding negative f hf) =
      range (radialAnnulus negative f) ∪ range (pageEmbedding negative f hf) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := (extendedHomeomorph negative f hf p).property
    cases q with
    | inl q => exact Or.inl ⟨q,hq⟩
    | inr q => exact Or.inr ⟨q,hq⟩
  · rintro (⟨p,rfl⟩ | ⟨q,rfl⟩)
    · exact ⟨adjunctionCell annulusPort (pageOuterPort negative) p,rfl⟩
    · exact ⟨adjunctionLower (i := annulusPort) (pageOuterPort negative) q,rfl⟩

/-- The new outer end is precisely the original attaching core, pointwise
in its original coordinates. No phase normalization or framing is assumed. -/
theorem extendedPageEmbedding_core (z : OuterCircle) :
    (extendedPageEmbedding negative f hf
      (adjunctionCell annulusPort (pageOuterPort negative) (z,1)) : Space negative) =
      outerMark negative (z,⟨0,by simp [normalRadius]⟩) :=
  radialAnnulus_one negative f z

/-- Pullback by the actual supported tube normalization preserves every
point of the added annulus, since its entire image lies in the fixed collar. -/
theorem supported_symm_fixes_annulus (H : BoundarySpace negative ≃ₜ BoundarySpace negative)
    (hH : ∀ x : BoundarySpace negative,
      (x : Space negative) ∈ range (GlobalPlumbingCollar.collar negative) → H x = x)
    (p : RadialAnnulus) : H.symm (radialAnnulus negative f p) = radialAnnulus negative f p := by
  apply H.injective
  rw [H.apply_symm_apply,hH _ (radialAnnulus_in_collar negative f p)]

end Poincare4D.CassonOuterAnnulus
