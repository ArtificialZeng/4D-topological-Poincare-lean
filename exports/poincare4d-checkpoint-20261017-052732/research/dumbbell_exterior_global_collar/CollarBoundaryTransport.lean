import Poincare4D.CompactCollaring

/-! Literal transport of whole closed local collar patches along a boundary
homeomorphism, followed by the proved compact Connelly construction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CollarBoundaryTransport
open Set Topology unitInterval
open ConnellyCollaring
variable {B C X : Type*} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X]

/-- The homeomorphism transports the whole closure, including every edge. -/
def closureCoordinates (e:B≃ₜC) (U:Set B) : closure U ≃ₜ closure (e '' U) :=
  (e.isEmbedding.homeomorphImage (closure U)).trans (Homeomorph.setCongr (e.image_closure U))

@[simp] theorem closureCoordinates_value (e:B≃ₜC) (U:Set B) (p:closure U) :
    (closureCoordinates e U p:C)=e p.val := rfl

theorem closureCoordinates_symm_value (e:B≃ₜC) (U:Set B) (q:closure (e '' U)) :
    e ((closureCoordinates e U).symm q).val=q.val :=
  congrArg Subtype.val ((closureCoordinates e U).apply_symm_apply q)

theorem closureCoordinates_mem_iff (e:B≃ₜC) (U:Set B) (p:closure U) :
    (closureCoordinates e U p).val∈e '' U ↔ p.val∈U := by
  constructor
  · rintro ⟨b,hb,he⟩
    have he':b=p.val:=e.injective he
    exact he' ▸ hb
  · intro hp
    exact ⟨p.val,hp,rfl⟩

/-- Coordinates from the new closed base patch to the original one;
time is unchanged on the entire interval. -/
def parameterCoordinates (e:B≃ₜC) (U:Set B) :
    closure (e '' U)×I ≃ₜ closure U×I :=
  (closureCoordinates e U).symm.prodCongr (Homeomorph.refl I)

def localMap (e:B≃ₜC) (U:Set B) (h:C(closure U×I,X)) :
    C(closure (e '' U)×I,X) :=
  h.comp ⟨parameterCoordinates e U,(parameterCoordinates e U).continuous⟩

@[simp] theorem localMap_value (e:B≃ₜC) (U:Set B) (h:C(closure U×I,X))
    (p:closure (e '' U)×I) :
    localMap e U h p=h ((closureCoordinates e U).symm p.1,p.2) := rfl

/-- The image of the whole initial strip is literally unchanged by
boundary-coordinate transport. -/
theorem localMap_initial_image (e:B≃ₜC) (U:Set B) (h:C(closure U×I,X)) :
    localMap e U h '' {p | p.1.val∈e '' U ∧ (p.2:ℝ)<1}=
      h '' {p | p.1.val∈U ∧ (p.2:ℝ)<1} := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,ht⟩,rfl⟩
    refine ⟨((closureCoordinates e U).symm p.1,p.2),⟨?_,ht⟩,rfl⟩
    have he:closureCoordinates e U ((closureCoordinates e U).symm p.1)=p.1:=
      (closureCoordinates e U).apply_symm_apply p.1
    exact (closureCoordinates_mem_iff e U _).mp (he.symm ▸ hp)
  · rintro ⟨p,⟨hp,ht⟩,rfl⟩
    refine ⟨(closureCoordinates e U p.1,p.2),⟨?_,ht⟩,?_⟩
    · exact (closureCoordinates_mem_iff e U p.1).mpr hp
    · change h ((closureCoordinates e U).symm (closureCoordinates e U p.1),p.2)=h p
      rw [Homeomorph.symm_apply_apply]

/-- Exact local data over an embedded original boundary are converted
to Connelly's literal-subset convention. -/
theorem hasLocalCollar_range (j:C(B,X)) (hj:IsClosedEmbedding j) (U:Set B)
    (h:C(closure U×I,X)) (hinj:Function.Injective h)
    (hzero:∀q:closure U,h (q,0)=j q.val)
    (hboundary:∀p:closure U×I,h p∈range j↔p.2=0)
    (hopen:IsOpen (h '' {p | p.1.val∈U ∧ (p.2:ℝ)<1})) :
    HasLocalCollar (range j) (hj.isEmbedding.toHomeomorph '' U) := by
  let e:B≃ₜrange j:=hj.isEmbedding.toHomeomorph
  refine ⟨localMap e U h,?_,?_,?_,?_⟩
  · intro q
    rw [localMap_value,hzero]
    exact congrArg Subtype.val (closureCoordinates_symm_value e U q)
  · exact hinj.comp (parameterCoordinates e U).injective
  · intro p
    exact hboundary ((closureCoordinates e U).symm p.1,p.2)
  · change IsOpen (localMap e U h '' {p | p.1.val∈e '' U ∧ (p.2:ℝ)<1})
    rw [localMap_initial_image]
    exact hopen

/-- Precomposition by a boundary homeomorphism preserves the entire
initial-strip image, with no restriction on the base parameter. -/
theorem image_initial_baseHomeomorph (e:B≃ₜC) (h:C(C×I,X)) :
    (h.comp ⟨e.prodCongr (Homeomorph.refl I),(e.prodCongr (Homeomorph.refl I)).continuous⟩) ''
      {p:B×I | (p.2:ℝ)<1} = h '' {p:C×I | (p.2:ℝ)<1} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(e p.1,p.2),hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨(e.symm p.1,p.2),hp,?_⟩
    change h (e (e.symm p.1),p.2)=h p
    rw [Homeomorph.apply_symm_apply]

/-- Actual parameterized local collars produce an actual global collar,
retaining the original embedding j point by point. -/
theorem exists_global_collar (j:C(B,X)) (hj:IsClosedEmbedding j)
    [CompactSpace B] [CompactSpace X] [T2Space X]
    (hloc:∀b:B,∃U:Set B,IsOpen U ∧ b∈U ∧
      ∃h:C(closure U×I,X),IsClosedEmbedding h ∧
        (∀q:closure U,h (q,0)=j q.val) ∧
        (∀p:closure U×I,h p∈range j↔p.2=0) ∧
        IsOpen (h '' {p | p.1.val∈U ∧ (p.2:ℝ)<1})) :
    ∃c:C(B×I,X),IsClosedEmbedding c ∧
      (∀b:B,c (b,0)=j b) ∧
      (∀p:B×I,c p∈range j↔p.2=0) ∧
      IsOpen (c '' {p:B×I | (p.2:ℝ)<1}) := by
  let e:B≃ₜrange j:=hj.isEmbedding.toHomeomorph
  let :CompactSpace (range j):=isCompact_iff_compactSpace.mp (isCompact_range j.continuous)
  have hloc':∀q:range j,∃U:Set (range j),IsOpen U ∧ q∈U ∧ HasLocalCollar (range j) U:=by
    intro q
    obtain ⟨U,hU,hq,h,hh,hzero,hboundary,hopen⟩:=hloc (e.symm q)
    refine ⟨e '' U,e.isOpenMap U hU,⟨e.symm q,hq,e.apply_symm_apply q⟩,?_⟩
    exact hasLocalCollar_range j hj U h hh.injective hzero hboundary hopen
  obtain ⟨c,hc,hzero,hboundary,hopen⟩:=ConnellyCollaring.exists_compact_collar (range j) hloc'
  let c':C(B×I,X):=c.comp
    ⟨e.prodCongr (Homeomorph.refl I),(e.prodCongr (Homeomorph.refl I)).continuous⟩
  refine ⟨c',hc.comp (e.prodCongr (Homeomorph.refl I)).isClosedEmbedding,?_,?_,?_⟩
  · intro b
    exact hzero (e b)
  · intro p
    exact hboundary (e p.1,p.2)
  · change IsOpen ((c.comp _ ) '' {p:B×I | (p.2:ℝ)<1})
    rw [image_initial_baseHomeomorph]
    exact hopen

end Poincare4D.CollarBoundaryTransport
