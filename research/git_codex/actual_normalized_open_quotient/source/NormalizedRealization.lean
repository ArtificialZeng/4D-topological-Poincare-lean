import NormalizedRelationTransport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec ActualPrescribedQuotientNextSpec
open ActualRelativeGermPlumbing ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy ActualGlobalPlumbingPasting

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Internal transport lemma. The raw theorem later produces K and the original
quotient realization; they are not remaining success inputs of that theorem. -/
theorem realization_from_original (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ)
    (haxis:∀z,K (z,0)=(z,0))
    (hfront:∀z∈frontier S,∀w:ℂ,K (z,w)=(z,w))
    (hΩ:IsOpen Ω) (hSΩ:S⊆Ω) (hΩT:Ω⊆Tn.omega) (hr:0<r)
    (hkernel:∀p q:OpenParameters Ω r,
      (nonlinearPlumbingSetoid Tn P J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val)
    (hopen:IsOpen (Tn.H '' OpenParameters Ω r))
    (hcontains:d '' S⊆Tn.H '' OpenParameters Ω r)
    (E:NonlinearPlumbingQuotient Tn P J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r))
    (hE:∀p:OpenParameters Ω r,(E (Quotient.mk _ p)).val=Tn.H p.val)
    (hfrontier:∀p q:OpenParameters Ω r,p.val.1∈frontier S→
      (Quotient.mk (nonlinearPlumbingSetoid Tn P J Ω r) p=Quotient.mk _ q ↔ p=q)) :
    Nonempty (NormalizedRealization Tn P J K Ω r) := by
  let Q := quotientTransport Tn P J K Ω r
  let E' := Q.trans E
  have hforward (p:pulledParameters K Ω r) :
      (E' (Quotient.mk _ p)).val=Tn.H (K p.val) := by
    exact hE ⟨K p.val,p.property⟩
  have hKfront (p:ℂ × ℂ) (hp:p.1∈frontier S) : K p=p := hfront p.1 hp p.2
  refine ⟨{
    open_domain := (hΩ.prod isOpen_ball).preimage K.continuous
    zero_mem := ?_
    image_eq := pulled_image_eq Tn K Ω r
    open_image := ?_
    original_disk := ?_
    toOriginal := Q
    original_mark := quotientTransport_mk Tn P J K Ω r
    original_inverse := quotientTransport_symm_mk Tn P J K Ω r
    E := E'
    forward := hforward
    inverse := ?_
    kernel := ?_
    zero_mark := ?_
    frontier_mark := ?_
    frontier_no_extra := ?_ }⟩
  · intro z hz
    change K (z,0)∈OpenParameters Ω r
    rw [haxis]
    exact ⟨hSΩ hz,mem_ball_self hr⟩
  · rw [pulled_image_eq]
    exact hopen
  · rw [pulled_image_eq]
    exact hcontains
  · intro y p hp
    have he : E' (Quotient.mk _ p)=y := Subtype.ext ((hforward p).trans hp)
    exact (congrArg E'.symm he).symm.trans (E'.symm_apply_apply _)
  · intro p q
    exact (normalized_relation_iff Tn P J K Ω r p q).trans
      (hkernel (parametersHomeomorph K Ω r p) (parametersHomeomorph K Ω r q))
  · intro p hp
    rw [hforward]
    have he : p.val=(p.val.1,0) := Prod.ext rfl hp
    have hk : K p.val=p.val := by rw [he,haxis]
    rw [hk,he]
    apply Tn.zero
    apply hΩT
    have hm := p.property
    change K p.val∈OpenParameters Ω r at hm
    rw [hk] at hm
    exact hm.1
  · intro p hp
    rw [hforward,hKfront p.val hp]
  · intro p q hp
    constructor
    · intro he
      have hq := congrArg Q he
      change Quotient.mk (nonlinearPlumbingSetoid Tn P J Ω r) ⟨K p.val,p.property⟩=Quotient.mk _ ⟨K q.val,q.property⟩ at hq
      have hh : (K p.val).1∈frontier S := by rw [hKfront p.val hp];exact hp
      have hs := (hfrontier ⟨K p.val,p.property⟩ ⟨K q.val,q.property⟩ hh).mp hq
      exact Subtype.ext (K.injective (congrArg Subtype.val hs))
    · rintro rfl
      rfl

end Poincare4D.ActualNormalizedOpenQuotient
