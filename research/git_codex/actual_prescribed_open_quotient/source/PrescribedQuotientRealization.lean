import PrescribedQuotientKernel
import Mathlib.Topology.Constructions
import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedQuotientNextSpec ActualPrescribedGlobalCollisions ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

variable {P : IsolatedDoublePointPacket d S} {δ ρ : ℝ}

/-- Descend the SAME actual map through the explicit generated relation.
Openness comes from local diffeomorphisms on the full open domain. -/
theorem actual_open_quotient_realization (Tn : PrescribedThickening d S O u)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (r : ℝ)
    (hl : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ Tn.H (OpenParameters Ω r))
    (hkernel : ∀ p q : OpenParameters Ω r,
      (nonlinearPlumbingSetoid Tn P J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val) :
    IsOpen (Tn.H '' OpenParameters Ω r) ∧
      ∃ E : NonlinearPlumbingQuotient Tn P J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r),
        (∀ p : OpenParameters Ω r,(E (Quotient.mk _ p)).val=Tn.H p.val) ∧
        (∀ y : Tn.H '' OpenParameters Ω r,∀ p : OpenParameters Ω r,
          Tn.H p.val=y.val → E.symm y=Quotient.mk _ p) := by
  letI : Setoid (OpenParameters Ω r) := nonlinearPlumbingSetoid Tn P J Ω r
  let f₀ : OpenParameters Ω r → X := fun p=>Tn.H p.val
  have hv : IsLocalHomeomorph (Subtype.val : OpenParameters Ω r → Ambient) :=
    (hΩ.prod isOpen_ball).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hc : IsLocalHomeomorphOn (Tn.H ∘ (Subtype.val : OpenParameters Ω r → Ambient)) univ :=
    hl.isLocalHomeomorphOn.comp hv.isLocalHomeomorphOn (fun x _=>x.property)
  have hf₀ : IsLocalHomeomorph f₀ := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hc
  have hrange : range f₀=Tn.H '' OpenParameters Ω r := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  have hopen : IsOpen (Tn.H '' OpenParameters Ω r) := hrange ▸ hf₀.isOpenMap.isOpen_range
  let f : OpenParameters Ω r → (Tn.H '' OpenParameters Ω r) :=
    fun p=>⟨Tn.H p.val,⟨p.val,p.property,rfl⟩⟩
  have hfcont : Continuous f := hf₀.continuous.subtype_mk _
  have hfopen : IsOpenMap f := hf₀.isOpenMap.subtype_mk _
  have hcompat : ∀ p q : OpenParameters Ω r,
      (nonlinearPlumbingSetoid Tn P J Ω r).r p q → f p=f q :=
    fun p q h=>Subtype.ext ((hkernel p q).mp h)
  let e : NonlinearPlumbingQuotient Tn P J Ω r → (Tn.H '' OpenParameters Ω r) :=
    Quotient.lift f hcompat
  have hecont : Continuous e := hfcont.quotient_lift hcompat
  have heinj : Injective e := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q he
    exact Quotient.sound ((hkernel p q).mpr (congrArg Subtype.val he))
  have hesurj : Surjective e := by
    intro y
    obtain ⟨p,hp,he⟩ := y.property
    exact ⟨Quotient.mk _ ⟨p,hp⟩,Subtype.ext he⟩
  have heopen : IsOpenMap e :=
    IsOpenMap.of_comp continuous_quotient_mk' Quotient.mk'_surjective hfopen
  let E : NonlinearPlumbingQuotient Tn P J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r) :=
    (Equiv.ofBijective e ⟨heinj,hesurj⟩).toHomeomorphOfContinuousOpen hecont heopen
  refine ⟨hopen,E,(fun p=>rfl),?_⟩
  intro y p hp
  have he : E (Quotient.mk _ p)=y := Subtype.ext hp
  exact (congrArg E.symm he).symm.trans (E.symm_apply_apply _)

end Poincare4D.ActualPrescribedOpenQuotient
