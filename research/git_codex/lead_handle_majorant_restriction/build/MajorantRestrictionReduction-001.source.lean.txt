import RelativeRepair
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HandleMajorantRestriction
open Set Topology
open Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel

theorem fourManifold_open {X : Type} [TopologicalSpace X] (hm : IsFourManifold X)
    (U : Set X) (hU : IsOpen U) : IsFourManifold ↥U := by
  letI : SecondCountableTopology X := hm.1
  refine ⟨inferInstance,?_⟩
  intro x
  letI : Nonempty ↥U := ⟨x⟩
  obtain ⟨k,hk⟩ := hm.2 (x : X)
  let j : OpenPartialHomeomorph ↥U X :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  refine ⟨j.trans k,?_⟩
  change x ∈ univ ∧ (x : X) ∈ k.source
  exact ⟨mem_univ _,hk⟩

theorem restrictionReduction_holds : RestrictionReductionStatement := by
  intro hmsp X Y mX mY lcX q hm hp hq A hA hi hglobal U hU hsat
  obtain ⟨_,hRq,hRp⟩ := restrictionTopology_holds q hp hq U hU hsat
  let r := imageRestriction q U
  let B : Set ↥U := Subtype.val ⁻¹' A
  have hB : IsClosed B := hA.preimage continuous_subtype_val
  have hiB : ∀ x ∈ B, ∀ y : ↥U, r y = r x → y = x := by
    intro x hx y he
    apply Subtype.ext
    exact hi x hx y (congrArg Subtype.val he)
  have hrglobal : MajorantNearHomeomorphismRel r ∅ :=
    hmsp q hm hp hq (majorant_forget_relative q hglobal) U hU hsat
  letI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  have hmc : IsFourManifold ↥U := fourManifold_open hm U hU
  have hBc : r ⁻¹' (r '' Bᶜ) = Bᶜ :=
    (complement_saturated r hRq.surjective B (singleton_locus_saturated r B hiB)).2
  have hrcomp : MajorantNearHomeomorphismRel (imageRestriction r Bᶜ) ∅ :=
    hmsp r hmc hRp hRq hrglobal Bᶜ hB.isOpen_compl hBc
  exact relativeRepair_holds r hRp hRq B hB hiB hrcomp

/-- The residual is precisely ordinary MSP: the relative wrapper introduces
no second independent open theorem. -/
theorem ordinaryMSP_iff_frozen : OrdinaryManifoldMSP ↔ majorantOpenRestrictionTarget := by
  refine ⟨restrictionReduction_holds,?_⟩
  intro ht X Y mX mY lcX q hm hp hq hglobal U hU hsat
  have hh := ht q hm hp hq ∅ isClosed_empty (by simp) hglobal U hU hsat
  simpa using hh
end Poincare4D.HandleMajorantRestriction

namespace Poincare4D.IdealHandleModel
/-- Explicit conditional result, NOT an unconditional proof of the frozen target. -/
theorem majorantOpenRestriction_of_ordinaryMSP
    (h : Poincare4D.HandleMajorantRestriction.OrdinaryManifoldMSP) : majorantOpenRestrictionTarget :=
  Poincare4D.HandleMajorantRestriction.restrictionReduction_holds h
end Poincare4D.IdealHandleModel
