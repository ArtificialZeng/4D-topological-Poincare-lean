import RegularSourceChart
import RestrictionFibration

/-! A real horn filler from neighborhood-cofinal thick model pairs. The
geometric cofinality is stated separately from the model lifting theorem;
no lifting property for the thin pair is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap SSet.modelCategoryQuillen
open LashofRegularGerms LashofLocalGermRestriction LashofLocalStandardFaces
open LashofRegularSourceChart LashofSimplexHornPair

namespace LashofCofinalModelLift
universe u
variable {N M Q : Type u} [TopologicalSpace N] [TopologicalSpace M]
  [TopologicalSpace Q]

/-- Coordinate pullback commutes with the literal spatial restriction. -/
theorem pullback_restrict {P : Type*} [TopologicalSpace P]
    {X K : Set N} {Y L : Set M} (e : OpenPartialHomeomorph N M)
    (hXK : X ⊆ K) (hYL : Y ⊆ L)
    (hK : K ⊆ e.source) (hKL : MapsTo e K L)
    (hXY : MapsTo e X Y) (f : Germ P M Q L) :
    pullbackTo e (hXK.trans hK) hXY (restrict hYL f) =
      restrict hXK (pullbackTo e hK hKL f) := by
  induction f using Quotient.inductionOn with
  | h f => rfl

/-- The already-proved model horn lift transports through an actual ambient
homeomorphism, on its exact image pair. -/
theorem horn_lift_image {X K : Set N} (hXK : X ⊆ K)
    (hmodel : HornRestrictionLifting N Q K X hXK) (e : N ≃ₜ M) :
    HornRestrictionLifting M Q (e '' K) (e '' X) (image_mono hXK) := by
  let c := e.toOpenPartialHomeomorph
  have hKs : K ⊆ c.source := subset_univ _
  have hXs : X ⊆ c.source := subset_univ _
  have hKi : MapsTo c K (e '' K) := fun x hx => ⟨x,hx,rfl⟩
  have hXi : MapsTo c X (e '' X) := fun x hx => ⟨x,hx,rfl⟩
  have hKt : e '' K ⊆ c.target := subset_univ _
  have hXt : e '' X ⊆ c.target := subset_univ _
  have hKb : MapsTo c.symm (e '' K) K := by
    rintro _ ⟨x,hx,rfl⟩
    change e.symm (e x) ∈ _
    simpa only [e.symm_apply_apply] using hx
  have hXb : MapsTo c.symm (e '' X) X := by
    rintro _ ⟨x,hx,rfl⟩
    change e.symm (e x) ∈ _
    simpa only [e.symm_apply_apply] using hx
  intro m i f g hfg
  let f' := pullbackTo c hKs hKi f
  let g' := pullbackTo c hXs hXi g
  have hfg' : restrict hXK f' = reparam g' (hornInclusion m i) := by
    rw [← pullback_restrict c hXK (image_mono hXK) hKs hKi hXi,
      hfg, pullbackTo_reparam]
  obtain ⟨F,hF,hG⟩ := hmodel m i f' g' hfg'
  refine ⟨pullbackTo c.symm hKt hKb F, ?_, ?_⟩
  · exact (pullbackTo_reparam c.symm hKt hKb F (hornInclusion m i)).symm.trans
      ((congrArg (pullbackTo c.symm hKt hKb) hF).trans
        (pullbackTo_symm c.symm hKt hKs hKb hKi f))
  · exact (pullback_restrict c.symm (image_mono hXK) hXK hKt hKb hXb F).symm.trans
      ((congrArg (pullbackTo c.symm hXt hXb) hG).trans
        (pullbackTo_symm c.symm hXt hXs hXb hXi g))

/-- A family of genuine ambient copies of the model pair is cofinal around
(K,X). This is purely geometric; the data contain no families or fillers. -/
def CofinalPairModels (K₀ X₀ : Set N) (K X : Set M) : Prop :=
  ∀ (V U : TopologicalSpace.Opens M), K ⊆ V → X ⊆ U →
    ∃ e : N ≃ₜ M, K ⊆ e '' K₀ ∧ X ⊆ e '' X₀ ∧
      e '' K₀ ⊆ V ∧ e '' X₀ ⊆ U

/-- Original horn germs lift by choosing thickness AFTER the actual common
agreement neighborhood. No global or pointwise replacement germ is used. -/
theorem horn_lift_of_cofinal {K₀ X₀ : Set N} {K X : Set M}
    (hX₀K₀ : X₀ ⊆ K₀) (hXK : X ⊆ K)
    (hmodel : HornRestrictionLifting N Q K₀ X₀ hX₀K₀)
    (hcofinal : CofinalPairModels K₀ X₀ K X) :
    HornRestrictionLifting M Q K X hXK := by
  intro m i f g hfg
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  obtain ⟨W,hXW,hWf,hWg,heq⟩ :=
    (germ_eq_iff (restrictRepresentative hXK fr)
      (gr.reparam (hornInclusion m i))).mp hfg
  obtain ⟨e,hKK,hXX,hKV,hXU⟩ := hcofinal fr.domain W fr.contains hXW
  let ft : Representative (horn m i) M Q (e '' K₀) :=
    ⟨fr.domain,hKV,fr.family⟩
  let gt : Representative (Simplex m) M Q (e '' X₀) :=
    ⟨gr.domain,hXU.trans hWg,gr.family⟩
  have ht : restrict (image_mono hX₀K₀) (germ ft) =
      reparam (germ gt) (hornInclusion m i) := by
    apply (germ_eq_iff _ _).mpr
    exact ⟨W,hXU,hWf,hWg,heq⟩
  obtain ⟨F,hF,hG⟩ := horn_lift_image hX₀K₀ hmodel e m i (germ ft) (germ gt) ht
  refine ⟨restrict hKK F, ?_, ?_⟩
  · rw [← restrict_reparam, hF]
    rfl
  · have hc : restrict hXK (restrict hKK F) =
        restrict hXX (restrict (image_mono hX₀K₀) F) := by
      induction F using Quotient.inductionOn with
      | h F => rfl
    rw [hc,hG]
    rfl

/-- The output is the original simplicial restriction fibration, not a new
model object. Concrete geometry must still establish CofinalPairModels. -/
theorem restriction_fibration_of_cofinal {K₀ X₀ : Set N} {K X : Set M}
    (hX₀K₀ : X₀ ⊆ K₀) (hXK : X ⊆ K)
    (hmodel : HornRestrictionLifting N Q K₀ X₀ hX₀K₀)
    (hcofinal : CofinalPairModels K₀ X₀ K X) :
    HomotopicalAlgebra.Fibration (LashofRegularGermSSet.restriction (Q:=Q) hXK) := by
  exact LashofRegularGermSSet.restriction_fibration_of_standard_faces _
    (of_horn_lift _ (horn_lift_of_cofinal hX₀K₀ hXK hmodel hcofinal))

#print axioms pullback_restrict
#print axioms horn_lift_image
#print axioms horn_lift_of_cofinal
#print axioms restriction_fibration_of_cofinal
end LashofCofinalModelLift
