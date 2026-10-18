import Poincare4D.Freedman.Smoothing.Microbundle.RelativeConstantFamilyTransport

/-! Literal time reversal of normalized relative transport. The new actual
representative fixes time zero and retains e_0 e_t inverse on an open
neighbourhood of the given closed spatial subset. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T₀ T : Type*}
  [TopologicalSpace A] [TopologicalSpace T₀] [TopologicalSpace T]

private def flipTime (A : Type*) [TopologicalSpace A] : C(A × unitInterval, A × unitInterval) :=
  ⟨fun p ↦ (p.1, unitInterval.symm p.2),
    continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩

section Topological

variable [TopologicalSpace E] [Zero E]

/-- Set a constant family's time coordinate without changing its physical
reference total-space point. -/
def constantFamilyAtTime (ξ : Microbundle E A T₀) (t : unitInterval) :
    C(PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A)),
      PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A))) :=
  ⟨fun z ↦ ⟨((z.val.1.1, t), z.val.2), z.property⟩,
    (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      continuous_const).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

private def pullbackFlipHomeomorph (η : Microbundle E (A × unitInterval) T) :
    PullbackTotal η (flipTime A) ≃ₜ T := by
  let f : PullbackTotal η (flipTime A) → T := fun z ↦ z.val.2
  let g : T → PullbackTotal η (flipTime A) := fun z ↦
    ⟨(flipTime A (η.projection z), z),
      Prod.ext rfl (unitInterval.symm_symm _)⟩
  have hf : Continuous f := continuous_snd.comp continuous_subtype_val
  have hg : Continuous g :=
    (((flipTime A).continuous.comp η.projection.continuous).prodMk
      continuous_id).subtype_mk _
  refine { toFun := f
           invFun := g
           continuous_toFun := hf
           continuous_invFun := hg
           right_inv := fun _ ↦ rfl
           left_inv := ?_ }
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (flipTime A) z.property).symm.trans
      (Prod.ext rfl (unitInterval.symm_symm _))
  · rfl

private def referenceFlip (ξ : Microbundle E A T₀) :
    PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A)) ≃ₜ
      PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A)) :=
  (pullbackCompositionHomeomorph ξ ContinuousMap.fst (flipTime A)).symm.trans
    (pullbackFlipHomeomorph (pullback ξ ContinuousMap.fst))

private def reverseRestriction (η : Microbundle E (A × unitInterval) T) (V : Opens A) :
    PullbackTotal (pullback η (flipTime A)) (intervalNeighbourhoodInclusion V) ≃ₜ
      PullbackTotal η (intervalNeighbourhoodInclusion V) :=
  (pullbackCompositionHomeomorph η (flipTime A) (intervalNeighbourhoodInclusion V)).trans
    ((pullbackCompositionHomeomorph η (intervalNeighbourhoodInclusion V) (flipTime V)).symm.trans
      (pullbackFlipHomeomorph (pullback η (intervalNeighbourhoodInclusion V))))

private def reversedFamilyEquiv (η : Microbundle E (A × unitInterval) T)
    (V : Opens A) (ξ : Microbundle E V T₀)
    (e : GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V))) :
    GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback (pullback η (flipTime A)) (intervalNeighbourhoodInclusion V)) := by
  let S := referenceFlip ξ
  let D := reverseRestriction η V
  refine
    { chart := (S.toOpenPartialHomeomorph.trans e.chart).trans D.symm.toOpenPartialHomeomorph
      section_mem_source := ?_
      map_section := ?_
      projection_eq := ?_ }
  · intro p
    refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
    exact e.section_mem_source (flipTime V p)
  · intro p
    change D.symm (e.chart (S ((pullback ξ ContinuousMap.fst).sectionMap p))) = _
    have hS : S ((pullback ξ ContinuousMap.fst).sectionMap p) =
        (pullback ξ ContinuousMap.fst).sectionMap (flipTime V p) := rfl
    rw [hS, e.map_section]
    apply Subtype.ext
    apply Prod.ext
    · exact Prod.ext rfl (unitInterval.symm_symm _)
    · apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext rfl (unitInterval.symm_symm _)
      · rfl
  · intro z hz
    have hp := e.projection_eq (S z) hz.1.2
    change (e.chart (S z)).val.1 = (S z).val.1 at hp
    change flipTime V (e.chart (S z)).val.1 = z.val.1
    rw [hp]
    exact Prod.ext rfl (unitInterval.symm_symm _)

private theorem referenceFlip_raise_one (ξ : Microbundle E A T₀)
    (z : PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A))) :
    referenceFlip ξ (constantFamilyRaise ξ (ContinuousMap.const A 1)
      ((referenceFlip ξ).symm z)) = constantFamilyAtTime ξ 0 z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change unitInterval.symm (max (unitInterval.symm z.val.1.2) 1) = 0
      have hm : max (unitInterval.symm z.val.1.2) (1 : unitInterval) = 1 :=
        max_eq_right (unitInterval.le_one _)
      rw [hm, unitInterval.symm_one]
  · rfl

end Topological

section Euclidean

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual time-zero-fixed normalized relative transport. The given local
family is retained as e_0 e_t inverse on a produced open neighbourhood of C,
with both actual partial-chart domains exposed. This is not yet unnormalized
given-family lifting or a parameter-horn extension theorem. -/
theorem exists_relative_fixedZero_transport [T2Space A] [ParacompactSpace A]
    (η : Microbundle E (A × unitInterval) T)
    (C : Set A) (hC : IsClosed C) (V : Opens A) (hCV : C ⊆ V)
    (ξ : Microbundle E V T₀)
    (e : GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V))) :
    ∃ R : BundleMapRepresentative η η (initialFamily (ContinuousMap.id (A × unitInterval))),
      (∀ z ∈ R.source, (η.projection z).2 = 0 → R.toFun z = z) ∧
      ∃ U : Set A, IsOpen U ∧ C ⊆ U ∧ ∃ hUV : U ⊆ V,
        ∀ z ∈ R.source, ∀ hz : (η.projection z).1 ∈ U,
          localFamilyPoint η V z (hUV hz) ∈ e.chart.target ∧
          constantFamilyAtTime ξ 0 (e.chart.symm (localFamilyPoint η V z (hUV hz))) ∈
            e.chart.source ∧
          R.toFun z = (e.chart (constantFamilyAtTime ξ 0
            (e.chart.symm (localFamilyPoint η V z (hUV hz))))).val.2 := by
  let ηr := pullback η (flipTime A)
  let H := pullbackFlipHomeomorph η
  let S := referenceFlip ξ
  let D := reverseRestriction η V
  let er := reversedFamilyEquiv η V ξ e
  obtain ⟨Rr, hfix, U, hU, hCU, hUV, hloc⟩ :=
    exists_relative_fixedOne_transport ηr C hC V hCV ξ er
  have hHsec (p : A × unitInterval) : H.symm (η.sectionMap p) =
      ηr.sectionMap (flipTime A p) := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (flipTime A) (η.projection_section p)
    · change η.sectionMap p =
        η.sectionMap (p.1, unitInterval.symm (unitInterval.symm p.2))
      rw [unitInterval.symm_symm]
  let R : BundleMapRepresentative η η
      (initialFamily (ContinuousMap.id (A × unitInterval))) :=
    { source := H.symm ⁻¹' Rr.source
      open_source := Rr.open_source.preimage H.symm.continuous
      section_mem_source := fun p ↦ by
        rw [mem_preimage, hHsec]
        exact Rr.section_mem_source _
      toFun := fun z ↦ H (Rr.toFun (H.symm z))
      continuousOn_toFun := H.continuous.continuousOn.comp
        (Rr.continuousOn_toFun.comp H.symm.continuous.continuousOn (fun _ hz ↦ hz))
        (fun _ _ ↦ mem_univ _)
      map_section := fun p ↦ by
        rw [hHsec, Rr.map_section]
        change η.sectionMap (p.1, unitInterval.symm 1) = _
        rw [unitInterval.symm_one]
        rfl
      projection_eq := fun z hz ↦ by
        have hp := Rr.projection_eq (H.symm z) hz
        have hr := (Rr.toFun (H.symm z)).property.symm.trans (congrArg (flipTime A) hp)
        change η.projection (H (Rr.toFun (H.symm z))) = _ at hr
        have hr' : η.projection (H (Rr.toFun (H.symm z))) =
            ((ηr.projection (H.symm z)).1, 0) := by
          simpa only [intervalRetraction, flipTime, ContinuousMap.coe_mk,
            unitInterval.symm_one] using hr
        exact hr'
      fibre_injective := fun p ↦ by
        intro z hz w hw heq
        apply H.symm.injective
        apply Rr.fibre_injective (flipTime A p) ⟨hz.1, ?_⟩ ⟨hw.1, ?_⟩
          (H.injective heq)
        · exact congrArg (flipTime A) (show η.projection z = p from hz.2)
        · exact congrArg (flipTime A) (show η.projection w = p from hw.2) }
  refine ⟨R, ?_, U, hU, hCU, hUV, ?_⟩
  · intro z hz ht
    have hone : (ηr.projection (H.symm z)).2 = 1 := by
      change unitInterval.symm (η.projection z).2 = 1
      rw [ht, unitInterval.symm_zero]
    change H (Rr.toFun (H.symm z)) = z
    rw [hfix (H.symm z) hz hone, H.apply_symm_apply]
  · intro z hz hUz
    let p := localFamilyPoint η V z (hUV hUz)
    let pr := localFamilyPoint ηr V (H.symm z) (hUV hUz)
    have hp : D pr = p := by
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext rfl (unitInterval.symm_symm _)
      · rfl
    obtain ⟨hpr, hval⟩ := hloc (H.symm z) hz hUz
    have het : p ∈ e.chart.target := by
      have ht := hpr.1.2.1
      change D pr ∈ e.chart.target at ht
      rwa [hp] at ht
    have hinv : er.chart.symm pr = S.symm (e.chart.symm p) := by
      change S.symm (e.chart.symm (D pr)) = _
      rw [hp]
    have hq : S (constantFamilyRaise ξ (ContinuousMap.const V 1) (er.chart.symm pr)) =
        constantFamilyAtTime ξ 0 (e.chart.symm p) := by
      rw [hinv]
      exact referenceFlip_raise_one ξ _
    have hforward : constantFamilyAtTime ξ 0 (e.chart.symm p) ∈ e.chart.source := by
      have hs := hpr.2.1.2
      change S (constantFamilyRaise ξ (ContinuousMap.const V 1)
        (er.chart.symm pr)) ∈ e.chart.source at hs
      rwa [hq] at hs
    refine ⟨het, hforward, ?_⟩
    have hv := congrArg H hval
    change R.toFun z = (e.chart
      (S (constantFamilyRaise ξ (ContinuousMap.const V 1) (er.chart.symm pr)))).val.2 at hv
    rw [hq] at hv
    exact hv

end Euclidean
end PunctureSmoothing.Microbundle
