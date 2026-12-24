import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A0_Stage6GraftExtra4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1: compact Stage-2 data protected by the Stage-6 graft

The protected set is taken inside the existing chart domain, using the actual
inverse homeomorphism. In particular, no assumptions about the chart map
outside its domain are used.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ProtectedStage2

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

theorem cdxS1_mvfCompact {k : OG.κ}
    {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    IsCompact S.mvfClosedCarrier := by
  exact ((isCompact_range S.M0.disc.framing.continuous).union S.V_seam_cpt_cl).union
    (isCompact_range S.F_patch.framing.continuous)

theorem cdxS1_mvfSubsetChart {k : OG.κ}
    {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    S.mvfClosedCarrier ⊆ T6.Φ '' T6.W :=
  union_subset S.M_clV_sub_W S.F_range_sub

theorem cdxS1_mvfSubsetClosedCarrier {k : OG.κ}
    {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    S.mvfClosedCarrier ⊆ S.closedCarrier := by
  rintro x ((hM | hV) | hF)
  · exact Or.inl (Or.inl (Or.inr hM))
  · exact Or.inl (Or.inr hV)
  · exact Or.inr hF

def cdxS1_protectedAmbient (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) : Set M :=
  ⋃ i₁, (P0.S_raw k i₁).mvfClosedCarrier

def cdxS1_protectedDomain (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    Set complexTwoSpace :=
  (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' cdxS1_protectedAmbient P0 k

theorem cdxS1_protectedAmbient_compact
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    IsCompact (cdxS1_protectedAmbient P0 k) :=
  isCompact_iUnion fun i₁ => cdxS1_mvfCompact (P0.S_raw k i₁)

theorem cdxS1_protectedAmbient_sub_chart
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    cdxS1_protectedAmbient P0 k ⊆ (C1.T6 k).Φ '' (C1.T6 k).W :=
  iUnion_subset fun i₁ => cdxS1_mvfSubsetChart (P0.S_raw k i₁)

theorem cdxS1_protectedDomain_image
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    (C1.T6 k).Φ '' cdxS1_protectedDomain P0 k = cdxS1_protectedAmbient P0 k := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := cdxS1_protectedAmbient_sub_chart P0 k hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

theorem cdxS1_protectedDomain_compact
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    IsCompact (cdxS1_protectedDomain P0 k) := by
  let T6 := C1.T6 k
  let A := cdxS1_protectedAmbient P0 k
  let A' : Set (T6.Φ '' T6.W) := Subtype.val ⁻¹' A
  have hA' : IsCompact A' :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      have heq : Subtype.val '' A' = A := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩; exact hx
        · intro y hy
          exact ⟨⟨y, cdxS1_protectedAmbient_sub_chart P0 k hy⟩, hy, rfl⟩
      rw [heq]
      exact cdxS1_protectedAmbient_compact P0 k)
  let f : (T6.Φ '' T6.W) → complexTwoSpace := fun z => (T6.chart z).1
  have hf : Continuous f := continuous_subtype_val.comp T6.chart.continuous
  have heq : f '' A' = cdxS1_protectedDomain P0 k := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(T6.chart y).2, by
        change T6.Φ (T6.chart y).1 ∈ A
        rw [T6.chart_eq, T6.chart.symm_apply_apply]
        exact hy⟩
    · intro x hx
      let z : T6.W := ⟨x, hx.1⟩
      refine ⟨T6.chart.symm z, ?_, ?_⟩
      · change (T6.chart.symm z).1 ∈ A
        rw [← T6.chart_eq]
        exact hx.2
      · change (T6.chart (T6.chart.symm z)).1 = x
        rw [T6.chart.apply_symm_apply]
  rw [← heq]
  exact hA'.image hf

theorem cdxS1_protected_disj_clean
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k l : OG.κ)
    (j₁ : (S0.dec l).r₁.Outlet) :
    Disjoint (closure (P0.U_clean l j₁)) (cdxS1_protectedAmbient P0 k) :=
  disjoint_iUnion_right.mpr fun i₁ =>
    (P0.U_clean_disj_Sraw l j₁ k i₁).mono_right
      (cdxS1_mvfSubsetClosedCarrier (P0.S_raw k i₁))

theorem cdxS1_protected_disj_h2
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (j₁ : (S0.dec k).r₁.Outlet) (j₂ : ((S0.dec k).r₂ j₁).Outlet) :
    Disjoint (cdxS1_protectedAmbient P0 k)
      ((C1.T6 k).Φ '' ((S0.dec k).h₂ j₁ j₂).support) :=
  disjoint_iUnion_left.mpr fun i₁ => P0.S_raw_MVF_disj_h2 k i₁ j₁ j₂

theorem cdxS1_preserved_mvf
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (T6' : P1BDirectRerootedSixLevel D H5.U k)
    (hW : cdxS1_protectedDomain P0 k ⊆ T6'.W)
    (hΦ : EqOn T6'.Φ (C1.T6 k).Φ (cdxS1_protectedDomain P0 k))
    (i₁ : (S0.dec k).r₁.Outlet) :
    range (P0.S_raw k i₁).F_patch.framing ∪ range (P0.S_raw k i₁).M0.disc.framing ∪
      closure (P0.S_raw k i₁).V_seam ⊆ T6'.Φ '' T6'.W := by
  have hA : cdxS1_protectedAmbient P0 k ⊆ T6'.Φ '' T6'.W := by
    rw [← cdxS1_protectedDomain_image P0 k, ← hΦ.image_eq]
    exact image_mono hW
  intro x hx
  apply hA
  apply mem_iUnion.mpr
  refine ⟨i₁, ?_⟩
  rcases hx with (hF | hM) | hV
  · exact Or.inr hF
  · exact Or.inl (Or.inl hM)
  · exact Or.inl (Or.inr hV)

end ProtectedStage2
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_protectedDomain_compact
#print axioms Poincare4DModern.Core.cdxS1_protectedDomain_image
#print axioms Poincare4DModern.Core.cdxS1_protected_disj_clean
#print axioms Poincare4DModern.Core.cdxS1_protected_disj_h2
#print axioms Poincare4DModern.Core.cdxS1_preserved_mvf
