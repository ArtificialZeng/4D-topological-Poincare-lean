import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_13_RestrictHandleRoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Source-chart private model domains

A compact chart pullback and the closed parent model disks provide an
explicit compact forbidden set for the Stage-2 handle lift. The key
point is that every parent model disk is disjoint from every Stage-2
image, including its boundary on Stage 5.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section PrivateModel

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}

/-- Compact subsets of the tower chart image pull back to compact
subsets of its source. -/
theorem cdxUltra3A_chart_pullback_compact
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    {A : Set M} (hA : IsCompact A) (hsub : A ⊆ T6.Φ '' T6.W) :
    IsCompact (T6.W ∩ T6.Φ ⁻¹' A) := by
  let A' : Set (T6.Φ '' T6.W) := Subtype.val ⁻¹' A
  have hA' : IsCompact A' :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      have heq : Subtype.val '' A' = A := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩; exact hx
        · intro y hy; exact ⟨⟨y, hsub hy⟩, hy, rfl⟩
      rwa [heq])
  let f : (T6.Φ '' T6.W) → complexTwoSpace := fun z => (T6.chart z).1
  have hf : Continuous f := continuous_subtype_val.comp T6.chart.continuous
  have heq : f '' A' = T6.W ∩ T6.Φ ⁻¹' A := by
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

/-- A Stage-5 outlet misses all Stage-2 bodies. -/
theorem cdxUltra3A_stage5Outlet_disj_r2
    {T : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (j : dec.Stage5Idx) (a : dec.r₁.Outlet) :
    Disjoint (dec.stage5OutletCircle j).support (dec.r₂ a).support := by
  rcases j with ⟨i₁,i₂,i₃,i₄,i₅⟩
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have h5 : (dec.stage5OutletCircle ⟨i₁,i₂,i₃,i₄,i₅⟩).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    ((dec.r₅ i₁ i₂ i₃ i₄).tips i₅).trans
      (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.stageInterior_subset _)
  have h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄
  have h2 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ ha₃.inside i₃
  have htip : (dec.stage5OutletCircle ⟨i₁,i₂,i₃,i₄,i₅⟩).support ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    (((h5.trans (dec.h₄ i₁ i₂ i₃ i₄).nostrict).trans h3).trans (dec.h₃ i₁ i₂ i₃).nostrict).trans h2
  by_cases heq : i₁ = a
  · subst a; exact (ha₂.interior_disjoint i₂).mono_left htip
  · have h₁ : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ha₂.inside i₂
    exact (ha₁.sibling_interior_disjoint heq).mono
      ((htip.trans (dec.h₂ i₁ i₂).nostrict).trans h₁)
      (congrArg Tower.support (dec.eq₂ a) ▸ Tower.stage _)

/-- The compact parent model disk includes its attaching circle, but
still misses every Stage-2 surface. -/
theorem cdxUltra3A_parentDisk_disj_r2
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false})
    (a : (S0.dec k).r₁.Outlet) :
    Disjoint (S0.D_parent k j '' zeroSlice closedUnitDisk) ((S0.dec k).r₂ a).surface.image := by
  have hR2 : ((S0.dec k).r₂ a).surface.image ⊆ (S0.dec k).body5Support :=
    ((S0.dec k).r₂ a).body.trans fun _ hx =>
      Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a,hx⟩))))
  rw [Set.disjoint_left]
  rintro _ ⟨⟨z,w⟩, ⟨hz, hw⟩, rfl⟩ hy
  have hw0 : w = 0 := hw
  subst w
  rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
  · exact Set.disjoint_left.mp (S0.U_priv_disj_keep k j)
      (S0.D_parent_in_U k j ⟨(z,0),⟨mem_ball_zero_iff.mpr hlt,rfl⟩,rfl⟩)
      (Or.inl (Or.inl (hR2 hy)))
  · have hatt : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨heq,rfl⟩
    have h_eq := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (S0.D_parent_germ k j) (z,0) hatt)
    have hbd : S0.D_parent k j (z,0) ∈ ((S0.dec k).stage5OutletCircle j.1).support :=
      ⟨(z,0),hatt,h_eq.symm⟩
    exact Set.disjoint_left.mp (cdxUltra3A_stage5Outlet_disj_r2 (S0.dec k) (C1.T6 k).admissible j.1 a)
      hbd (((S0.dec k).r₂ a).body hy)

set_option maxHeartbeats 1400000 in
/-- Shrink the private source domains while retaining all open model
disks, and obtain a compact forbidden set inside the chart. Avoiding
this forbidden set suffices to keep any subset of K_room disjoint
from the private source domains. -/
theorem cdxUltra3A_prepare_private_domains
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    {K_room : Set complexTwoSpace} (hK : IsCompact K_room) (hKW : K_room ⊆ (C1.T6 k).W) :
    ∃ (U : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set complexTwoSpace)
      (K_priv : Set complexTwoSpace),
      (∀ j, IsOpen (U j)) ∧ (∀ j, U j ⊆ S0.U_priv k j) ∧
      (∀ j, S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U j) ∧
      (∀ j, IsCompact (closure (U j))) ∧
      IsCompact K_priv ∧ K_priv ⊆ (C1.T6 k).W ∧
      (∀ a, Disjoint K_priv ((S0.dec k).r₂ a).surface.image) ∧
      (∀ j, K_room ∩ U j ⊆ K_priv) := by
  classical
  let dec := S0.dec k
  let J := {j : dec.Stage5Idx // dec.isPlus5 j = false}
  have : Finite dec.Stage5Idx := dec.finite_stage5Idx
  have : Finite J := inferInstance
  have : Finite (dec.r₁.Outlet) := inferInstance
  let Z : Set complexTwoSpace := ⋃ a : dec.r₁.Outlet, (dec.r₂ a).surface.image
  have hZ : IsClosed Z := (isCompact_iUnion fun a => (dec.r₂ a).surface.isCompact_image).isClosed
  have hEach (j : J) : ∃ V : Set complexTwoSpace, IsOpen V ∧
      S0.D_parent k j '' zeroSlice closedUnitDisk ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ Zᶜ := by
    have hC : IsCompact (S0.D_parent k j '' zeroSlice closedUnitDisk) :=
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (S0.D_parent_dif k j).cont
    have hD : Disjoint (S0.D_parent k j '' zeroSlice closedUnitDisk) Z :=
      disjoint_iUnion_right.mpr (cdxUltra3A_parentDisk_disj_r2 S0 k j)
    obtain ⟨V,hVo,hDV,hVcl,hVcpt⟩ :=
      exists_open_between_and_isCompact_closure hC hZ.isOpen_compl hD.subset_compl_right
    exact ⟨V,hVo,hDV,hVcpt,hVcl⟩
  choose V hVo hDV hVcpt hVcl using hEach
  let U (j : J) := S0.U_priv k j ∩ V j
  let K_priv := K_room ∩ ⋃ j : J, closure (V j)
  have hUcl (j : J) : closure (U j) ⊆ closure (V j) :=
    closure_mono inter_subset_right
  refine ⟨U,K_priv,fun j => (S0.U_priv_open k j).inter (hVo j),
    fun _ => inter_subset_left, ?_, fun j => (hVcpt j).of_isClosed_subset isClosed_closure (hUcl j),
    hK.inter_right (isCompact_iUnion hVcpt).isClosed, inter_subset_left.trans hKW, ?_, ?_⟩
  · intro j x hx
    have hsub : zeroSlice (ball (0 : ℂ) 1) ⊆ zeroSlice closedUnitDisk := by
      rintro ⟨z,w⟩ ⟨hz,hw⟩
      exact ⟨ball_subset_closedBall hz, hw⟩
    exact ⟨S0.D_parent_in_U k j hx, hDV j (image_mono hsub hx)⟩
  · intro a
    rw [Set.disjoint_left]
    intro x hx hz
    rcases mem_iUnion.mp hx.2 with ⟨j,hj⟩
    exact hVcl j hj (mem_iUnion.mpr ⟨a,hz⟩)
  · intro j x hx
    change x ∈ K_room ∩ U j at hx
    change x ∈ K_room ∩ ⋃ j : J, closure (V j)
    exact ⟨hx.1,mem_iUnion.mpr ⟨j,subset_closure hx.2.2⟩⟩

end PrivateModel
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_chart_pullback_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_stage5Outlet_disj_r2
#print axioms Poincare4DModern.Core.cdxUltra3A_parentDisk_disj_r2
#print axioms Poincare4DModern.Core.cdxUltra3A_prepare_private_domains
