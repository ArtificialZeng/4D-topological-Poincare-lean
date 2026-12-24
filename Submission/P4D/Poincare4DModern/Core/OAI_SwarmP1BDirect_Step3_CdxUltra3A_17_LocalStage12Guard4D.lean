import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_15_PrivateDomainPreparation4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_17_HandlewiseGraftInput4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Parent model disks and guarded Stage-1/2 tubes

The closed source model disks form a compact obstacle missing the lower two
surface stages. This gives a common precompact open guard for local Stage-0
meridian/patch geometry. It does not impose the guard on a previously chosen
raw sphere or produce a new sphere.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section LocalStage12Guard

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}

/-- Stage-5 outlets are strictly in the Stage-1 child support, hence off Stage 1. -/
theorem cdxUltra3A_stage5Outlet_disj_r1
    {T : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (j : dec.Stage5Idx) :
    Disjoint (dec.stage5OutletCircle j).support dec.r₁.support := by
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
  have h1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ha₂.inside i₂
  have hTip3 := (h5.trans (dec.h₄ i₁ i₂ i₃ i₄).nostrict).trans h3
  have hTip2 := (hTip3.trans (dec.h₃ i₁ i₂ i₃).nostrict).trans h2
  have hTip1 := (hTip2.trans (dec.h₂ i₁ i₂).nostrict).trans h1
  exact (ha₁.interior_disjoint i₁).mono_left hTip1

/-- The entire closed parent model disk, not just its interior, misses Stage 1. -/
theorem cdxUltra3A_parentDisk_disj_r1
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}) :
    Disjoint (S0.D_parent k j '' zeroSlice closedUnitDisk) (S0.dec k).r₁.surface.image := by
  have hR1 : (S0.dec k).r₁.surface.image ⊆ (S0.dec k).body5Support :=
    (S0.dec k).r₁.body.trans fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
  rw [Set.disjoint_left]
  rintro _ ⟨⟨z,w⟩, ⟨hz, hw⟩, rfl⟩ hy
  have hw0 : w = 0 := hw
  subst w
  rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
  · exact Set.disjoint_left.mp (S0.U_priv_disj_keep k j)
      (S0.D_parent_in_U k j ⟨(z,0),⟨mem_ball_zero_iff.mpr hlt,rfl⟩,rfl⟩)
      (Or.inl (Or.inl (hR1 hy)))
  · have hatt : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨heq,rfl⟩
    have h_eq := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (S0.D_parent_germ k j) (z,0) hatt)
    have hbd : S0.D_parent k j (z,0) ∈ ((S0.dec k).stage5OutletCircle j.1).support :=
      ⟨(z,0),hatt,h_eq.symm⟩
    exact Set.disjoint_left.mp (cdxUltra3A_stage5Outlet_disj_r1 (S0.dec k) (C1.T6 k).admissible j.1)
      hbd ((S0.dec k).r₁.body hy)

/-- The closed model-disk obstacle in the original source space. No chart
map is applied outside its stated domain. -/
def cdxUltra3A_parentDiskObstacle (S0 : P1BStep3Stage0Data C1) (k : OG.κ) : Set complexTwoSpace :=
  ⋃ j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false},
    S0.D_parent k j '' zeroSlice closedUnitDisk

/-- The union of parent disks is genuinely compact. -/
theorem cdxUltra3A_parentDiskObstacle_compact (S0 : P1BStep3Stage0Data C1) (k : OG.κ) :
    IsCompact (cdxUltra3A_parentDiskObstacle S0 k) := by
  have : Finite (S0.dec k).Stage5Idx := (S0.dec k).finite_stage5Idx
  unfold cdxUltra3A_parentDiskObstacle
  exact isCompact_iUnion fun j => (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
    (S0.D_parent_dif k j).cont

/-- The same compact obstacle misses both complete lower-level surfaces. -/
theorem cdxUltra3A_parentDiskObstacle_disj_stage12 (S0 : P1BStep3Stage0Data C1) (k : OG.κ) :
    Disjoint (cdxUltra3A_parentDiskObstacle S0 k)
      ((S0.dec k).r₁.surface.image ∪ ⋃ a, ((S0.dec k).r₂ a).surface.image) := by
  refine Disjoint.union_right ?_ ?_
  · exact disjoint_iUnion_left.mpr (cdxUltra3A_parentDisk_disj_r1 S0 k)
  · exact disjoint_iUnion_right.mpr fun a =>
      disjoint_iUnion_left.mpr fun j => cdxUltra3A_parentDisk_disj_r2 S0 k j a

/-- A common precompact open source room around all Stage-1/2 surfaces,
with closure separated from every complete parent model disk. The ambient
image is open, and its pullback inside the actual chart is exactly the room. -/
theorem cdxUltra3A_guarded_stage12_room (S0 : P1BStep3Stage0Data C1) (k : OG.κ) :
    ∃ U : Set complexTwoSpace,
      IsOpen U ∧
      (S0.dec k).r₁.surface.image ⊆ U ∧
      (∀ a, ((S0.dec k).r₂ a).surface.image ⊆ U) ∧
      IsCompact (closure U) ∧ closure U ⊆ (C1.T6 k).W ∧
      Disjoint (closure U) (cdxUltra3A_parentDiskObstacle S0 k) ∧
      IsOpen ((C1.T6 k).Φ '' U) ∧
      (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' ((C1.T6 k).Φ '' U) = U := by
  let dec := S0.dec k
  let T := C1.T6 k
  let C : Set complexTwoSpace := dec.r₁.surface.image ∪ ⋃ a, (dec.r₂ a).surface.image
  let Z := cdxUltra3A_parentDiskObstacle S0 k
  have hC : IsCompact C :=
    dec.r₁.surface.isCompact_image.union (isCompact_iUnion fun a => (dec.r₂ a).surface.isCompact_image)
  have hCW : C ⊆ T.W := by
    refine (union_subset ?_ (iUnion_subset fun a => ?_)).trans (dec.body5Support_subset.trans (subset_union_left.trans T.base_sub))
    · exact dec.r₁.body.trans fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact (dec.r₂ a).body.trans fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a,hx⟩))))
  have hCZ : Disjoint C Z := (cdxUltra3A_parentDiskObstacle_disj_stage12 S0 k).symm
  obtain ⟨U,hUo,hCU,hUcl,hUcpt⟩ := exists_open_between_and_isCompact_closure hC
    (T.openW.sdiff (cdxUltra3A_parentDiskObstacle_compact S0 k).isClosed)
    (subset_sdiff.mpr ⟨hCW,hCZ⟩)
  have hUW : U ⊆ T.W := subset_closure.trans (hUcl.trans sdiff_subset)
  refine ⟨U,hUo,subset_union_left.trans hCU,
    fun a => (subset_iUnion (fun a => (dec.r₂ a).surface.image) a).trans (subset_union_right.trans hCU),
    hUcpt,hUcl.trans sdiff_subset,disjoint_left.mpr (fun _ hx => (hUcl hx).2),
    p1bStep3_open_image_of_contMDiff_bij T.openW T.smooth T.regular hUo hUW,?_⟩
  refine subset_antisymm ?_ (fun _ h => ⟨hUW h,mem_image_of_mem _ h⟩)
  rintro x ⟨hx,⟨y,hy,he⟩⟩
  exact T.injective (hUW hy) hx he ▸ hy

/-- Exact source guard required by the graft: whenever every raw MVF
carrier lies in a guarded chart image, all original open parent model disks
miss the protected pullback. This is applicable to newly constructed
Stage-0 data, not an assertion about arbitrary pre-existing spheres. -/
theorem cdxUltra3A_source_guard_of_stage12_room
    (S0 : P1BStep3Stage0Data C1) (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    {U : Set complexTwoSpace} (hUW : U ⊆ (C1.T6 k).W)
    (hUZ : Disjoint U (cdxUltra3A_parentDiskObstacle S0 k))
    (hMVF : ∀ i₁, (P0.S_raw k i₁).mvfClosedCarrier ⊆ (C1.T6 k).Φ '' U) :
    ∀ j, Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
      (cdxS1_protectedDomain P0 k) := by
  intro j
  have hjZ : S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1) ⊆ cdxUltra3A_parentDiskObstacle S0 k := by
    exact (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ zeroSlice closedUnitDisk from
      fun _ hx => ⟨ball_subset_closedBall hx.1,hx.2⟩)).trans
        (subset_iUnion (fun j => S0.D_parent k j '' zeroSlice closedUnitDisk) j)
  rw [disjoint_left]
  rintro x hx ⟨hxW,hxA⟩
  obtain ⟨i₁,hi₁⟩ := mem_iUnion.mp hxA
  obtain ⟨y,hy,he⟩ := hMVF i₁ hi₁
  have hxy := (C1.T6 k).injective (hUW hy) hxW he
  exact disjoint_left.mp hUZ (hxy ▸ hy) (hjZ hx)

end LocalStage12Guard
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_stage5Outlet_disj_r1
#print axioms Poincare4DModern.Core.cdxUltra3A_parentDisk_disj_r1
#print axioms Poincare4DModern.Core.cdxUltra3A_parentDiskObstacle_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_parentDiskObstacle_disj_stage12
#print axioms Poincare4DModern.Core.cdxUltra3A_guarded_stage12_room
#print axioms Poincare4DModern.Core.cdxUltra3A_source_guard_of_stage12_room
