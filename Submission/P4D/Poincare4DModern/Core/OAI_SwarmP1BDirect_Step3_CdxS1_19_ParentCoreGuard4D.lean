import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_18_ThinProtectedMVF4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_17_HandlewiseGraftInput4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_15_PrivateDomainPreparation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Reduce the compact protected-source guard to the old meridian cores

The virtual parent disks are compact but need not be contained in the
physical tower chart. We intersect them with the protected chart-domain
compactum BEFORE applying the old chart. This is a genuine closed ambient
obstacle, and the F-patch cores miss it unconditionally.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ParentGuard
variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

def cdxS1_parentDisks (S0 : P1BStep3Stage0Data C1) (k : OG.κ) : Set complexTwoSpace :=
  ⋃ j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false},
    S0.D_parent k j '' zeroSlice closedUnitDisk

theorem cdxS1_parentDisks_compact (S0 : P1BStep3Stage0Data C1) (k : OG.κ) :
    IsCompact (cdxS1_parentDisks S0 k) := by
  have : Finite (S0.dec k).Stage5Idx := (S0.dec k).finite_stage5Idx
  exact isCompact_iUnion fun j =>
    (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (S0.D_parent_dif k j).cont

def cdxS1_parentGuard (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) : Set M :=
  (C1.T6 k).Φ '' (cdxS1_parentDisks S0 k ∩ cdxS1_protectedDomain P0 k)

theorem cdxS1_parentGuard_compact (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    IsCompact (cdxS1_parentGuard P0 k) :=
  ((cdxS1_parentDisks_compact S0 k).inter_right (cdxS1_protectedDomain_compact P0 k).isClosed
    ).image_of_continuousOn ((C1.T6 k).smooth.continuousOn.mono
      (inter_subset_right.trans inter_subset_left))

theorem cdxS1_parentGuard_disj_r2 (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (i : (S0.dec k).r₁.Outlet) :
    Disjoint (cdxS1_parentGuard P0 k)
      ((C1.T6 k).Φ '' ((S0.dec k).r₂ i).surface.image) := by
  have hW : ((S0.dec k).r₂ i).surface.image ⊆ (C1.T6 k).W := by
    apply Subset.trans _ (subset_union_left.trans (C1.T6 k).base_sub)
    have hsub : ((S0.dec k).r₂ i).surface.image ⊆ ((S0.dec k).h₁ i).support :=
      ((S0.dec k).r₂ i).body.trans ((S0.dec k).eq₂ i ▸ Tower.stage _)
    exact hsub.trans ((congrArg Tower.support (S0.dec k).eq₁).symm ▸ Tower.child_subset _ i)
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
  have he := (C1.T6 k).injective hx.2.1 (hW hy) hEq.symm
  have hd := disjoint_iUnion_left.mpr (cdxUltra3A_parentDisk_disj_r2 S0 k · i)
  exact disjoint_left.mp hd hx.1 (he.symm ▸ hy)

theorem cdxS1_parentGuard_disj_patchCore (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (i : (S0.dec k).r₁.Outlet) :
    Disjoint (range (P0.S_raw k i).F_patch.core) (cdxS1_parentGuard P0 k) := by
  apply (cdxS1_parentGuard_disj_r2 P0 k i).symm.mono_left
  rintro _ ⟨u,rfl⟩
  rw [((P0.S_raw k i).z_props u).2]
  refine ⟨_,?_,rfl⟩
  have hz := ((P0.S_raw k i).z_props u).1
  have hsrc : (P0.S_raw k i).z_patch u ∈ ((S0.dec k).r₂ i).surface.sites.planeChartSource := by
    rw [HandleSites.planeChartSource, HandleSites.remainingPlane_iff]
    intro q hq hm
    exact ((S0.dec k).r₂ i).surface.sites.remainingPlane_iff.mp hz.2 q hq
      (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
  exact ⟨_,(((S0.dec k).r₂ i).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
    (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le),rfl⟩

/-- A sharpened sufficient condition for the original source-domain gate.
Only the meridian CORE disks need miss the compact parent-disk guard.
The entire thickened MVF, including the seam, can be cleared by a
carrier-monotone modification of the Step-0 data. -/
theorem cdxS1_thin_step0_parent_guard
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (hMerid : ∀ k i, Disjoint (range (P0.S_raw k i).M0.disc.core) (cdxS1_parentGuard P0 k)) :
    ∃ Q : P1BStep3Prop181Step0Data C1 S0,
      Q.U_clean = P0.U_clean ∧ Q.W_pi1_clean = P0.W_pi1_clean ∧
      (∀ k i, (Q.S_raw k i).closedCarrier ⊆ (P0.S_raw k i).closedCarrier) ∧
      (∀ k i, (Q.S_raw k i).mvfClosedCarrier ⊆ (P0.S_raw k i).mvfClosedCarrier) ∧
      (∀ k, Disjoint (cdxS1_parentDisks S0 k) (cdxS1_protectedDomain Q k)) ∧
      (∀ k, ∃ U : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set complexTwoSpace,
        (∀ j, IsOpen (U j)) ∧
        (∀ j, U j ⊆ S0.U_priv k j) ∧
        (∀ j, Disjoint (U j) (cdxS1_protectedDomain Q k)) ∧
        (∀ j, S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U j)) := by
  classical
  have hThin (k : OG.κ) (i : (S0.dec k).r₁.Outlet) :=
    cdxS1_thin_MVF_of_core_clear (P0.S_raw k i) (cdxS1_parentGuard_compact P0 k).isClosed
      (hMerid k i) (cdxS1_parentGuard_disj_patchCore P0 k i)
  choose S hCar hMvf hClear using hThin
  let Q : P1BStep3Prop181Step0Data C1 S0 := {
    P0 with
    S_raw := S
    S_raw_foreign_base := fun k i l hne => (P0.S_raw_foreign_base k i l hne).mono_left (hCar k i)
    S_raw_MVF_disj_cap7 := fun k i l t => (P0.S_raw_MVF_disj_cap7 k i l t).mono_left (hMvf k i)
    S_raw_MVF_disj_h2 := fun k i i' o => (P0.S_raw_MVF_disj_h2 k i i' o).mono_left (hMvf k i)
    S_raw_mixed := fun k i x hx => P0.S_raw_mixed k i x (hCar k i hx)
    U_clean_disj_Sraw := fun k i l j => (P0.U_clean_disj_Sraw k i l j).mono_right (hCar l j) }
  have hD (k : OG.κ) : Disjoint (cdxS1_parentDisks S0 k) (cdxS1_protectedDomain Q k) := by
    rw [disjoint_left]
    intro x hx hQ
    obtain ⟨i,hi⟩ := mem_iUnion.mp hQ.2
    have hP : x ∈ cdxS1_protectedDomain P0 k :=
      ⟨hQ.1,mem_iUnion.mpr ⟨i,hMvf k i hi⟩⟩
    exact disjoint_left.mp (hClear k i) hi ⟨x,⟨hx,hP⟩,rfl⟩
  refine ⟨Q,rfl,rfl,hCar,hMvf,hD,fun k => (cdxS1_source_guard_subdomains Q k).mp ?_⟩
  intro j
  apply (hD k).mono_left
  apply Subset.trans (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ zeroSlice closedUnitDisk from ?_))
    (show S0.D_parent k j '' zeroSlice closedUnitDisk ⊆ cdxS1_parentDisks S0 k from
      subset_iUnion (fun j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} =>
        S0.D_parent k j '' zeroSlice closedUnitDisk) j)
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  exact ⟨ball_subset_closedBall hz,hw⟩

end ParentGuard
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_parentDisks_compact
#print axioms Poincare4DModern.Core.cdxS1_parentGuard_compact
#print axioms Poincare4DModern.Core.cdxS1_parentGuard_disj_r2
#print axioms Poincare4DModern.Core.cdxS1_parentGuard_disj_patchCore
#print axioms Poincare4DModern.Core.cdxS1_thin_step0_parent_guard
