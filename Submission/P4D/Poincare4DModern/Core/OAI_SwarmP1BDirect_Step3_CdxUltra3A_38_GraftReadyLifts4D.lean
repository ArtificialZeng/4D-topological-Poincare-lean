import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_08_GuardedLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_01_ProtectedStage2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Graft-ready simultaneous Stage-2 lifts

Once the input raw sphere family is constructed with the source guard,
the ordinary precontraction thinning and all local Stage-2 lift operations
can be performed with both the raw-sphere and exterior-chart guards.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

theorem cdxUltra3A_thin_protectedDomain_sub
    (Q : CdxUltra3APreparedLifts P0) (k : OG.κ) :
    cdxS1_protectedDomain Q.P0_thin k ⊆ cdxS1_protectedDomain P0 k := by
  rintro x ⟨hx,hA⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hA
  exact ⟨hx,mem_iUnion.mpr ⟨i,Q.hM k i hi⟩⟩

/-- Shrink the actual lift-private rooms after choosing guarded raw spheres.
The compact exterior guard still covers every possible pullback contact. -/
theorem cdxUltra3A_guarded_lift_data_protected
    (Q : CdxUltra3APreparedLifts P0) (k : OG.κ)
    (hParent : ∀ j, Disjoint
      (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
      (cdxS1_protectedDomain P0 k)) :
    ∃ G : CdxUltra3AGuardedLiftData Q k,
      (∀ j, Disjoint (G.U j) (cdxS1_protectedDomain P0 k)) ∧
      (∀ j, Disjoint (G.U j) (cdxS1_protectedDomain Q.P0_thin k)) := by
  obtain ⟨G₀⟩ := cdxUltra3A_guarded_lift_data Q k
  let Z := cdxS1_protectedDomain P0 k
  let G : CdxUltra3AGuardedLiftData Q k :=
    { G₀ with
      U := fun j => G₀.U j \ Z
      hU_open := fun j => (G₀.hU_open j).sdiff (cdxS1_protectedDomain_compact P0 k).isClosed
      hU_sub := fun j => sdiff_subset.trans (G₀.hU_sub j)
      hParent := fun j _ hx => ⟨G₀.hParent j hx,disjoint_left.mp (hParent j) hx⟩
      hU_cpt := fun j => (G₀.hU_cpt j).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
      hGuard := fun j h hk x hx hroom hu => G₀.hGuard j h hk x hx hroom hu.1 }
  have hd (j) : Disjoint (G.U j) (cdxS1_protectedDomain P0 k) :=
    disjoint_sdiff_self_left
  exact ⟨G,hd,fun j => (hd j).mono_right (cdxUltra3A_thin_protectedDomain_sub Q k)⟩

structure CdxUltra3AGraftReadyLifts (P0 : P1BStep3Prop181Step0Data C1 S0) where
  Q : CdxUltra3APreparedLifts P0
  G : ∀ k, CdxUltra3AGuardedLiftData Q k
  hProtected : ∀ k j, Disjoint ((G k).U j) (cdxS1_protectedDomain Q.P0_thin k)
  B : ∀ h : CdxUltra3AHandleIdx S0,
    UniEngStage2BaseLiftPkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
      (Q.R.U_room h) (cdxUltra3A_minusRoom Q.R h) (cdxUltra3A_Krest h)
      (cdxUltra3A_Zraw Q.P0_thin) (G h.1).K_priv

/-- All lift packets and all source-private domains are simultaneously
available whenever the Stage-0 raw spheres have been chosen with the
guarded model-disk property. -/
theorem cdxUltra3A_graftReadyLifts
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (hParent : ∀ k j, Disjoint
      (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
      (cdxS1_protectedDomain P0 k)) :
    Nonempty (CdxUltra3AGraftReadyLifts P0) := by
  classical
  obtain ⟨Q⟩ := cdxUltra3A_prepared_lifts hCol P0
  choose G _ hProtected using fun k => cdxUltra3A_guarded_lift_data_protected Q k (hParent k)
  exact ⟨⟨Q,G,hProtected,fun h =>
    Classical.choice (cdxUltra3A_guarded_stage2_lift Q h (G h.1))⟩⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_thin_protectedDomain_sub
#print axioms Poincare4DModern.Core.cdxUltra3A_guarded_lift_data_protected
#print axioms Poincare4DModern.Core.cdxUltra3A_graftReadyLifts
