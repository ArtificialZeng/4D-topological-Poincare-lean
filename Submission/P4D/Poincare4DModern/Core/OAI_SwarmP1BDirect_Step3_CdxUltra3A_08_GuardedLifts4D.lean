import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_06_PreparedLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_15_PrivateDomainPreparation4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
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

abbrev CdxUltra3ANegStage5 (S0 : P1BStep3Stage0Data C1) (k : OG.κ) :=
  {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}

structure CdxUltra3AGuardedLiftData (Q : CdxUltra3APreparedLifts P0) (k : OG.κ) where
  U : CdxUltra3ANegStage5 S0 k → Set complexTwoSpace
  K_priv : Set complexTwoSpace
  hU_open : ∀ j, IsOpen (U j)
  hU_sub : ∀ j, U j ⊆ S0.U_priv k j
  hParent : ∀ j, S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U j
  hU_cpt : ∀ j, IsCompact (closure (U j))
  hK_cpt : IsCompact K_priv
  hK_W : K_priv ⊆ (C1.T6 k).W
  hK_disj_r2 : ∀ a, Disjoint K_priv ((S0.dec k).r₂ a).surface.image
  hGuard : ∀ (j : CdxUltra3ANegStage5 S0 k) (h : CdxUltra3AHandleIdx S0), h.1 = k →
    ∀ x ∈ (C1.T6 k).W, (C1.T6 k).Φ x ∈ closure (Q.R.U_room h) → x ∈ U j → x ∈ K_priv

/-- One compact guard covers every private model domain that can meet
any of the handle rooms of a given tower. -/
theorem cdxUltra3A_guarded_lift_data (Q : CdxUltra3APreparedLifts P0) (k : OG.κ) :
    Nonempty (CdxUltra3AGuardedLiftData Q k) := by
  classical
  let I := Σ i₁ : (S0.dec k).r₁.Outlet,
    {i₂ : ((S0.dec k).r₂ i₁).Outlet // (S0.dec k).isPlus2 i₂ = true}
  have : Finite I := by
    have : Finite (S0.dec k).r₁.Outlet := inferInstance
    have : ∀ i₁, Finite ((S0.dec k).r₂ i₁).Outlet := fun _ => inferInstance
    infer_instance
  let A : Set M := ⋃ a : I, closure (Q.R.U_room ⟨k,a.1,a.2⟩)
  have hA_cpt : IsCompact A := isCompact_iUnion fun a => Q.R.hRoom_cpt ⟨k,a.1,a.2⟩
  have hA_sub : A ⊆ (C1.T6 k).Φ '' (C1.T6 k).W :=
    iUnion_subset fun a => Q.R.hRoom_chart ⟨k,a.1,a.2⟩
  let K_room := (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' A
  obtain ⟨U, K_priv, hUo, hUs, hP, hUc, hKc, hKW, hKD, hG⟩ :=
    cdxUltra3A_prepare_private_domains S0 k
      (cdxUltra3A_chart_pullback_compact (C1.T6 k) hA_cpt hA_sub)
      (show K_room ⊆ (C1.T6 k).W from inter_subset_left)
  refine ⟨⟨U,K_priv,hUo,hUs,hP,hUc,hKc,hKW,hKD,?_⟩⟩
  rintro j ⟨l,i₁,i₂⟩ hl x hx hx_room hxU
  dsimp at hl; subst l
  exact hG j ⟨⟨hx,mem_iUnion.mpr ⟨⟨i₁,i₂⟩,hx_room⟩⟩,hxU⟩

/-- Run the complete existing Stage-2 lift with the compact private-domain
guard, not just with the empty guard. -/
theorem cdxUltra3A_guarded_stage2_lift (Q : CdxUltra3APreparedLifts P0)
    (h : CdxUltra3AHandleIdx S0) (G : CdxUltra3AGuardedLiftData Q h.1) :
    Nonempty (UniEngStage2BaseLiftPkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
      (Q.R.U_room h) (cdxUltra3A_minusRoom Q.R h) (cdxUltra3A_Krest h)
      (cdxUltra3A_Zraw Q.P0_thin) G.K_priv) :=
  p1bStep3_uniEng_build_stage2_baseLift (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
    (Q.R.hRoom_open h) (Q.H.hUminus_o h) (Q.H.hUminus_sub h) (Q.H.hUminus_h2d h)
    ((image_mono subset_union_right).trans (Q.R.hRoom_core h))
    (Q.H.hKrest_cl h) (Q.H.hKtor_disj_tor h) (Q.H.hKtor_disj_Uminus h)
    Q.H.hZ_cl (Q.H.hZ_disj_Uminus h) (Q.H.hZ_disj_farTor h)
    G.hK_cpt G.hK_W (G.hK_disj_r2 _)

theorem cdxUltra3A_guarded_pullback_disj (Q : CdxUltra3APreparedLifts P0)
    (k : OG.κ) (G : CdxUltra3AGuardedLiftData Q k)
    (h : CdxUltra3AHandleIdx S0) (hk : h.1 = k)
    {A : Set M} (hA : A ⊆ closure (Q.R.U_room h))
    (hAvoid : Disjoint A ((C1.T6 k).Φ '' G.K_priv)) :
    ∀ j, Disjoint ((C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' A) (G.U j) := by
  intro j
  rw [disjoint_left]
  rintro x ⟨hx,ha⟩ hu
  exact disjoint_left.mp hAvoid ha ⟨x,G.hGuard j h hk x hx (hA ha) hu,rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_guarded_lift_data
#print axioms Poincare4DModern.Core.cdxUltra3A_guarded_stage2_lift
#print axioms Poincare4DModern.Core.cdxUltra3A_guarded_pullback_disj
