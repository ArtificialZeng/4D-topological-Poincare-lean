import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Assemble actual per-tower environments into exact ready-graft family

The old-handle reindexing through the actual rebuilt base is used
literally, so local per-tower witnesses can be selected independently.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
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

def cdxUltra3A_oldPosHdl {k : OG.κ} (B : CdxS1GraftedBase P0 k)
    (i₁ : B.dec.r₁.Outlet) (i₂ : {o : (B.dec.r₂ i₁).Outlet // B.dec.isPlus2 o = true}) :
    CdxS1PosHandle (S0.dec k) :=
  ⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂.1, by
    have hf : ∀ {r₂ r₂' : TowerStage .uncapped} (e : r₂ = r₂') (o : r₂.Outlet),
        (e ▸ o : r₂'.Outlet).1.2 = o.1.2 := fun e _ => by subst e; rfl
    simpa only [SixLevelTowerDecomp.isPlus2, hf (B.hr2_eq i₁) i₂.1] using i₂.2⟩⟩

theorem cdxUltra3A_oldPosHdl_global (base : ∀ k, CdxS1GraftedBase P0 k)
    (h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec)) :
    p181s3_s1_03_toOrigHdl base h =
      ⟨h.1,cdxUltra3A_oldPosHdl (base h.1) h.2.1 h.2.2⟩ := rfl

theorem cdxUltra3A_readyEnv_of_perTower (L : CdxUltra3AGraftReadyLifts P0)
    (hTower : ∀ k : OG.κ, ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
        Nonempty (∀ (i₁ : B.dec.r₁.Outlet) (i₂ : {o : (B.dec.r₂ i₁).Outlet // B.dec.isPlus2 o = true}),
          P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂.1
            (L.Q.R.U_room ⟨k,cdxUltra3A_oldPosHdl B i₁ i₂⟩ \ cdxUltra3A_Zraw L.Q.P0_thin))) :
    ∃ (base : ∀ k, CdxS1GraftedBase L.Q.P0_thin k),
      Nonempty (∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
        P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
          (L.Q.R.U_room (p181s3_s1_03_toOrigHdl base h) \ cdxUltra3A_Zraw L.Q.P0_thin)) := by
  classical
  choose base hEnv using hTower
  exact ⟨base, ⟨fun h => (Classical.choice (hEnv h.1)) h.2.1 h.2.2⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_oldPosHdl
#print axioms Poincare4DModern.Core.cdxUltra3A_oldPosHdl_global
#print axioms Poincare4DModern.Core.cdxUltra3A_readyEnv_of_perTower
