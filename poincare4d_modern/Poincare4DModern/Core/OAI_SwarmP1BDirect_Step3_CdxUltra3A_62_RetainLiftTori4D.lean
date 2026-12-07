import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_46_ResolvedGraftInputs4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_21_ResolveGuardedOutlets4D

/-!
# Keep the actual lifted torus before choosing exterior meridian

One can graft the already resolved negative Stage-6 outlets while
retaining the entire lifted torus in the new chart. The compact extra
set is the pullback of the lifted torus, not the pullback of an as-yet
unconstructed exterior meridian. The torus avoids every new negative
replacement room by the compiled Stage-2 constructor.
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

def cdxUltra3A_liftTorus (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) : Set M :=
  (L.B h).S₂'.torusMap (L.B h).j' '' modelPuncturedTorus4D

theorem cdxUltra3A_liftTorus_compact (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) : IsCompact (cdxUltra3A_liftTorus L h) :=
  step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((L.B h).S₂'.contMDiffOn_torusMap (L.B h).j').continuousOn.mono
      ((L.B h).S₂'.torus_subset_dom (L.B h).j'))

theorem cdxUltra3A_liftTorus_sub (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) :
    cdxUltra3A_liftTorus L h ⊆ (L.B h).S₂'.toThickened.thickening := by
  rw [(L.B h).S₂'.thickening_eq]
  exact (subset_iUnion (fun j => (L.B h).S₂'.torusMap j '' modelPuncturedTorus4D)
    (L.B h).j').trans subset_union_right

/-- The resolved raw Stage-6 data meet the simultaneous graft interface
with the compact lifted torus as the extra carrier. -/
def cdxUltra3A_torusGraftLocal (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k))
    (O : RouteB07C1OutletsPkg (L.B ⟨k,a⟩) (cdxS1_outPriv L ⟨k,a⟩)) :
    CdxUltra3AResolvedGraftLocal L k a := by
  let h : CdxUltra3AHandleIdx S0 := ⟨k,a⟩
  refine {
    atTail := fun q => cdxS1_guarded_graftAt L h O q
    hUeq := fun _ => rfl
    hVroom := fun q => cdxS1_guarded_graftAt_room L h O q
    hVpw := O.hVraw_pw
    A_ext := cdxUltra3A_liftTorus L h
    hAcpt := cdxUltra3A_liftTorus_compact L h
    hAroom := fun _ hy => subset_closure ((L.B h).hS2'_tor_room hy).1.2
    hAguard := (L.B h).hS2_disj_Kpriv.mono_left (cdxUltra3A_liftTorus_sub L h)
    hV_A := fun q => ?_ }
  rw [disjoint_left]
  intro y hyW hyT
  have hyV : y ∈ (L.B h).V_room ((L.B h).e_out.symm q.1) :=
    (O.hRaw_props q).2.1 hyW |>.1
  exact ((L.B h).hVroom_sub _ hyV).2
    (Or.inl (Or.inl (Or.inl (Or.inr (cdxUltra3A_liftTorus_sub L h hyT)))))

set_option maxHeartbeats 1800000 in
/-- Actual simultaneous surgery over the raw outlet data, preserving
every lifted torus chart (including the map germ at every retained
source point). The exterior meridian can be chosen after this step. -/
theorem cdxUltra3A_graft_retaining_liftTori
    (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (O : ∀ a : CdxS1PosHandle (S0.dec k),
      RouteB07C1OutletsPkg (L.B ⟨k,a⟩) (cdxS1_outPriv L ⟨k,a⟩)) :
    let G := cdxUltra3A_resolvedGraftInput L k (fun a => cdxUltra3A_torusGraftLocal L k a (O a))
    let A := fun a : CdxS1PosHandle (S0.dec k) => cdxUltra3A_liftTorus L ⟨k,a⟩
    ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
      ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G.stage_new),
        B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G.stage_new)) ∧
        (∀ a, A a ⊆ B.T6.Φ '' B.T6.W) ∧
        EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k ∪ cdxUltra3A_extraCarrierPullback k A) ∧
        (∀ x ∈ S0.K_keep k ∪ cdxUltra3A_extraCarrierPullback k A,
          B.T6.Φ =ᶠ[𝓝 x] (C1.T6 k).Φ) ∧
        (∀ j, EqOn B.T6.Φ (G.Φ_new j) (G.stage_new j).support) :=
  cdxUltra3A_graft_of_resolvedLocal L k (fun a => cdxUltra3A_torusGraftLocal L k a (O a))

/-- A common open ambient room containing the actual lifted torus,
inside both the old and the rebuilt coordinate chart. -/
theorem cdxUltra3A_commonTorusRoom (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) (B : CdxS1GraftedBase L.Q.P0_thin h.1)
    (hTor : cdxUltra3A_liftTorus L h ⊆ B.T6.Φ '' B.T6.W) :
    ∃ V : Set M, IsOpen V ∧ cdxUltra3A_liftTorus L h ⊆ V ∧
      V ⊆ ((C1.T6 h.1).Φ '' (C1.T6 h.1).W ∩ B.T6.Φ '' B.T6.W) ∩ L.Q.R.U_room h := by
  exact ⟨_, ((C1.T6 h.1).openV.inter B.T6.openV).inter (L.Q.R.hRoom_open h),
    fun _ hy => ⟨⟨((L.B h).hS2'_tor_room hy).1.1, hTor hy⟩, ((L.B h).hS2'_tor_room hy).1.2⟩,
    subset_rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_liftTorus_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_liftTorus_sub
#print axioms Poincare4DModern.Core.cdxUltra3A_torusGraftLocal
#print axioms Poincare4DModern.Core.cdxUltra3A_graft_retaining_liftTori
#print axioms Poincare4DModern.Core.cdxUltra3A_commonTorusRoom
