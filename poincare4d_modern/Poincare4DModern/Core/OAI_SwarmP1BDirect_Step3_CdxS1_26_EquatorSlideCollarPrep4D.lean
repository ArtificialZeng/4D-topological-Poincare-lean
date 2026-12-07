import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_25_EquatorSlideReduction4D
import Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

/-!
# Carrier-exact equator-slide collar preparation

Use the existing radial zoom of a smooth cap, not a second radial
diffeomorphism development. This makes the outer annulus injective
against the *whole* complementary cap and leaves both carriers exactly
unchanged. The signs, finite double points and balance are retained.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- The entire external collar is now injective even against the central
part of the old immersed cap. The internal MVF is definitionally retained. -/
theorem cdxS1_zoom_raw_external_collar
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i) :
    ∃ Q : P1BStep3Stage2DualSphere T6 dec i,
      Q.closedCarrier = S.closedCarrier ∧ Q.mvfClosedCarrier = S.mvfClosedCarrier ∧
      Q.b_m = S.b_m ∧ HEq Q.M0 S.M0 ∧ Q.V_seam = S.V_seam ∧
      Q.F_patch.extMap = S.F_patch.extMap ∧
      (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
        Q.Δ0.disc.framing p = Q.Δ0.disc.framing q → p = q) ∧
      Disjoint (Q.Δ0.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (Q.Δ0.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖}) := by
  obtain ⟨a,ha,hcol,htr,hfin,hnt⟩ := S.Δ0.exists_collar_inj_half P.orient S.Δ_sign S.Δ_fin S.Δ_nt
  let E := S.Δ0.radZoom ha
  have hR : range E.disc.framing = range S.Δ0.disc.framing := S.Δ0.radZoom_range_eq ha
  have hO : E.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      S.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := S.Δ0.radZoom_open_eq ha
  have hOrd : (orderedDPSet4D (discCoreMap4D S.Δ0.disc)).Finite := by
    refine (S.Δ_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1,p.2.1))).subset ?_
    rintro ⟨u,v⟩ ⟨hu,hv,huv,hEq⟩
    refine ⟨(⟨u,hu⟩,⟨v,hv⟩),⟨fun h => huv (congrArg Subtype.val h),?_⟩,rfl⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
    exact hEq
  let Q : P1BStep3Stage2DualSphere T6 dec i := {
    S with
    Δ0 := E
    Δ_open_disj_M := hO.symm ▸ S.Δ_open_disj_M
    Δ_sign := htr
    Δ_fin := hfin
    Δ_nt := hnt
    Δ_bal := (S.Δ0.radZoom_signSum P.orient ha hOrd).trans S.Δ_bal
    Δ_obs := hR.symm ▸ S.Δ_obs
    Δ_clV_disj_base := hR.symm ▸ S.Δ_clV_disj_base }
  refine ⟨Q,?_,rfl,rfl,HEq.rfl,rfl,rfl,hcol,?_⟩
  · unfold P1BStep3Stage2DualSphere.closedCarrier
    change range E.disc.framing ∪ _ ∪ _ ∪ _ = _
    rw [hR]
  · rw [disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    let w : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
    have hvu : (v,w) = (u,w) := hcol (v,w) (u,w) hv he
    have heq : v = u := congrArg Prod.fst hvu
    change ‖(u : Euc2)‖ < 1 / 2 at hu
    change 1 / 2 ≤ ‖(v : Euc2)‖ at hv
    rw [heq] at hv
    exact (not_lt_of_ge hv) hu

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_zoom_raw_external_collar
