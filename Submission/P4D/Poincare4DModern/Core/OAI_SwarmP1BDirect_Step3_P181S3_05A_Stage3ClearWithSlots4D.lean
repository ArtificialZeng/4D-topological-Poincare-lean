import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 3 Piece 2A: Stage-3 Hit Clearing Using Live Slots
(`OAI_SwarmP1BDirect_Step3_P181S3_05A_Stage3ClearWithSlots4D`)

Thin verified adapter delegating directly to compiled
`OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D`
(`p1bStep3_uniDual_03D2_slot_disj_base_nonReg` and
`p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section P181S3Stage3ClearWithSlots

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι_P : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι_P}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Every live height-2 dual slot `S` is 100% disjoint from `T6.baseCarrier \ T6.Φ '' r₃.regularInterior`. -/
lemma p1bStep3_p181s3_05A_slot_disj_base_nonReg
    {l : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U l}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3UniDualHandleSlot env) :
    let S3 := (dec.r₃ i₁ i₂).surface
    Disjoint S.closedCarrier
      (T6.baseCarrier \ T6.Φ '' (S3.parametrization '' S3.sites.regularInterior)) :=
  p1bStep3_uniDual_03D2_slot_disj_base_nonReg S

/-- **Stage-3 Hit-Clearing Engine Using Live Height-2 Dual Slots (`p1bStep3_p181s3_05A_stage3_clear_hits_with_slots`)**:
Clears all Stage-3 intersections of `C` on `((dec.r₃ i₁ i₂).surface)` using ONE private live slot
`S_use`, while shrinking and avoiding `M_oth` unused live slots `S_oth` on the same handle and
preserving `K_other` pointwise and an open neighborhood `O_X ⊇ X_forbid` pointwise + germ-wise! -/
theorem p1bStep3_p181s3_05A_stage3_clear_hits_with_slots
    {l : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U l}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ Ω_pkg}
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_hits : P1BStep2GoodSurfaceHits P.orient C.disc (dec.r₃ i₁ i₂).surface T6.Φ)
    {K_other X_forbid : Set M}
    (hK_cl : IsClosed K_other)
    (hK_disj_reg : Disjoint K_other
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)))
    (hX_fin : X_forbid.Finite) (hX_sub_K : X_forbid ⊆ K_other)
    (S_use : P1BStep3UniDualHandleSlot env)
    {M_oth : ℕ} (S_oth : Fin M_oth → P1BStep3UniDualHandleSlot env)
    (hSuse_disj_K : Disjoint S_use.closedCarrier K_other)
    (hSuse_disj_C : Disjoint S_use.closedCarrier (range C.disc.disc.core))
    (hSoth_disj_Suse : ∀ r, Disjoint (S_oth r).closedCarrier S_use.closedCarrier)
    (hSoth_pw : Pairwise fun r₁ r₂ => Disjoint (S_oth r₁).closedCarrier (S_oth r₂).closedCarrier)
    (hSoth_disj_C : ∀ r, Disjoint (S_oth r).closedCarrier (range C.disc.disc.core))
    (hSoth_z_inj : Function.Injective fun r => (S_oth r).zCenter) :
    let S3 := (dec.r₃ i₁ i₂).surface
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
      (S_oth' : Fin M_oth → P1BStep3UniDualHandleSlot env)
      (O_X : Set M),
      (∀ r, (S_oth' r).α_slot = (S_oth r).α_slot) ∧
      (∀ r, (S_oth' r).closedCarrier ⊆ (S_oth r).closedCarrier) ∧
      Disjoint (range C'.disc.disc.core) (T6.Φ '' S3.image) ∧
      (∀ r, Disjoint (range C'.disc.disc.core) (S_oth' r).closedCarrier) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C.disc.disc.core ∪
          ((T6.Φ '' T6.W ∪ Ω_pkg) \
            (K_other ∪ (⋃ r, (S_oth' r).closedCarrier) ∪ T6.Φ '' S3.image ∪ OG.obstacleWExt)) ∧
      range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) :=
  p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots C hC_dp_fin hC_hits hK_cl hK_disj_reg
    hX_fin hX_sub_K S_use S_oth hSuse_disj_K hSuse_disj_C hSoth_disj_Suse hSoth_pw hSoth_disj_C
    hSoth_z_inj

end P181S3Stage3ClearWithSlots

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_05A_slot_disj_base_nonReg
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_05A_stage3_clear_hits_with_slots
