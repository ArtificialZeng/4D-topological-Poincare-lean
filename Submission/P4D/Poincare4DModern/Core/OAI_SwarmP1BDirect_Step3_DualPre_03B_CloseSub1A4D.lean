import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_03A_ChainsAndShift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Closure of `3A-1` (`P1BStep3Sub1A_PrecontractAndDuals`)
(`OAI_SwarmP1BDirect_Step3_DualPre_03B_CloseSub1A4D`)

Closes **`P1BStep3Sub1A_PrecontractAndDuals`** (`3A-1` in `Step3_Sub1Reduction4D.lean`)
unconditionally with zero `sorry`, zero `admit`, and only the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), wiring `P1BStep3Stage0Data.cap7_gp` and the
symmetric `p1bEps1` chain algebra from `DualPre_03A_ChainsAndShift4D` (achieving `≤ 2 ≤ 3` hops).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section CloseSub1A

/-- **Unconditional Closure of Step 3A-1 (`P1BStep3Sub1A_PrecontractAndDuals`)**. -/
theorem p1bStep3_sub1A_precontractAndDuals_uncond :
    P1BStep3Sub1A_PrecontractAndDuals := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 S0
  have hU_eps1 (k : OG.κ) : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
    hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
  let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let p1 : complexTwoSpace := (complexToEuc2CLE_A8.symm z1.1, 0)
  have hp1_att : p1 ∈ attachingCircle := attachingCircle_iff.mpr
    ⟨by simp [p1, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z1.2], rfl⟩
  have hp1_euc : complexTwoToEuc4CLE_A8 p1 =
      handleToEuc4 (boundaryS1ToD2 z1, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    simp [p1, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
  refine ⟨{
    cap7' := S0.cap7_gp
    open_base := S0.cap7_open_base
    foreign_base := S0.cap7_foreign_base
    obs_clear := S0.cap7_obs
    hop3 := fun k t x hx => by
      let y_bdy : M := (S0.cap7_gp k t).disc.disc.core (boundaryS1ToD2 z1)
      have hyb_fr : y_bdy ∈ range (S0.cap7_gp k t).disc.disc.framing :=
        (S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _)
      have hyb_U : y_bdy ∈ H5.U k := by
        have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp1_att
        change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) =
          (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p1) at hcol
        rw [hp1_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
        have hEq : y_bdy = (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) := hcol.symm
        rw [hEq]
        exact (C1.T6 k).image_sub
          ⟨_, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨p1, hp1_att, rfl⟩)), rfl⟩
      have h1 : P1BStep3SymEps1Chain r ε 1 x y_bdy :=
        p1bStep3_chain_of_diam (S0.cap7_small k t) hx hyb_fr
      have h2 : P1BStep3SymEps1Chain r ε 1 y_bdy
          ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
        p1bStep3_chain_of_diam (hU_eps1 k) hyb_U (p1bStep3_t6_anchor_mem (C1.T6 k)).2.2.1
      exact p1bStep3_chain_mono (by omega : 1 + 1 ≤ 3) (p1bStep3_chain_trans h1 h2)
    transv := fun a b x y hne hEq =>
      let ⟨h1, h2, _, h4⟩ := S0.cap7_transv a b x y hne hEq
      ⟨h1, h2, h4⟩
    fin_dp := S0.cap7_fin
    no_triple := S0.cap7_nt
  }⟩

end CloseSub1A

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1A_precontractAndDuals_uncond
