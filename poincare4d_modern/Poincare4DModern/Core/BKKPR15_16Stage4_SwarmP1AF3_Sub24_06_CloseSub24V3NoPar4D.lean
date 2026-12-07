import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_11_ParTorSweepAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05E2_TwoWallStripClear4D

/-!
# Frontier #3 `Sub2.4` — Unconditional Closure of `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06_CloseSub24V3NoPar4D`)

Closes Frontier #3 **`Sub2.4`** (`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`) unconditionally (`k = 0`)
by discharging `Cdx24TwoWallPreclear` via `Sub24_05E2.sub24_tw_parTorus_clear_bothWalls_capBdy_free`
and feeding it to `Cdx24_11.cdx24_closedLoc_noPar_of_wallPreclear` (which packages our `K_par = ∅`
Steps E.2 + F in `Sub24_05D1A`, `Sub24_05D1B`, `Sub24_05D2` together with the `Cdx24` exact sweep
Pass 1 / Pass 2 and two-wall trimmed push-down over `S24C_06B1`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- Unconditional two-wall preclearance (`Cdx24TwoWallPreclear`) via `Sub24_05E1` + `Sub24_05E2`. -/
theorem sub24_twoWallPreclear_uncond : Cdx24TwoWallPreclear := by
  intro M _ _ _ _ r K ι η P Qv hLift hCorner_pw S1 hKind hExt k j m sgn α_par ρ
    hα hρ0 hρ hA hB hkind_eq η_r2W c L hc hL hcL hη_lip p₀ K_avoid hK_cl
    ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_disj_tor hΦ_shell
    f hf_cont hf_bdry hf_avoid hf_shell hBand_avoid
  exact sub24_tw_parTorus_clear_bothWalls_capBdy_free Qv hLift hCorner_pw S1 hKind hExt
    k j m sgn α_par ρ hα hρ0 hρ hA hB hkind_eq
    hc hL hcL hη_lip hK_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_disj_tor hΦ_shell
    hf_cont hf_bdry hf_avoid hf_shell hBand_avoid

/-- **Unconditional Closure of Frontier #3 `Sub2.4` (`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`, `k = 0`)**! -/
theorem sub24_v3_closedLoc_noPar_uncond :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar :=
  cdx24_closedLoc_noPar_of_wallPreclear sub24_twoWallPreclear_uncond

#print axioms sub24_twoWallPreclear_uncond
#print axioms sub24_v3_closedLoc_noPar_uncond

end Poincare4DModern.Core
