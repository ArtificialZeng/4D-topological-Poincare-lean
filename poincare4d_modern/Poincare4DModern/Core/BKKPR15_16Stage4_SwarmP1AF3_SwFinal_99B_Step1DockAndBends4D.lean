/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Docks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Bends4D

/-!
# Endgame Step 1 Slice A Umbrella (`SwFinal_99B_Step1DockAndBends4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1DockAndBends4D`)

Thin (`≤ 1 KB`) umbrella re-exporting the two `≤ 30 KB` compiled Step 1 modules:
- `SwFinal_99B_Step1Docks4D`: `swFinal99B_step1_nativeCollar_clear_anyStage1`,
  `swFinal99B_step1_upgraded_AB_docks` (5-region wall clearance, flank-strip all-cores /
  `swFinalZeroCores` / all-native-outer-collars clearance, exterior flank `swFinalRoom01_U_slot_req`).
- `SwFinal_99B_Step1Bends4D`: `swFinal99B_step1_lifted_quarterBends_with_openSign`,
  `swFinal99B_step1_allSlots_bends_of_flankDocks` (verbatim `hBend_outerRim` + all 5 conjuncts of
  `hBend_geom` with strict `cdx25B_openAnnulus` sign).
-/
