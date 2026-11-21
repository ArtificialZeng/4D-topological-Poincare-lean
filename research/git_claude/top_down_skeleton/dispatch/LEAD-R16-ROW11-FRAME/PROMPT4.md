# LEAD-R16-ROW11-FRAME, continuation 4 (time box: 100 minutes) — belts R3: the plus belt after the B move

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new sub-scope `continuation4/`, prefix `R11F`. Run 3 is
accepted (gate AcceptRow11Products). Your `R11FRepairedProbe` and the master frame's `jointActiveModel_trapped_plus_empty`
(`codex-2/research/git_codex/lead_h7_first_seam_r16`, `H345SanityR3`, read-only) agree: the plus belt of `R11F.R2` is still the
UNMOVED ascending sphere transported by the ORIGINAL flow, and a point of it on a connecting orbit to a lower 3-handle never
arrives. You both ask the lead to choose.
LEAD DECISION. The plus belt takes a POST-B source with compatible transport, symmetric to the minus belt (which already
applies its B move before flowing). Reason: before the Whitney moves the ascending sphere meets the descending sheets of the
B 3-handles in the excess points — each one a connecting orbit; the B move is exactly what clears them. So arrival at the
common level is a CONSEQUENCE of the clearing law for the moved source, and must be DERIVED from the Whitney formula / final
delta fields, never assumed. Which map is applied to the plus source (the move at index `i`, its inverse, or the original
source with the flow conjugated by the move's trace above the level — these differ only by that conjugation) is yours to fix
from the literal incidence laws; choose the form in which `minus` and `plus` read the SAME moved configuration, and say why.
The one crossing with the partner handle that must remain is at the common level, not below it — check that your statement
does not ask the partner crossing to flow past its own critical point.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 30 minutes). `R11FStatementsR3.lean` (frozen, official compile, freeze file, `CHANGES_BELTS_R3.md`): `BeltDataR3`,
    `FinalPairingR3`, `H5OutputR3`, `h5TargetAt_of_leaves_R3`. Compiled checks: (a) each of the three trap probes (forward,
    backward, odd-connecting; yours and `codex-desk/research/git_codex/lead_master_hunt_r16_agy/source/MHAFinalBelt.lean`) now
    FAILS to apply — best as a theorem "no trapped plus point under the R3 clearing fields"; (b) the active reference model
    inhabits `H5OutputR3` with a genuinely moved plus source and a connecting orbit present before the move (NON-VACUOUS).
T2. `canonical_active_h5_of_relative_products` re-proved on R3.
T3. The framing residue of the two fit leaves. You showed the perimeter germs leave the relative normal framing undetermined
    (winding mismatch) — that is the Whitney framing, and it must come from the H4 return, not from the perimeter. State the
    exact framing datum the fit needs (`relativeGaugeExtension_iff_winding`: which integer must vanish) as ONE named leaf on
    the H4 output (`R10F.H4R4.H4Output`: its framed tower tube), and prove both fit leaves from it and the atlas inputs.
T4. `LEAVES_ROW11.md` updated; a 10-line `FOR_MASTER.md`: exactly which declarations the master frame must switch to.
Final message ≤ 15 lines.
