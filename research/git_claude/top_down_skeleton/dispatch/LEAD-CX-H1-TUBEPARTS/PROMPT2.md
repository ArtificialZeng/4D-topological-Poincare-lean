# LEAD-CX-H1-TUBEPARTS, continuation 2 (lead: Claude, 2026-11-14): T2a centre chart and T2b radial field

Accepted by the lead's gate `AcceptH1TubeT1` (commit `bb62398b2`): T1 `ha_flowRegularityTarget_holds` (exact type checked by the lead) and
your compiled prerequisites. Same scope, boundaries and prefix (`HTP`). HARD OUTPUT CAP 8 KB. Strikes count OFFICIAL builds only (a failed
probe is not a strike). You stopped at the first unresolved construction with budget left: that is the known failure mode. An unresolved
step is a reason to TRY, split it, and try again; stop a module only at its strike limit, then go on with the other target.

## Environment change (by the lead)
Your `LEAN_PATH` now also contains `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_level_field/objects` (accepted H1 supplier 1,
same base environment). `dev/probe/ImpT2.lean` imports `HTPRadialPatch`, `HTPCenterNormal`, `HTPFlow`, `HLFGlue`, `HLFLocalBase` together
(the imports resolve). Reuse, do not copy:
- `HLFGlue.lean` (`ha_glueLevelFieldTarget_holds`, lines ~15–80): a finite family of local smooth sections `V i` on open sets, bump functions
  `φ i` with `tsupport ⊆ O i`, the sum `Z = Σ φ i • V i` as a smooth section of the tangent bundle (`ContMDiff nativeModel nativeModel.tangent ∞`),
  its compact support, and `NativeFlow.TangentToEnds U Z` from the pieces. This IS the "finite bump normalisation" of T2b: copy the pattern
  for the radial field (Σ φ i = 1 on the compact core disk, each patch `V i` correct on the core ⇒ `Z` correct on the core).
- `HLFLocalBase.lean` (`hlf_local_interior`, via `Poincare4D.RegularSlabFields.exists_interior_local_field`) and `HLFLocalNormalize.lean`:
  how a smooth local section in ONE chart is produced and certified tangent to the ends (bottom/top cases).
- `HLFGlueClocks.lean`, `HLFGlueScalar.lean`: smoothness on open sets and scalar normalisation.

## T2b first (more reuse): `ha_radialFieldTarget U` (exact frozen type)
1. `HTP2RadialSection`: turn each Euclidean patch of `HTPRadialPatch` (chart coordinates around a core point) into a smooth tangent section on
   an open set of `W U` (the push-forward through the chart inverse; follow how `exists_interior_local_field` builds its section), with the
   value `mfderiv … S.core x (−x)` at core points of the patch; tangent to the ends (interior patches: the open set avoids the ends;
   half patches: the horizontal lift from `P`, no height component, so `haD (haHeight U) = 0` as in `HLFGlue` line ~59).
2. `HTP2RadialGlue`: finitely many patches cover the compact `S.core '' closedBall 0 1` (`IsCompact.elim_finite_subcover`), bumps inside
   `G ∩ O i`, the HLFGlue sum; `core` field from Σ φ i = 1 on the core; `support ⊆ G`, `compact`.
3. `theorem ha_radialFieldTarget_holds : ha_radialFieldTarget U`.

## T2a: `ha_centerChartTarget U` (exact frozen type)
4. `HTP2CenterInterior` (interior placement): `e := extChartAt nativeModel (S.core 0)`; `c := e ∘ S.core` is smooth near `0`; `L` the linear
   normal complement from `HTPCenterNormal`; `F (x, z) := c x + L z`; `dF 0 = [dc 0 | L]` invertible ⇒ `HasStrictFDerivAt.toOpenPartialHomeomorph`
   gives a local diffeomorphism near `0`; `chart := e.symm ∘ F`, `inv := F⁻¹ ∘ e` (smooth: `OpenPartialHomeomorph.contDiffAt_symm` and
   `contMDiffOn_extChartAt`). Choose `r` small so that `F '' haBox ⊆` the IFT target, `e.symm` of it lies in `G`, in the chart source and in
   the interior stratum (`S.core 0` is interior: an open neighbourhood avoids the ends). `isOpen_image` from the open-map property of the
   local homeomorphism and of `e.symm` on the interior of the model range.
5. `HTP2CenterHalf` (half placement, side `s`): as SPEC says: a chart `ψ` of `P` at `haPi (S.core 0)` straightening `haPi ∘ core` (your
   projected half-core immersion + the same IFT in `P`'s chart), times the height: `chart (x, (z₀, z')) = haIb (ψ⁻¹ (…), z₀)`, inverse
   `(ψ ∘ haPi, haHeight)`, smooth through the boundary by `haIb_smooth` (PROVED). `face` from height `0` on `V_s`; `off_face` from height `> 0`.
6. `theorem ha_centerChartTarget_holds : ha_centerChartTarget U` (mixed sites cannot occur: `ht_oneCoreTubularTarget_iff_nonMixed` / the
   site's own field; never an assumption).

Modules ≤ 400 lines each, probe before every official build. Cumulative throwing audit `HTPAudit2`, `REPORT.md`, `HANDOFF.md` after each module.
Final message (≤ 25 lines): status per target, official exit codes, `HANDOFF.md` path.
