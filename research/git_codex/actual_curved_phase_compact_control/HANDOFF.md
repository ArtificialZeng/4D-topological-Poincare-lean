# Root handoff — author complete, released for hosting

Import `CurvedCompactMain`; open
`Poincare4D.ActualCurvedPhaseCompactControl`.

- `actual_curved_phase_compact_control beta hnorm hre N hN hroot` constructs
  `delta>0`; every true `phaseReduced beta epsilon z v=(0,0)` with
  `abs epsilon < delta` and `v in [0,2]` has `(z,v) in N`.
- `actual_curved_phase_joint_continuity beta` proves the actual joint map on
  `real × (Circle × real)` is continuous, including the full epsilon term.
- `compact_small_parameter_exclusion` is the reusable generic compact tube
  lemma. It allows empty compact sets and needs exclusion only at parameter
  zero. The final actual-phase producer supplies that exclusion internally
  from the existing actual unique-root theorem.

Fix beta and an arbitrary open root neighborhood N before taking delta.
The theorem and actual phase map contain no integer frequency, so this same
delta controls all phases arising from every integer frequency. The whole
compact domain is `Circle × [0,2]`; its intersection with the closed complement
of N is the actual compact exclusion set. No nonempty-complement premise or
successful perturbed-root premise is present.

Raw `64e98ec4242381bac423718c215f16709eefe027`: all ten frozen files unchanged.
Phase dependency `74aa4378f4e5ffcfc6879c141156315758f7376e`; physical dependency
`eee687281336fe3d1984558d341c01e5cc171404`. Final Target001/Continuity001/
Core001/Main001/Audit002 are actual ZERO/std3, with no final warnings.
All-owned gate ALL11/private0/generated2; complete actual value/type closure
29347; all19 required suppliers; 2exactraw and 1expanded literal.

Final local binder PASS: five owned modules and fourteen selected foreign
source/object/success-receipt/snapshot/log/environment/wrapper/Git bindings;
fixed phase/physical proof-source bytes; exact raw Git bytes; inherited guards,
provider/alias order and no new module shadowing. Selected official library
source/object/Git pins and inherited compatibility-object limits are explicit.
No fresh full-library rebuild or skipped unknown closure is claimed.

Six official435 compiler calls via `/opt/anaconda3/bin/python3`, one ordinary
checker failure and zero guard hits. Audit001 required the exported shorthand
`isCompact_Icc`; Audit002 correctly requires the actual class projection
`CompactIccSpace.isCompact_Icc`, as defined and exported by the official
source. No Core/Main change was needed. All failed and successful evidence is
retained. `HOST_COMMIT_FILES.json` gives every exact hosting path and hash.

This exclusive scope is released. No owned Lean compiler remains. The author
made no commit, spawn, foreign write, provider replacement, account or guard
change. Independent semantic acceptance is pending and must be performed by
another reviewer.

The root-owned local parameter-IFT task remains separate. This packet does
not prove perturbed-root existence or uniqueness, physical torus intersection
counts, integer zero, independent Whitney framing, DET/Casson or the original
theorem. There is no global exponential inverse or flat-count relabeling.
