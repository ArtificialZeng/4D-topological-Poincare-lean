# DS086 actual protected regular transport on BOTH original physical ends

Write ONLY /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-086-protected-regular-end-transport/. Existing Desktop handed off; do not touch it. Root performs task registration and host Git commit. No Engine/index/Git/GUI/account/model calls, predecessor rebuild or broad source search.

## Exact existing source and real consumer

- Codex b004164606fdcbe00408339d129d2bac5c8da6fb: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_protected_regular_transport/ActualProtectedRegularTransport.lean (read this one file; actual objects are already in environment).
- DS081 d30747b0a6ddd843ef820221bf7f6e24a464273e: ../DS-081-original-adjunction-end-restrictions/OriginalAdjunctionEndRestrictions.lean, ONLY isEmbedding_originalBottom/Top and originalBottomEndHomeomorph/Top plus _apply (~lines76-140). No rebuild.
- Actual inherited definition RegularTransport is in /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_joint_handles/resume-012/RegularSublevelTransport.lean (~lines57-74).

Consumer: finite 4D boundary-handle source assembly must cross original regular gaps with endpoint maps compatible with the SAME 5D ambient transport and fixed original lower cut. DS085 proves a CRITICAL crossing quotient, not these regular-gap ambient maps. Do not reprove DS085 or invent another physical end.

## Actual new maps, not a desired-map assumption

Use module ProtectedRegularEndTransport; namespace Poincare4D.ProtectedRegularEndTransport. Imports ActualProtectedRegularTransport and OriginalAdjunctionEndRestrictions. Standard context P:Type, TopologicalSpace/T2/ChartedSpace Euclidean4/IsManifold, U:Opens P, actual native W=CappedCylinder(U:Set P). Keep original native boundary instances local as in the imported source.

Intermediate construction takes R : Poincare4D.ProtectedRegularTransport.ProtectedTransport U g d a b, with hbottom : forall x:P, g(bottom U x)=f0 x and htop similarly f1 on U. Here R.transport.ambient : W homeomorphic W, R.transport.map : SublevelSpace g a homeomorphic SublevelSpace g b; .point/.inverse_point; .ends gives BOTH original range membership iff; R.forward_fixed and R.inverse_fixed fix every g<=d point. This intermediate R is already a proved output, not allowed as the FINAL producer's extra input.

CP1: construct B:P homeomorphic P and T:U homeomorphic U from the SAME R.transport.ambient, by conjugating its literal range restriction using DS081 originalBottomEndHomeomorph/Top. Homeomorph.subtype takes (forall x, predicate x iff predicate(A x)); R.transport.ends x gives the reverse iff, so use .symm. Actual compositions:
 eB.trans (R.transport.ambient.subtype (fun x => (R.transport.ends x).1.symm)) |>.trans eB.symm
 top analogous .2.symm. U empty must work without Nonempty U.
Prove for EVERY x (not just in a chosen patch):
 bottom U (B x)=R.transport.ambient(bottom U x),
 top U (T x)=R.transport.ambient(top U x),
 and inverse analogues with B.symm/T.symm and ambient.symm.
Prove B/B.symm fix x if f0 x<=d; T/T.symm if f1 x<=d. Use actual end inclusion injectivity from DS081, original baseline equality, and R fixed lemmas. No assumed preservation/fixing certificate.

CP2: construct genuine maps
 Bsub : {x:P // f0 x<=a} homeomorphic {x:P // f0 x<=b},
 Tsub : {x:U // f1 x<=a} homeomorphic {x:U // f1 x<=b},
 as restrictions of CP1 B/T, with underlying forward/inverse values and ALL-point physical commutation with R.transport.map and .map.symm. Prove the requisite sublevel iff from the actual R.transport.map/.point/.inverse_point and ambient inverse laws. Do not assert f0(B x)=f0 x globally (false on the crossing band). Then prove these maps fix every f0/f1<=d point, both directions. These are original f0/f1 sublevels, not abstract homeomorphic substitutes.

CP3: FINAL producer with ONLY original data U,g,f0,f1,hg,hsub,hbottom,htop,d,a,b,hda:d<a,hab:a<b,hreg,hBreg,hTreg, exactly the hypotheses of exists_actual_protected_regular_transport. Invoke that original producer ONCE to select R, then return this same R, B,T,Bsub,Tsub and explicit CP1/CP2 forward/inverse/fixing formulas (a structure with these exact proved fields is fine). Do not add desired R/maps/field/flow/trace/regular-product hypotheses to the final producer. No claim of all critical values, infinity, Whitney, cancellation, DET or Poincare.

## Known proof tools

DS081 eB/eT are real Homeomorphs into literal ranges; underlying apply values are _apply. To simplify eB.symm use the actual equation eB(eB.symm y)=y then congrArg Subtype.val, rather than unfolding embedding choices.
For sublevel iff at an arbitrary w: W, use actual lower map for forward. For reverse y=<ambient w,hupper>, R.transport.map.symm y is in lower; its underlying value equals ambient.symm(ambient w)=w by .inverse_point. This establishes g w<=a iff g(ambient w)<=b without any new rate assumption.

First save a valid CP1 checkpoint (maps+point+inverse+fixes) and compile/Audit/finalize by step20-24; then CP2/CP3. Reserve final8 of40 steps for current-source successful main/Audit/READY BEFORE a report. All own .lean including probes need actual matching successful source receipts. Helpers are preseeded; no tooling survey.

python3 compile.py ProtectedRegularEndTransport
python3 make_audit.py ProtectedRegularEndTransport
python3 compile.py Audit
python3 finalize.py --main ProtectedRegularEndTransport --next-step 'honest precise completed CP status' --inherited b004164606fdcbe00408339d129d2bac5c8da6fb d30747b0a6ddd843ef820221bf7f6e24a464273e

Official Lean4.35.0; zero warnings, all-owned audit only standard propext/Classical.choice/Quot.sound. Keep existing call ledgers, daily cap and bounded1200s/40steps. No upstream edits, broad grep or new model calls.
