# COMPLETE — LEAD-CX-PCOLL-JUNCTION, continuation 2

Requested local allocation ACHIEVED. Exact A2 frozen uniform target is proved for both signs with ONE eta,c for BOTH junctions. Original full poincare_4d_topological remains INCOMPLETE. No global Poincare completion or new independent lead acceptance is claimed.

## Exact API

```lean
import PCJJunctionUniform3
open Poincare4D.ParentCollarLead
example : junctionUniformTarget := junctionUniformTarget_holds
example : pcollA3JunctionTargetR2 := pcollA3JunctionTargetR2_holds
```

Names are fully qualified under Poincare4D.ParentCollarLead. The first type is the exact definition from the A2 scope's frozen PCA2JunctionUniform.lean, not a locally weakened restatement. The second follows by its frozen forgetful theorem. No missing model/error/coercivity hypotheses remain in these theorems beyond the frozen target's explicit IsProfile/threshold assumptions.

## New official evidence, all exit 0

- build/PCJTransfer3-001.json: 293-line actual uniform coercivity + whole-box smoothness packet. Probe 064 exit 1 (one addition-order mismatch), corrected probe 065 exit 0 BEFORE official build. One fresh strike.
- build/PCJJunctionUniform3-001.json: exact frozen junctionUniformTarget_holds and original per-junction corollary. Probe 066 exit 0; no strikes.
- build/PCJAudit3-001.json: exact-type/source/supplier/constant-closure throwing audit. Probe 067 exit 0; no strikes.

Audit: 26 owned mathematical/check modules; 188 owned declarations; 4 frozen A2 supplier declarations; 171 theorem declarations including generated auxiliaries. Full closure 36,871 constants; exactly propext, Classical.choice, Quot.sound. All unknown constants throw, unsafe/partial/nonstandard axioms rejected, owned/frozen implemented-by flags rejected. The only empty-module exceptions are source-bound PCJExactTypes and PCJExactTypes2 (example commands export no constants). The audit metaprogram is outside mathematical roots. All 28 accepted modules' latest local official receipts exit 0; prior modules were not needlessly rebuilt.

## Shared constants and transfer

Before j,delta,profile: a=2*jRL negative; C=1+(a+2)*jB; p=1/(2*C^2); cutoff derivative bound B from pcj_cutoff_bound; Ke=5+16*jB; Kc=3+4B+(a+6)*jB; epsilon=p/(128Ke).
Choose cs from pcj_exists_strip_threshold2 (its proof uses min(1/1024,1/(16*(1+(a+2)*jB)))); c=min(cs,p/(128Kc)). At the SAME epsilon, pcj_joint_uniform2 provides r_false,r_true; choose r=min(r_false,r_true), eta=min(r/8,1/1024). No j occurs in these final choices. Both signs are quantified in the final target. Eta<0.009 and c<=1/1024<1/8.

Transfer chain was written in TRANSFER3_CHAIN.md BEFORE code, and dev/num/pcj_transfer3_check.py/json/log was completed first. Six illustrative finite-bound cases (both signs, B=Bcut=2,4,8); each has 1520 high-precision active-overlap points +4221 full-strip float points. All sampled mismatch/full-error budgets pass. Decimal/log arithmetic resolves overlap widths below double resolution. NUMERIC ONLY: no computed value enters Lean.

Formal chain: u=1-phi*(1-D/W) stays in [0,1]; t=D/W is kept separately in the weight derivative. Active cutoff/cone overlap forces W>=eta, so mismatch <=c*(a+2)*jB<=1/16. The strip model has >=p/8*nsq. Independent-depth local C1/Taylor and full profile/weight/cutoff estimates yield actual derivative norm error <=p/64*norm(v), hence paired error <=p/16*nsq and actual coercivity >=p/16*nsq. Integrate on the negative-depth box, shift to the closed parent side, infer injectivity/derivative invertibility, apply IFT for the open image. These steps now all have compiled producers/consumers.

## Frozen supplier and preservation

A2 source: /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2/source/PCA2JunctionUniform.lean
Supplier receipt: its build/PCA2JunctionUniform-001.json, exit 0.
Verified source/snapshot hash: 00ea9fac23206b4cfc619d1b558375370650adab0d38719795ce44b67226e601.
Verified object hash: e5167438c7f9f3e1dc2aa3e1bd841545cc814dc5375f214ab94eb060086051e2.
A byte-identical supplier object is staged at objects/PCA2JunctionUniform.olean; imports/PCA2JunctionUniform/PROVENANCE.json records this. No supplier source or environment/configuration was edited. Import this scope's objects with the existing prepared dependency path; the A2 worker already has the same frozen supplier object in its own objects directory.

Old failed PCJTransfer/PCJTransfer2 and other capped candidates/logs remain unchanged. Final Transfer3 matches successful probe 065; every owned source matches its official source hash/snapshot. Every module <=400 lines. No network, agents, state-changing Git, installs, outside-scope writes, account/security/automation changes or public push.

## Entry points

REPORT.md: current completed status first; historical per-module log retained below.
TRANSFER3_CHAIN.md: pre-code inequality derivation (manifest-bound, unchanged after audit).
EVIDENCE3.json: exact claims, formulas, receipts, hashes, provenance and original-theorem limitation.
EVIDENCE3.sha256: 161 bound source/snapshot/object/log/environment/supplier/numeric files; Audit3 checks them before closure traversal.
continuation_history/before_continuation3_*.md: previous terminal documents preserved.

No remaining mathematical obligation for this requested junctionUniformTarget allocation. Lead integration/independent gate review is outside this author scope. No original full theorem completion claim.
