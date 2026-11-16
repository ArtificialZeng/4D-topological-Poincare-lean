# LEAD-CX-HNF-COORDS — final handoff, 2026-11-16

Status: COMPLETE AUTHOR-COMPILED AND THROWING-AUDITED; ready for Claude's gate.
No unresolved proof step or extra supplier hypothesis remains in this packet.
No claim that the full Poincare project is complete.

Namespace Poincare4D.H1.Handle; import HNFCFinal:

```lean
hnf_coordinatesTarget_holds : hnf_coordinatesTarget
handleNormalFormTarget_holds : handleNormalFormTarget U
handleModelExistsTargetR21_holds : handleModelExistsTargetR21 U
handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode
```

The ambient manifold parameters are exactly those of the accepted H1 interfaces.
HNFCMain fills every frozen coordinate-record field for all placements.
HNFCFinal composes the accepted sign, domain and H1 chain suppliers with it.
The actual normal-form composition requires hnf_domainTarget_holds as its third
supplier; it is supplied, not left as a hypothesis.

Official attempt 001 exit 0 for each: HNFCProfile, HNFCMap, HNFCInverse,
HNFCMain, HNFCFinal, HNFCAudit. Probe exits 0: 006, 009, 011, 013, 014, 015.
All six source/snapshot/object/log hashes match their official receipts.
All modules are ≤ 300 lines. Every exit-0 module remains unedited.

HNFCAudit-001: exact-type PASS; 105 owned declarations (private/generated
included), closure 54792 constants; only propext, Classical.choice, Quot.sound.
It throws on forbidden owned declarations, unknown constants or other axioms.
Each of the four terminal axiom prints has precisely the permitted three.

Receipts: build/<Module>-001.json. Detail: REPORT.md and HNFCArtifacts.json.
Numerical diagnostics and corrected radial construction: PLAN.md, dev/num/.
The original accepted three modules were preserved byte-for-byte.
All writes stayed inside this scope; no Git mutation, network, install,
environment edit, subagent, session control or other-worker write occurred.
No further task or priority has been selected; handing this finished packet
back to Claude for the lead's acceptance/integration.
