# LEAD-CX-A2-GAMMA handoff
Status: AUTHOR_VERIFIED; target leaf PROVED. Independent/lead acceptance pending.
The original four-dimensional topological Poincare theorem is INCOMPLETE.
Authority: Claude leads. No allocation/session/priority changes were made.

## Delivered theorem
`Poincare4D.ParentCollarLead.PCA2.outsideGammaInjective_holds`
: `Poincare4D.ParentCollarLead.PCA2.OutsideGammaInjective`.
Import `OGIMain` with this scope's objects directory on the existing Lean path.
The stronger `Poincare4D.ParentCollarLead.OGI.strip_inj` covers the closed strip:
Icc 0 1 ×ˢ Icc (-1/16) (1/16). No unresolved proof hypotheses remain for this leaf.
No original-theorem completion or integration is claimed.

## Route and mathematical content
A single constant preconditioner cannot work: J(1,0)=-J(0,0).
Use left half t∈[0,1/2] and P=[[-1,1/10],[-1/10,-1/6]].
Let h=t(1-t), x=1-2t. Exact proved bounds on P J are
  a≥11h+x/32, d≥h/10+x/256, |b|≤2h+x/256,
where b is the sum of the off-diagonal entries.
The d bound has a positive degree-four Bernstein certificate in x.
Young inequalities give Q(v,w)≥(v²+w²)/10000.
Scalar mean value theorem along segments yields left-half injectivity.
Reflection supplies the right half; the sign of gammaX separates the halves.
The other factor of gammaX is strictly positive for every u and t∈[0,1].
The exact literal requested target is also checked independently in OGIAudit.

## Numerics and consumer width
PLAN.md and dev/num/ were created before the first new Lean probe.
Grid 1001×101: min determinant ~0.09375, min left eigenvalue ~0.011806.
Numerics are exploratory; the Lean proof excludes collisions on the closed strip.
No smaller strip or change to the consumer assumptions is required.
Consumer: |u|≤norm(zeta)<radius+epsilon≤1/16 (PieceParameters.small),
and radius+epsilon≤outsideWidth (PieceParameters.outside_width).
outsideWidth is chosen existentially for base membership, not numerically fixed.

## Validation receipts
| Module | Passing probe | Official receipt | Exit | Official attempts |
|---|---|---|---|---|
| OGIBounds | 005 | build/OGIBounds-001.json | 0 | 1 |
| OGIMonotone | 008 | build/OGIMonotone-001.json | 0 | 1 |
| OGIMain | 010 | build/OGIMain-001.json | 0 | 1 |
| OGIAudit | 011 | build/OGIAudit-001.json | 0 | 1 |
All official builds followed an exit=0 probe of identical source bytes.
All commands used the supplied runners, with 240-second / 8-GiB watchdogs.
Peak official RSS <4.3 GiB. Proof modules have 92, 106, and 61 lines; audit 55.
Source/object/probe hashes are checked in VALIDATION.json; receipts retain snapshots.
Probe failures were fixed before official builds; all archives are preserved.
The supplied Imp probe's gamma name was corrected to its full namespace; run 002 passed.

Throwing audit: modules=3, owned=27, theorems=22, transitive closure=27476.
The only axioms are propext, Quot.sound, Classical.choice.
No new axioms, unfinished proofs, or forbidden proof mechanisms were introduced.
INPUTS.json freezes the three directly inspected supplier sources; unchanged at finish.
REPORT.md contains 59 lines of bounded sublemma statements and proof hints.

## Scope and handoff boundary
All writes stayed inside this scope. Environment files and external sources are unchanged.
No Git state changes, installs, network calls, subagents, or session control were used.
Initial unrelated Lean jobs were observed and preserved; no owned Lean job remains running.
Next action belongs to Claude: review/import OGIMain into the outside-diagonal consumer.
