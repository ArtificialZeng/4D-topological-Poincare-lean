# Round 6: actual regular end neighborhoods with boundary

Continue the same original goal. Round5 terminal completed0 and root read both
full sources. Independent review is running. Round4 independent review has
already PASSED in ../actual_product_consumer_peer_review/; use its two objects
instead of the now-unnecessary round4 author cache. Write ONLY round6/.
No edits to earlier sources/evidence, no agents or extra terminals, config
changes, commits or publication.

Now move inside the missing proper-product proof, not another endpoint wrapper.
Read ../PROPER_HC_SOURCE_CONTRACT.md. The reference compact h-cobordism theorem
has dimension>=6 and a DIFFEOMORPHISM output, so it cannot simply consume a
topological Whitney disk or be instantiated at five. Casson/Whitney geometry
continues in worker A.

Root has now proved actual simultaneous end control, independently PASS:
../proper_end_exhaustion/{ControlledExhaustion,ActualControlledEnds}.lean,
../proper_end_exhaustion_peer_review/{REPORT.md,evidence/verification.json}.
It constructs on the same U/W a cofinal CompactExhaustion controlling both
whole proper homotopies and loop contraction on W and both ends. The next
consumer is the start of the proper proof on Freedman printed p440: turn
these compact barriers into REGULAR end neighborhoods, under the explicitly
chosen compatible smooth atlas. Do not claim smoothing itself.

Target: on literal CappedCylinder U over a smooth Euclidean4-charted P, given
compact K inside open O of W, construct compact D with K contained in its
interior, D contained in O, and actual smooth regular frontier meeting the
two native boundary faces regularly. Then use this between sufficiently
separated stages of the existing controlled exhaustion, preserving the five
StepControl conditions. Do not assume the regular-neighborhood witness as a
field. The regularity must refer to actual constructed functions, with full
boundary restrictions. If unable to finish the full target, provide the exact
constructed geometric precursor and explain which frontier/chart step remains.

Potential concrete construction (verify before relying on it):
- W sits naturally in the boundaryless ambient P×R, with t in [0,1] and
  (t<1 or x in U). An open subset O of W is also relatively open in P×I,
  because W itself is open there. Choose an ambient open O' with
  O'∩(P×[0,1]) exactly O. The image of K is compact.
- Use smooth compactly supported bump functions on P×R with support in O'
  and value >=1 on K. Reference Manifold/RegularNeighborhood.lean includes
  the concrete finite-bump construction (private helper; reuse its argument
  in your new file if necessary, do not modify the reference).
- Choose one r∈(0,1) that is a regular value of the ambient function AND both
  restrictions x↦f(x,0), x↦f(x,1). Those three live on boundaryless manifolds,
  so existing compact-support Sard can be reused. Do not incorrectly apply
  the boundaryless RegularExhaustion theorem directly to W.
- D is the restricted superlevel in W. Compact support inside O' and the
  closed cylinder should prove compactness in W. Face-restriction regularity
  supplies the boundary behavior; provide actual proofs of the frontier and
  regularity conclusions used by the consumer.
- If D n sits between E(2*n) and E(2*n+1), the original StepControl at
  2*n+1 has input outside E(2*n+2) and output outside E(2*n+1), which should
  give control from outside D(n+1) to outside D n. Check inclusions explicitly.

Avoid expanding a generic API without using it on the same actual W.
The goal here is the regular end-neighborhood component. This is NOT the
full Morse handle structure or the later handle exchanges/cancellations;
retain those gaps explicitly. Do not introduce smooth Whitney conclusions.

Build only new files with official4.35 and audit every new public declaration,
zero diagnostics/sorry/new axioms; freeze hashes, preserve old files. Reuse
independent old objects and record provenance, no repeated old verification.
Stop at a concrete frozen result with HANDOFF/PROGRESS for synchronization.
