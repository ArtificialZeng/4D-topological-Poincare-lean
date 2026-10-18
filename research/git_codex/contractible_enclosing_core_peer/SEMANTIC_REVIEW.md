# Independent semantic review — core producer only

Target source captured at SHA256
`96e59a23f7cb22d458b60ae36493d8971d9a4aae4df4d015d106df7198034ae9`,
150 lines. Reviewer did not author the target. Semantic inspection below is
complete. The independent fresh75 kernel/native gate subsequently passed;
see REPORT.md and verification.json for the final evidence and limits.

The public theorem (lines51–56) takes a metric charted n-manifold with
`ContractibleSpace M`, p+3≤n, the actual open embedding j, and compact B inside
its image. It produces a compact actual C, B⊂C⊂rangej, and literal
`NewmanConnectivity Cᶜ (Subtype.val⁻¹rangej) p`. Neither hconn, hnewman nor any
expected ambient H is supplied as input.

1. Lines22–30 identify the subtype univ with the original M by identity on
   underlying points. Contractibility is transferred through that actual
   homeomorphism. Lines31–46 similarly identify the actual complement of the
   same `e '' halfDisk` with `univ \\ e '' halfDisk`. Both maps preserve the
   original point. The existing contractible-difference nullhomotopy is composed
   with the inverse map, and the composite is proved equal to the original f.
   The result therefore lives in the original complement, not a larger target.
2. Lines57–96 preserve the exact construction from
   `CellEngulfing.exists_enclosing_core_with_connectivity`: the local allCharts
   atlas still uses the original chartAt and topology; r=2R is positive,
   e(x)=j(r•x), and C=e''halfDisk. The compact preimage bound supplies B⊂C by
   the inverse-scaling calculation; compactness and C⊂rangej refer to the same C.
   The atlas change adds no smooth/PL/global triangulation premise and the
   output connectivity is independent of the auxiliary atlas choice.
3. Lines97–109 produce a real point in rangej outside C using the norm-one
   coordinate vector in Disk n, injectivity of e, and the half-radius bound.
   The coordinate exists because p+3≤n implies n>0. Thus the connectivity
   structure's nonempty field is actually supplied, not inferred from an empty
   parameter family or contradictory premise.
4. Lines110–132 transfer the original inside maps through the point-preserving
   nested-subtype homeomorphism with rangej\\C. The range is contractible because
   j is an actual homeomorphism onto its image. This does not assume M's image
   is a single global chart or change the original j.
5. `NewmanProblem.lean:13` defines ambient maps for k≤p and inside maps for
   k+1≤p. The reused `PuncturedCellConnectivity.lean:65` needs k+2≤n. Both uses
   are justified by p+3≤n. At n4,p1 the ambient fields concern S0 and S1, and
   the inside field S0; no p2/n4 or S2 connectivity is claimed.
6. Lines134–148 use the actual E4 closed unit ball with j=id, prove 0∈C and
   Cᶜ nonempty, and retain the same connectivity. This is a nonvacuous core
   example. Since range(id)=univ, it does not exhibit a new finite edge outside
   an old small cell and is not the downstream DS005 engulfing fixture.

No semantic blocker was found. The theorem is the needed contractible
replacement for the sphere-equivalence branch of the enclosing-core lemma.
It does not itself construct ambient H, include a finite spine, prove compact
moved support, embed rays, construct tubes, or establish Poincare recognition.
The exact reference-source and native-object provenance is a separate gate;
DeepSeek's mixed overlay is not treated as accepted evidence.
