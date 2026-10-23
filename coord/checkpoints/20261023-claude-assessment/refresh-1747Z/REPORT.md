# Original finite Stage retained boundary

Status: AUTHOR-COMPILED, exact frozen target proved. Six final official builds, ALL38 / private0 / generated5, standard three axioms only, owned safety and exact raw consumer PASS, zero final warnings. See VERIFICATION.json. Independent semantic review remains pending at the full Stage atlas milestone.

## Exact mathematical content
The original Stage quotient is unchanged. On block at depth d in prefix height N, retain its original physical boundary except: remove the strict normal interior of the incoming corrected mark when d>0; remove all actual outgoing explicit tube interiors when d<N. Thus the root's incoming solid torus and terminal outgoing solid tori remain in full. No cap is added, and no manifold-boundary equality is put into the definition.

The proof establishes compatibility on each literal `InfiniteCorrected.Edge.seam`. For both endpoints, membership is equivalent to the same original normal radius equality. Exact disjointness between outgoing periodic tubes and the incoming full outer collar prevents unintended removal of the other side. Longitude-radius reparameterization uses the same explicit tube and preserves strict normal interior, not an arbitrary isotopy or a chosen replacement tube.

`Relation.EqvGen` induction then proves saturation under precisely the original corrected seam equivalence. This gives the full quotient preimage, and hence an iff for every point in every original block. A finite union of compact original closed retained pieces proves compactness and closedness in the original T2 Stage. Zero-height reduces to the original block boundary. Final consumers additionally preserve EVERY root marking parameter and EVERY terminal outgoing tube parameter.

## Sources and dependencies
- Original finite prefixes and original corrected equivalence: `actual_corrected_infinite_casson` 237efa5357528f89818a110de24eb6e503389e6f; canonical `InfiniteCorrectedBlockRelation`.
- Literal local corrected retained boundary: `actual_corrected_attachment_boundary` ec859a7d35b8e98b74fd789635ab8fe05b8ee54f. Reuses local closedness and seam characterizations, rather than reproving the old atlas.
- Original `ExplicitFiniteGeneratorTubes.tube_avoids_outerCollar` and actual normal scaling. All imported as existing compiled objects.
- Intended mathematical consumer: original finite Stage boundary-compatible charts, then Freedman 1982 pp.389-392 geometric setup. This elementary boundary bookkeeping is not a claim to prove 4.3 or 4.4.

## Remaining obligations
Equality of this retained subset with a manifold boundary requires actual charts and compatibility. Claude independently owns the corrected ONE-parent/finite-children atlas; it is not assumed or duplicated here. Arbitrary finite Stage chart assembly and smooth compatibility, prescribed geometric Kirby framing, reembedding 4.3-5.1, infinite Casson standardness/controlled shrinking, embedded Whitney/DET, proper cancellation and SAME-W product remain open.

## Honest failed attempts
Local001 had an iff-tactic error; Local002 was explicitly stopped after that known source error was recognized still present, preserving its exit -15 receipt. Local003 exposed an underspecified dependent-map application and a propositional simplification remainder. Local004 retained that remainder. Local005 compiled with two tactic-style warnings; Local006 fixes those warnings without disabling lint. These are Lean implementation repairs, not three independent failed mathematical routes.

Independent mathematical review is pending at the full Stage atlas milestone. Original theorem remains incomplete. No public push; no other author source changed.
