"""Record the human-readable source-body review, with exhaustive source coverage.
Does not compile or change any mathematical source.
"""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent;E=R/'evidence-independent-fresh5-r2'
census=json.loads((E/'source-census.json').read_text())
notes={
'FinitePairTrace':{
'OriginalTrace':'Literal original OuterTorus 1, retaining the complete closed normal disk.',
'StandardTrace':'Literal loopCircle times the closed unit Disk.',
'Bidisk':'Literal Disk times Disk; no recognition assumptions.',
'isClosedEmbedding_correctedInclusion':'Composition of actual parent-inclusion and corrected-mark closed embeddings.',
'isClosedEmbedding_standardAttaching':'Product continuity and injectivity from phaseCoordinate; second coordinate equality is direct. Compact domain gives closed embedding.',
'finitePair':'Choice from the accepted sign-only actual setwise finite pair; no extra input.',
'finitePair_image':'Uses the specification of that same choice, avoiding mismatched witnesses.',
'finiteTrace':'Homeomorphisms onto the two actual embedded ranges, conjugated by finitePair and its proved range equality. Whole trace may be reparameterized.',
'finiteTrace_commutes':'Inverse law of the actual embedding-to-range homeomorphism, followed by Subtype.val. Applies to every trace point.',
},
'FiniteFamilyReplacement':{
'ZeroFilled':'Literal CorrectedNext with count zero and Fin.elim0 child signs; no standardness assertion.',
'filledOuterInclusion':'Actual parent inclusion of the original corrected full outer mark.',
'OriginalFamilyTrace':'Dependent sigma of actual OuterTorus (count i), not a list or set of centers.',
'StandardFamilyTrace':'Sigma of complete standard solid-torus traces.',
'FilledFamily':'Sigma of actual ZeroFilled blocks with independently varying counts.',
'BidiskFamily':'Sigma of actual bidisks.',
'filledFamilyMark':'Fiberwise original corrected inclusion; sigma index retained.',
'standardFamilyMark':'Fiberwise standardAttaching; sigma index retained.',
'familyParentMark':'Evaluation of the specified continuous maps on each sigma fiber.',
'FamilySource':'Ordinary adjunction quotient of actual blocks and host, using both supplied legs.',
'FamilyTarget':'Ordinary adjunction quotient of bidisks and host, using prescribed g.',
'blockFamilyHomeomorph':'Fiberwise H and H.symm; both inverse proofs are sigma congruences, and both continuity proofs use continuous_sigma and continuous_sigmaMk.',
'traceFamilyEquiv':'Fiberwise full-trace equivalences with inverse laws; an Equiv suffices for quotient transport because only cell/host topologies enter the quotient-continuity proof.',
'replacementOfRelativeMarking':'Conditional producer explicitly requires H, t, full hmark and host hhost; actual adjunctionHomeomorph uses both equalities. Arbitrary counts are not unconditionally standardized.',
'replacementOfRelativeMarking_host':'Definitional quotient formula on the host leg with Homeomorph.refl P.',
'transportedAttachment':'Explicit f composed with finiteTrace.symm; prescribed target maps can change here.',
'finiteFamilyReplacement':'Sign-only accepted finitePair plus derived trace; hhost is the inverse law of finiteTrace. Applicable to one-kink blocks, not arbitrary-count standardness.',
'finiteFamilyReplacement_host':'Definitional host identity.',
'finiteFamilyReplacement_block':'Definitional cell formula, using the same finitePair choice.',
'finiteFamilyReplacement_trace':'Source adjunction coherence followed by proved host identity; full parameter a retained.',
},
'CappedChildrenReplacement':{
'parentAttachments':'Exactly explicitAttachMap parentSign (fun _ => 1), with no older chosen raw tubes.',
'CappedChildrenSource':'Existing FamilySource with actual filled one-kink children on those explicit maps.',
'CappedChildrenTarget':'Existing FamilyTarget with transportedAttachment; no claim of original explicit zero-child target in this earlier module.',
'continuous_filledFamilyMark':'Private helper: sigma continuity from the actual corrected-inclusion closed embedding.',
'injective_filledFamilyMark':'Private helper: equality of sigma indices, then actual corrected-inclusion injectivity and sigma congruence.',
'injective_parentAttachments':'Private helper: actual explicit tubes injective and pairwise disjoint, fed into inherited family parent-mark injectivity.',
'continuous_parentAttachments':'Private helper: continuous_sigma with each specified continuous attachment.',
'cappedChildrenSourceCompact':'Surjective continuous quotient of the compact finite sigma of compact actual filled blocks and compact parent.',
'cappedChildrenSourceT2':'Genuine adjunction T2 theorem consumes both proved injectivity and continuity helpers; no topology assumed on the quotient.',
'cappedChildrenReplacement':'Specialization of finiteFamilyReplacement to every explicit parent generator; arbitrary finite parent remains retained.',
'sourceParentInclusion':'Actual adjunctionLower, with quotient continuity proof.',
'targetParentInclusion':'Actual adjunctionLower for the transported target, with quotient continuity proof.',
'isClosedEmbedding_sourceParentInclusion':'Inherited closed-embedding adjunction theorem with all four actual helper obligations supplied.',
'cappedChildrenReplacement_parent':'Definitional pointwise identity on every parent point.',
'cappedChildrenReplacement_outerMark':'Definitional restriction of parent identity to every original corrected outer parameter.',
'cappedChildrenReplacement_outerPair':'Range-composition identity applied to that pointwise formula; both range inclusions are encoded by equality.',
'positiveTwoLevelReplacement':'Concrete n=1, parent false and child false specialization; actual one-kink data at both levels.',
'positiveTwoLevelSource_nonempty':'Constructs a quotient cell point using finitePair.symm of the actual bidisk origin, in a genuine nonempty Fin 1 fiber.',
},
'ExplicitZeroChildComparison':{
'ExplicitRawZeroFilled':'Raw zero-child marking quotient with exactly the same explicitAttachMap sign zeroCount.',
'explicitZeroChildComparison':'Identity on whole parent and children; trace identity; child coherence is correctedMark_zero_kinks on every parameter; host coherence reflexive. Adjunction inverse uses the same identities.',
'explicitZeroChildComparison_parent':'Definitional identity formula on complete parent.',
'explicitZeroChildComparison_children':'Definitional identity formula on every complete zero child.',
'explicitRawOuterInclusion':'Parent corrected outer marking retained; only zero-child marking changed.',
'explicitZeroChildComparison_outer':'Definitional full outer-mark commutation.',
'exists_explicit_raw_finite_pair':'Composes the comparison inverse with the accepted actual setwise finite pair. The range proof rewrites range composition and uses that same pair specification. Does not identify CandidateTargets older tubes.',
},
'MarkedCappedChildren':{
'zeroHomeomorph_outside':'Unfolds the real zero-kink quotient homeomorphism through the bijective outside inclusion and applies e.symm_apply_apply. Outside covers the quotient because Fin 0 has no local patch.',
'zeroHomeomorph_corrected':'Uses actual zero-kink correctedMark=outerMark, then the outside equation. Literal base coordinate and full normal coordinate result.',
'baseRescale':'Positive diskScale from outerRadius 1=8 to 4, product with normal identity. Inverse and continuity inherited from actual homeomorphisms.',
'traceRescale':'circleCoordinate 0 inverse composed with circleCoordinate 1, product with full normal identity.',
'traceRescale_longitude':'circleCoordinate 0 inverse law preserves the same literal loopCircle value.',
'baseRescale_boundary':'Explicit scalar computation with circleCoordinate_symm_coe and positivity of radius. Normal equality is rfl; no reflection or extra phase.',
'childReplacement':'Only sign input: accepted original marked pair, baseRescale, and actual zeroHomeomorph inverse. No hidden framing or homeomorphism certificate.',
'childReplacement_mark':'Injectivity of the real zeroHomeomorph reduces to its inverse law, accepted full marked-pair specification, zeroHomeomorph_corrected and baseRescale_boundary.',
'explicitAttachMap_rescale':'Applies the SAME ExplicitFiniteGeneratorTubes.tube to equal products. Longitude equality is traceRescale_longitude; scaled normal coordinates are definitionally identical for every closed disk point.',
'childrenReplacement':'Sigma of sign-only childReplacement and its inverse; explicit fiberwise inverse proofs and actual sigma topology continuity in both directions.',
'tracesRescale':'Sigma of full traceRescale with explicit forward and inverse laws, preserving indices.',
'markedCappedChildrenReplacement':'AdjunctionHomeomorph into literal existing ZeroFilled. Child leg uses childReplacement_mark; parent leg uses explicitAttachMap_rescale; host homeomorphism is identity. Inherited quotient inverse checked by Quot.ind on both sum legs.',
'markedCappedChildrenReplacement_parent':'Definitional identity on every point of the original arbitrary-finite-kink parent.',
'markedCappedChildrenReplacement_child':'Definitional map on the complete actual filled child, not merely its attaching set.',
'markedCappedChildrenReplacement_outerMark':'Definitional full original corrected outer-mark preservation, including complete normal rim.',
'exists_two_level_one_kink_marked_pair':'Composes marked replacement with actual parent finite marked pair only when parent count is 1. Same chosen G works for every original parameter, for all parent and child signs.',
}}
rows=[]
for module,ds in census.items():
 assert set(notes[module])=={d['name'] for d in ds}
 source=(E/'frozen-sources'/(module+'.lean')).read_text()
 for d in ds:
  m=re.search(r'^(?:private\s+)?(?:(?:noncomputable|public|protected)\s+)*'+d['kind']+r'\s+'+re.escape(d['name'])+r'(?=\s|[({:=])',source,re.M)
  assert m
  rows.append(dict(module=module,name=d['name'],kind=d['kind'],private=d['private'],line=source[:m.start()].count('\n')+1,body_review='PASS',finding=notes[module][d['name']]))
assert len(rows)==70 and sum(not r['private'] for r in rows)==66
(E/'proof-body-audit.json').write_text(json.dumps(dict(review_scope='Every body and definition in all five complete originals, including four private helpers',source_line_count=600,source_declaration_count=len(rows),public_source_declaration_count=sum(not r['private'] for r in rows),entries=rows),indent=2)+'\n')
print('Recorded',len(rows),'body reviews')
