from pathlib import Path
from collections import Counter
import re,json,hashlib,datetime
ROOT=Path('/Users/zeng/Lean4D-worktrees')
OUT=ROOT/'claude-q/research/git_codex/lead_obligation_register'
SC=json.loads((OUT/'scopes.json').read_text())
CP='integration/coord/resumptions/20261114-checkpoint/CHECKPOINT.md'
CU='integration/coord/resumptions/20261110-claude-lead/CURRENT.md'
BOARD='integration/coord/lead/STATUS_BOARD.md'
ROUTE='integration/docs/CLAUDE_LEADER_HANDOFF.md'
P='PROVED (unconditional)';C='CONDITIONAL';F='FROZEN-OPEN';D='DESIGN-OPEN';N='NOT STATED';U='UNKNOWN'
items=[]; reads={};index={}
for key,scope in SC.items():
 for p in sorted((ROOT/scope/'source').glob('*.lean')):
  lines=p.read_text().splitlines()
  for i,l in enumerate(lines):
   m=re.match(r'\s*(?:(?:noncomputable|protected|private)\s+)*(?:def|theorem|lemma|structure|abbrev)\s+([^\s({:]+)',l)
   if m:index.setdefault((key,m[1]),[]).append((str(p.relative_to(ROOT)),i+1))
def evidence(path,line):
 if ':' not in path and path in SC:path=SC[path]
 p=ROOT/path
 s=p.read_text().splitlines()
 if path==BOARD:
  anchor=next(i+1 for i,l in enumerate(s) if l=='## Critical path and where each node stands')
  line+=anchor-11
 assert 1<=line<=len(s),(path,line)
 reads[path]=hashlib.sha256(p.read_bytes()).hexdigest()
 return {'path':path,'line':line,'quote':s[line-1].strip()}
def add(id,row,lean,key,state,doc,line,deps=(),size='none given',note='',gate=None,source_size=None):
 if key=='gp' and doc=='PROOF_DAG.md':doc='PROOF_DAG.initial.md'
 ev=[evidence((SC[key]+'/'+doc) if key in SC and (doc.startswith('source/') or '/' not in doc) else doc,line)]
 scope=SC.get(key,key)
 if lean!='NOT STATED IN LEAN' and (key,lean) in index:
  q,n=index[(key,lean)][0];ev.insert(0,evidence(q,n))
 if gate:
  assert (ROOT/'claude/research/git_claude/lead_accept'/gate).is_dir(),gate
  ev.append({'gate':gate})
 items.append(dict(id=id,ledger_row=row,lean_name=lean,scope_path=scope,state=state,evidence=ev,depends_on=list(deps),size=size,source_size_verbatim=source_size or size,notes=note))
# Rows 1–7: do not infer closure of the original geometry from percentages.
add('R01.END',1,'Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product','codex/research/git_codex/universe_actual_puncture_smoothing',C,'codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean',12,['R13.PRODUCT'],note='Literal product hypothesis is lines 15–34; supplied smoothing is line 39. Ordinary original-manifold assumptions are domain assumptions.')
add('R02.W',2,'NOT STATED IN LEAN','integration/coord/resumptions/20261110-claude-lead',U,CU,113,note='Ledger says 100% for proper homotopy/W/initial end control. Looked at CURRENT §4–5, checkpoint §4, route §2 and OriginalRealizationTerminal. No single exact row-2 output theorem was identified; R04.ORIGINAL packages actual W/control data.')
add('R03.SMOOTH',3,'Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing','codex/research/git_codex/universe_actual_puncture_smoothing',P,'codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean',39,note='Source-inspected use of the smoothing theorem, not a new build. Smoothing contract only.')
add('R04.ORIGINAL',4,'Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition','survey',P,'ROWS_STATE.md',55,note='Original all-stratum realization on the same W, not improved relative 2/3 decomposition.')
add('R04.COLIMIT',4,'Poincare4D.CountableBufferedAttachments.actualCountableHomeomorph','survey',P,'ROWS_STATE.md',58,note='Original source-colimit global assembly; supplied original Morse data are its domain.')
add('R04.RELATIVE',4,'NOT STATED IN LEAN','survey',D,'ROWS_STATE.md',60,['R15.H1','R15.H2'],note='Improved relative extension has named H1/H2 ports; no complete producer. This entry records the row-4 boundary, not a separate extra H1/H2 leaf.')
for row,line,note in [(5,116,'Finite stages only; exact residual finite-stage/marked-pair producer not identified.'),(6,117,'Full original intersection-removal assembly not identified.'),(7,118,'Normal-tube/framing preparation does not yield an embedded Whitney disk.')]:
 add(f'R{row:02d}.RESIDUAL',row,'NOT STATED IN LEAN','integration/coord/resumptions/20261110-claude-lead',U,CU,line,note=note+' Looked at CURRENT §5, checkpoint §4 and route §6; bounded sources do not enumerate this row completely. No closure inferred from 85–99%.')
# Row 8 / Theorem 5.1, subrows 1–8.
add('R08.T51',8,'sourceTheorem51TargetR3','pc',F,'HANDOFF.md',3,['R08.8.ITERATION','R08.7.SMOOTH'])
add('R08.1.PREFIX',8,'prefixComparisonTarget_holds','prefix',P,'HANDOFF.md',3,size='M',note='Corrected finite-prefix quotient comparison only.',gate='AcceptPrefixComparison')
add('R08.1.INPUT',8,'NOT STATED IN LEAN','pc',D,'DECOMPOSITION_R3.md',9,['R05.RESIDUAL'],size='L',source_size='DESIGN-OPEN/L',note='Full source category, geometric input realization and terminal reductions still require design; no full input-realization statement is identified.')
add('R08.2.SPINES',8,'spinesR3Target_holds','spines',P,'HANDOFF.md',6,gate='AcceptSpinesR3',note='Finite topological spine record for every T,m; no smoothness hypothesis.')
add('R08.2.SMOOTH',8,'smoothStageTarget','ss',F,'PROOF_DAG.md',7,['R08.2.SEAM','R08.2.A0','R08.2.A1','R08.2.A4','R08.2.A2','R08.2.A5'])
add('R08.2.SEAM',8,'singleSeamRoundingTarget','ss',P,CP,66,note='Checkpoint §3 lists single-seam rounding as proved via board and AcceptStageBaseA5R3; old DAG OPEN superseded.',gate='AcceptStageBaseA5R3')
for id,name,sz,line in [('A0','stageTopologyTarget','M',45),('A1','blockBoundaryTarget','L',46),('A4','childCollarTarget','M',49)]:
 # Exact A0/A1/A4 target names are not asserted; use documented fulfilled block obligations.
 add('R08.2.'+id,8,'NOT STATED IN LEAN','ss',P,BOARD,21,size='none given',note=f'{id} block-geometry component reported PROVED by board; exact leaf declaration not identified. Original source budget is numeric, so categorical size is none given.',gate='AcceptStageBaseA5R3')
add('R08.2.JUNCTION',8,'junctionSmallTarget_holds','a2',P,BOARD,66,gate='AcceptPCollJunctionSmall')
add('R08.2.A2',8,'pcollA2CertifiedTargetR2_of_junctionSmall','a2',C,'HANDOFF.md',31,['R08.2.JUNCTION','R08.2.INJ','R08.2.EMB','R08.2.OFF','R08.2.NEG'])
for id,name,line in [('INJ','FundamentalInjectivityProduced',57),('EMB','EmbProduced',53)]:
 add('R08.2.'+id,8,name,'a2',F,'HANDOFF.md',line,note='Window-dependent readout reductions and local inverses do not supply global injection/open image.')
add('R08.2.OFF',8,'offTubesAnnulusProduced_of_inj','ts',C,CP,61,['R08.2.INJ'],note='Residual implication only; not unconditional off-tubes geometry.')
add('R08.2.NEG',8,'SmoothNegProduced','a2',F,'HANDOFF.md',38,note='Endpoint-neighborhood and integer-window gluing remain open in a2_tubes_smooth scope.')
add('R08.2.A5',8,'smoothStage_of_A2certified_of_common_cases','a5',C,'HANDOFF.md',21,['R08.2.A2','R08.2.LOCAL','R08.2.OUTSIDE','R08.2.CONE'])
for id,name,line in [('LOCAL','BoundaryLocalCaseTargetR4',24),('OUTSIDE','BoundaryOutsideCaseTargetR4',25),('CONE','BoundaryConeCaseTargetR4',26)]:
 add('R08.2.'+id,8,name,'a5',F,'HANDOFF.md',line,note='Common-chart locality, phase compatibility and partial A1 shape work are adapters; no case inhabitant claimed.')
# Row 3 retained results / revised open geometry.
for id,name,ln in [('MERIDIAN','r2_secondMeridianNullTarget_holds',93),('PI1','r2_lowSpinePi1Target_holds',93)]:
 add('R08.3.'+id,8,name,'r34',P,BOARD,ln,note='Frozen nonterminal/pinned-prefix domain only; R2 transfer accepted.',gate='AcceptRow3R2Transfer')
for id,name,line in [('GEOMETRY','torusTransverseOnceTarget',63),('DUAL','a9Target',64)]:
 add('R08.3.'+id,8,name,'r4' if id=='DUAL' else 'r34',F,SC['r4']+'/PROOF_DAG.md',line,['R08.2.SMOOTH','R08.GP.DISK'],size='L' if id=='DUAL' else 'none given',source_size='L' if id=='DUAL' else 'M–L')
for id,name in [('COMPRESSION','torusCompressionBridgeTarget'),('VISIBLE','visibleInfiniteBridgeTarget'),('TERMINAL','terminalReductionTarget')]:
 add('R08.3.'+id,8,name,'r34',F,'HANDOFF.md',32,note='Revised row3 geometry/coverage bridge remains open; no claim from rev1 dualCap fills this target.')
# Fourteen frozen assembly leaves, excluding row3 A9.1 and separate terminal reduction.
leafspec=[('MOVES','lemma31MovesTarget',65,'L',['R08.GP.DISK','R08.GP.IMMERSION']),('NEGL','geometricDualNegligibleTarget',66,'L',['R08.GP.LOOP','R08.GP.DISK']),('NBHD','towerNeighbourhoodTarget',67,'L',['R08.2.SMOOTH','R08.4.MOVES','R08.4.NBHD_MODEL']),('SUB','subTowerTarget',68,'M',['R08.2.SMOOTH']),('GRAFT','graftTarget',69,'none given',['R08.4.SUB','R08.1.PREFIX']),('GRAFTPI1','graftPi1Target',70,'L',['R08.4.GRAFT','R08.4.WORDS']),('RESTRICT','restrictTowerTarget',71,'M',['R08.2.SMOOTH']),('SHADOW','embeddedShadowStrong',72,'L',['R08.4.GRAFT','R08.4.MOVES']),('COLLAR','collarCorrectionTarget',73,'L',['R08.4.MOVES','R08.4.NEGL']),('CHAIN','collarChainStepTarget',74,'L',['R08.4.SHADOW','R08.4.COLLAR']),('TRIANGULAR','triangularStageTarget',75,'L',['R08.4.CHAIN','R08.4.FRAMING']),('FIVE','addendumFiveTarget',76,'L',['R08.4.ADDENDUM']),('SEVEN','addendumSevenTarget',77,'L',['R08.4.ADDENDUM'])]
for id,name,line,sz,deps in leafspec:
 add('R08.4.'+id,8,name,'r4',F,'PROOF_DAG.md',line,deps,size=sz,source_size='M–L' if id=='GRAFT' else sz)
add('R08.4.ALL',8,'row4_of_leaves','r4',C,'PROOF_DAG.md',22,['R08.3.DUAL']+['R08.4.'+x[0] for x in leafspec],note='Fourteen leaves = A9 + the thirteen B leaves. Row3 transverse-once and terminal reduction are separate.',gate='AcceptRow4Design')
add('R08.4.TERMINAL',8,'terminalRow4Reduction','r4',D,'PROOF_DAG.md',78,note='A Prop exists at R4DStatements:446; route/input reassembly remains design-open, so not an absent Lean declaration.')
for id,line,desc in [('NBHD_MODEL',67,'Tubular neighborhood of an immersed disk with normal crossings equals a smooth kinky handle.'),('WORDS',70,'Realization of the common word system.'),('FRAMING',75,'Relative Euler class/framing object has no library object in the source.'),('ADDENDUM',76,'Inductive step of Theorem 3.2 not formalized.')]:
 add('R08.4.'+id,8,'NOT STATED IN LEAN','r4',N if id in ['FRAMING','ADDENDUM'] else D,'PROOF_DAG.md',line,size='none given',note=desc+' Looked in R4DStatements/R4DAssembly and rows34 revised target files; no separate exact leaf target found.')
# General position: coordinate targets do not close native leaves.
add('R08.GP.AVOID',8,'translationAvoidanceTarget_holds','gp',P,'PROOF_DAG.md',9,gate='AcceptGPLayerDesign')
add('R08.GP.SUPPORT',8,'supportedAvoidanceTarget','gp',F,'PROOF_DAG.md',33,note='Supplier object/import blockage recorded; no build attempted here.')
add('R08.GP.LOOP',8,'loopAvoidanceTarget','gp',F,'PROOF_DAG.md',34,['R08.GP.SUPPORT'])
add('R08.GP.DISK',8,'diskTransversalityTarget','gp',F,'PROOF_DAG.md',21,['R08.GP.SARD','R08.GP.IMMERSION','R08.GP.BRIDGE'])
for id,line,desc in [('CHARTS',37,'Native continuous loops to finite smooth chart pieces.'),('COVER',38,'Finite native chart-cover induction preserving earlier avoidance.'),('SARD',39,'Relative Sard/critical-value producer in dimension 4→4.'),('IMMERSION',40,'Relative immersed disk production from null homotopy.'),('BRIDGE',36,'Chart-coordinate/R2 oriented finite-ledger bridge.')]:
 add('R08.GP.'+id,8,'NOT STATED IN LEAN','gp',D,'PROOF_DAG.md',line,note=desc+' No standalone exact target located in GPLStatements; native manifold supplier remains design-open.')
# Rows 5–8 of the reembedding decomposition.
for n,line,desc,deps in [(5,13,'Mitosis/truncation with shifted relative inputs and complement preservation.',['R08.4.ALL']),(6,14,'Boundary-fixed engulfing and full controlled iteration.',['R08.5'])]:
 add(f'R08.{n}',8,'NOT STATED IN LEAN','pc',N,'DECOMPOSITION_R3.md',line,deps,size='L',source_size='DESIGN-OPEN then L',note=desc+' Source explicitly says no full proof-ready statement/complete producer.')
add('R08.7.TOPOLOGY',8,'correctedUnionTarget_holds','pres',P,'HANDOFF.md',3,gate='AcceptCorrectedPresentation')
add('R08.7.SMOOTH',8,'SBDefiningData','pc',D,'DECOMPOSITION_R3.md',15,['R08.5','R08.6','R08.2.SMOOTH'],size='L',source_size='DESIGN-OPEN/L',note='Strict interior nesting, actual standard slices and compatible finite smooth exteriors remain construction work; topological adapter is not full SB data.')
add('R08.8.ITERATION',8,'NOT STATED IN LEAN','pc',N,'DECOMPOSITION_R3.md',20,['R08.4.ALL','R08.5','R08.6','R08.7.SMOOTH'],note='controlledIteration_to_SourcePlacement: faithful full controlled geometric input still must be described; no claimed implication from fragments.')
for id,name in [('COLLAR','admissibleCollarTarget'),('LIFT','collarLiftTarget'),('RAW','rawStageComparisonTarget'),('RAWCASSON','rawCassonComparisonTarget')]:
 add('R08.8.'+id,8,name,'pc',F,'HANDOFF.md',3,['R08.T51'] if id=='LIFT' else [],note='Separate existence/comparison on the same selected source; local standard-model chart does not supply global data.')
add('R08.8.LOCAL',8,'localCollarTarget_holds','lc',C,'HANDOFF.md',7,['R08.T51','R08.8.CHART'],note='The same source placement and a supplied root-chart configuration are explicit inputs; no global chart producer.')
add('R08.8.CHART',8,'NOT STATED IN LEAN','lc',D,'HANDOFF.md',9,note='Global root-chart configuration in the controlled construction remains unsupplied; local coordinate chart is not its existence.')
add('R09.SHRINK',9,'CountableSphereShrinking.exists_homeomorph_fixing_closed_of_finite_largeFiberValues','beta',P,'PROOF_DAG.md',61,note='Generic row-9 consumer proved/reviewed; actual beta input control is R10.B8. Conditional application is recorded separately.')
# Row 10: ideal models, actual association, beta and common quotient.
for id,name,scope in [('DISKS','idealDiskFamily_holds','ideal_disk_heights'),('STEP1','idealStepOne_holds','ideal_step_one'),('LEMMA81','idealLemma81_holds','ideal_lemma81'),('STEP2','idealStepTwo_holds','ideal_step_two'),('STEP3','idealStepThree_holds','ideal_step_three')]:
 add('R10.I.'+id,10,name,'claude/research/git_claude/'+scope,P,CU,145,gate='AcceptIdealTheorem81',note='Ideal path-design model only; gate includes ideal endpoint, not actual geometric association.')
add('R10.I.END',10,'idealTheorem81_holds','claude/research/git_claude/ideal_step_three',P,CU,145,gate='AcceptIdealTheorem81',note='Ideal Theorem 8.1 endpoint; actual alpha recognition later consumes this supplier.')
for id,name in [('CODE','treePathDesignOf_holds'),('QUOTIENT','actualAlphaDesignQuotient_holds'),('RECOGNITION','actualAlphaRecognition_holds')]:
 add('R10.A.'+id,10,name,'alpha',P,'HANDOFF.md',9 if id=='CODE' else 10 if id=='QUOTIENT' else 11,gate='AcceptActualAlphaProofs',note='Exact frozen model target on supplied coherent code/separated disks; actual geometric association is separate.')
for id,name,line in [('ASSOC','geometricAssociationProducerTarget',57),('MEETING','jointAssociationMeetingProducerTarget',58),('UPPER','Meeting.upperDiagonalControlTarget',58),('RECOGNITION','Meeting.recognitionTarget',59)]:
 add('R10.J.'+id,10,name,'joint',F,'HANDOFF.md',line,['R08.T51'] if id=='ASSOC' else ['R10.J.ASSOC'] if id=='MEETING' else ['R10.J.MEETING'],note='Type/Prop contract compiled; finite ordered association does not instantiate full geometry.')
for id,desc in [('FRONTIER','Exact printed frontier intersection identity and open next-attaching-face model.'),('EXTENSION','Full compact design extension and remaining frontier collar pieces.')]:
 add('R10.J.'+id,10,'NOT STATED IN LEAN','joint',N,'HANDOFF.md',77 if id=='FRONTIER' else 79,['R10.J.ASSOC'],note=desc+' Existing contract only freezes containment; source explicitly retains this design gap.')
# B0 is owned by row8; B1–B11 are canonical row10 obligations.
add('R10.B1',10,'geometricAssociationProducerTarget','joint',D,SC['beta']+'/PROOF_DAG.md',53,['R08.T51','R10.J.ASSOC'],size='L',note='Associated ordered S(T), coherent sibling choices and Theorems 5.2–5.3. Same geometric association contract as R10.J.ASSOC, different documented B1 output; not a new independent supplier.')
add('R10.B2',10,'actualBetaDesignIdentificationTarget','beta',F,'PROOF_DAG.md',54,['R10.J.MEETING','R10.J.FRONTIER','R10.J.EXTENSION'],size='L',note='Same alpha Phi_S realized in actual K; comparison g needs all seam/height/frontier equations.')
add('R10.B3',10,'NOT STATED IN LEAN','beta',D,'PROOF_DAG.md',55,['R10.B2','R10.I.DISKS'],size='L',note='Actual transported disjoint flat disks, hole/gap incidence and diagonal bounds. Looked in BetaPresentation/targets and joint contract; requirements are fields, not an identified geometric producer theorem.')
add('R10.B4',10,'betaCollarSeparationTarget','beta',F,'PROOF_DAG.md',56,['R10.B2','R10.B3'],size='M')
add('R10.B4.PROPER',10,'BetaInteriorGeometry.proper','bi',F,'HANDOFF.md',21,['R10.B2','R10.B3'],note='Properness of actual B.q; record-field obligation. Closed relation/compact-fiber/closed-map proof missing.')
add('R10.B4.BOUNDARY',10,'BetaInteriorGeometry.boundary_singleton','bi',F,'HANDOFF.md',21,['R10.B4'],note='Singleton q-fibers on actual negative face; exact field spelling verified/fixed below.')
add('R10.B4.METRIC',10,'NOT STATED IN LEAN','beta',D,'PROOF_DAG.md',56,['R10.B4.PROPER'],size='M',note='Metric model equation and quotient realization for actual beta. Looked in beta and capped-layer contracts; no actual model producer located.')
add('R10.B5',10,'actualBetaDesignIdentificationTarget','beta',F,'PROOF_DAG.md',57,['R10.B2','R10.B3','R10.J.MEETING'],size='L',note='Whole-design representative equation and same selected quotient r. Shares a target with B2; retained as one B2/B5 decomposition unit in counts until deduplicated below.')
add('R10.B6.SOURCE',10,'NOT STATED IN LEAN','beta',U,'PROOF_DAG.md',58,['R08.T51'],source_size='M–L',note='Actual X minus negative face is R4. Source explicitly says no exact producer was located; not evidence that no Lean declaration exists anywhere. Looked in beta DAG and joint/interior scopes.')
add('R10.B6.TARGET',10,'NOT STATED IN LEAN','beta',D,'PROOF_DAG.md',58,['R10.A.RECOGNITION','R10.J.MEETING'],source_size='M–L',note='Actual Y interior identification must match selected design and negative collar; ideal interior theorem alone does not supply it.')
add('R10.B7',10,'betaSphereMap','beta',D,'PROOF_DAG.md',59,['R10.B4.PROPER','R10.B4.BOUNDARY','R10.B6.SOURCE','R10.B6.TARGET'],size='M',note='Actual sphere compactification comparison and proper interior restriction; sphere map expression alone is not a producer.')
add('R10.B8',10,'betaSphereControlTarget','beta',F,'PROOF_DAG.md',60,['R10.B7','R10.J.UPPER','R10.B3'],source_size='M–L',note='Actual finite large fibers, nowhere-density and closed regular collar/infinity protection.')
add('R10.B9',10,'actualBetaRecognitionFromControl_holds','cuts',C,'HANDOFF.md',7,['R10.B8','R10.B4.PROPER','R10.B4.BOUNDARY','R10.B4.METRIC'],gate='AcceptBetaCappedLayers',note='Literal recognition target from control, interior conditions and metric model; B10 marked-cut residual discharged by capped layers.')
add('R10.B10',10,'cappedLayers_holds','cuts',P,'HANDOFF.md',4,gate='AcceptBetaCappedLayers',note='Frozen capped-layer construction, replacing the old open B10 localization/marked-cut residual. Actual geometric beta inputs still needed by R10.B9.')
add('R10.B11',10,'actualBetaToCommonQuotientTarget','beta',F,'PROOF_DAG.md',63,['R10.B5','R10.B9','R08.8.RAWCASSON','R08.8.LIFT','R10.COLLAR'],note='SAME P.X, q_alpha/Y, selected r and prescribed full normalized collar.')
add('R10.COLLAR',10,'FullCollarNormalizationTargetR3','skel',F,'SKELETON_R3.md',180,['R10.B11.EXT'],note='Optional setwise-to-full-collar normalization is not automatic relative standardness.')
add('R10.B11.EXT',10,'NOT STATED IN LEAN','beta',D,'PROOF_DAG.md',63,note='Actual marked radius/collar comparison or admissible transition-extension producer; no exact producer located. Looked in beta, collar endpoint and H45 DAG contracts.')
add('R10.COMMON',10,'CollarEndpoint.ofCommonQuotient','beta',C,'PROOF_DAG.md',43,['R10.A.RECOGNITION','R10.J.MEETING','R10.B11'],note='Generic endpoint requires actual common-Y relative approximations and matching collar equations.')
# Rows 11–14: original consumers, not a replacement proof route.
add('R11.DET',11,'NOT STATED IN LEAN','integration/docs',D,ROUTE,127,['R08.T51','R10.COMMON'],note='Actual embedded separated Whitney disks / simply-connected DET and move application chain remain unassembled. Exact overall output statement not identified in bounded sources; H3/H4/H5 leaves are detailed below.')
add('R11.CAPFINGER',11,'pairPreparation_of_label','codex-2/research/git_codex/lead_cap_finger_r12',C,BOARD,102,['R11.CAPINPUT'],note='PARKED, no consumer; not on asserted active critical path. Conditional case-B adapter only.',gate='AcceptCapFingerR12')
add('R11.CAPINPUT',11,'NOT STATED IN LEAN','codex-2/research/git_codex/lead_cap_finger_r12',U,BOARD,102,note='Exact parked case-B hypothesis list not reconstructed; looked at board acceptance entry. No active producer or terminal edge claimed.')
add('R12.CANCEL',12,'cancellationProductTarget_holds','cancel',P,CP,62,gate='AcceptH6CancellationFull',note='Generic frozen cancellation target proved; does not construct actual exchanged collared chunk/presentation.')
add('R12.ACTUAL',12,'oneChunkTarget','h6',C,'PROOF_DAG.md',12,['R16.H6.E','R12.CANCEL'],note='Actual one-chunk result still requires exchange certificate/presentation; cancellation alone does not supply it.')
add('R13.PRODUCT',13,'OwnRealizationProduct','term',F,'source/OriginalRealizationTerminalTarget.lean',50,['R13.BLOCKS'],note='Universal product for every own realization. Literal original bare-product input is stronger; this own-U solver is sufficient by the independently proved terminal. No reverse equivalence is asserted.')
add('R13.BLOCKS',13,'OwnRealizationBlockCharts','term',F,'source/OriginalRealizationTerminalTarget.lean',60,['R16.H7','R13.UNIVERSAL'],note='Universal over all required N,h,p,c,hc,U,R; one local H7 instance is insufficient.')
add('R13.CONSUMER',13,'ownProduct_of_blockCharts','term',C,'source/OriginalRealizationTerminal.lean',51,['R13.BLOCKS'],note='Same actual W/P consumer already proved.')
add('R13.UNIVERSAL',13,'NOT STATED IN LEAN','h6',D,'PROOF_DAG.md',87,['R15.H1','R15.H2','R16.H3','R16.H4','R16.H5','R16.H6.E','R16.H6.ITINERARY'],note='Universal assembly of H1–H6 and itinerary for every realization not supplied by one local bridge.')
add('R14.TERMINAL',14,'terminal_of_ownProduct','term',C,'source/OriginalRealizationTerminal.lean',32,['R13.PRODUCT'])
add('R14.ORIGINAL',14,'poincare_4d_topological','integration/coord/resumptions/20261114-checkpoint',F,CP,4,['R14.TERMINAL','R13.PRODUCT'],note='Original goal INCOMPLETE; no unconditional terminal declaration/receipt is claimed.')
add('R14.BUILD',14,'NOT STATED IN LEAN','survey',U,'ROWS_STATE.md',142,['R14.ORIGINAL'],note='No unconditional unified clean-checkout source closure/kernel/axiom/delivery receipt identified. Looked at survey row14 and checkpoint; no builds allowed in this audit.')
# Row 15: H1 and H2. The ledger groups 15–16; this presentation split is editorial.
add('R15.H1',15,'H1Target','h1',F,'PROOF_DAG.md',40,['R15.H1.N','R15.H1.I1','R15.H1.I2','R15.H1.I3','R15.H1.I4','R15.H1.I5','R15.H1.FRONTIER'])
add('R15.H1.N',15,'neatLevelTarget','h1',P,BOARD,14,size='M',source_size='M (H1 DAG:48)',note='Neat level proved in later H1 work; exact generic frontier identity contract only.')
add('R15.H1.I1',15,'Poincare4D.H1.improveTarget_zero_holds','has',P,'HANDOFF.md',31,source_size='M–L (older H1 DAG:49)')
for k,nm,line,sz in [('I2','i2GeometryW',50,'L'),('I3','i3GeometryW',51,'XL'),('I4','i4GeometryWR21',52,'XL'),('I5','i5GeometryW',53,'XL')]:
 add('R15.H1.'+k,15,nm,'hh',F,SC['h1']+'/PROOF_DAG.md',line,['R15.H1.HANDLE']+(['R15.H1.'+{'I3':'I2','I4':'I3','I5':'I4'}[k]] if k!='I2' else []),size=sz,note='Weak geometry remains input per handle assembly HANDOFF:28–32. Older improveTarget decomposition supplies this source size; geometry below the stated target is still design-open.')
add('R15.H1.FRONTIER',15,'stagesMeetFrontier','hh',F,SC['has']+'/HANDOFF.md',28,note='Separate I4 component/frontier condition; not discharged by handle model.')
add('R15.H1.CORNER',15,'NOT STATED IN LEAN','hh',N,'HANDOFF.md',31,note='At least four corner crossings remain DESIGN-OPEN; handle geometry must cover actual I4 incidence. No exact target for this residual risk is named.')
add('R15.H1.HANDLE',15,'handleNeatTargetR2_of_normalForm','has',C,'HANDOFF.md',47,['R15.H1.HA0C'],gate='AcceptH1HandleAssembly')
for id,nm,gate in [('COLLAR','handleCollarTarget_holds','AcceptH1HandleAssembly'),('TUBULAR','handleTubularTarget_holds_unconditional','AcceptH1HandleAssembly')]:
 add('R15.H1.'+id,15,nm,'has',P,'HANDOFF.md',45,gate=gate)
for id,nm,gate,ln in [('S1','hcCompactLevelCollarsTarget_holds','AcceptH1LevelField',28),('T1','ha_flowRegularityTarget_holds','AcceptH1TubeT1',33),('T2A','ha_centerChartTarget_holds','AcceptH1TubeT2',77),('T2B','ha_radialFieldTarget_holds','AcceptH1TubeT2',77),('T3','ha_shrinkTubeTarget_holds','AcceptH1TubeT34',77),('T4','ha_adaptTubeTarget_holds','AcceptH1TubeT34',77),('HA1','handleModelRetractTarget_holds','AcceptH1HandleHA1',77),('HA2A','handleAttachingTarget_holds','AcceptH1HandleHA1',77),('HA2B','handleBoundaryTarget_holds','AcceptH1HandleHA2b',77)]:
 add('R15.H1.'+id,15,nm,'ha',P,BOARD,ln,gate=gate,note='Frozen handle-model supplier only; exact declaration spelling is cross-checked against gate below.')
add('R15.H1.HA0C',15,'handleNormalFormTarget_of_HNF','nf',C,CP,58,['R15.H1.SIGN','R15.H1.COORDS'],gate='AcceptH1NormalFormPartial')
add('R15.H1.SIGN',15,'hnf_signControlTarget_holds','nf',P,CP,59,gate='AcceptH1SignControl')
add('R15.H1.COORDS',15,'hnf_coordinatesTarget_holds','coords',P,'HANDOFF.md',16,note='Post-checkpoint HNFCMain-001 exit0, source inspected. Author receipt evidence only; final chain/audit pending at initial inspection.')
add('R15.H2',15,'H2TargetR21','h2',F,'PROOF_DAG.md',7,['R15.H2.A1','R15.H2.A2','R15.H2.A3','R15.H2.A4','R15.H2.B1','R15.H2.B2','R15.H2.B3A','R15.H2.B3B','R15.H2.B4','R15.H2.C1','R15.H2.C2','R15.H2.C3','R15.H2.D1','R15.H2.D2','R15.H2.E1','R15.H2.E2','R15.H2.E3','R15.H2.A2D','R15.H2.A2E','R15.H2.MIDDLE'])
# Informal decomposition leaves without a located exact standalone target remain UNKNOWN; do not invent one.
h2=[('A1',52,'M','Cornered chunk from improved neat frontiers.',['R15.H1']),('A2',91,'L','Carved slab convention in one fixed boundary collar.',['R15.H1']),('A3',54,'L','Local chamfer/rounding and globalization.',['R15.H2.A1','R15.H2.A2']),('A4',55,'M','Smooth core realization.',['R15.H2.A3']),('B1',56,'M','Van Kampen/pi1 conditions on Y,Y+,Q+.',['R15.H1','R15.H2.A2']),('B2',57,'XL','Relative Morse function with indices 2,3 only.',['R15.H2.A3','R15.H2.B1']),('B3A',58,'L','One genuine cancelling handle on R5.1 triad.',['R15.H2.B2']),('B3B',59,'L','Induction/regular cuts and relative Morse height.',['R15.H2.B3A']),('B4',60,'S','ChunkMorse provenance.',['R15.H2.B2','R15.H2.B3B']),('C1',61,'L','Relative H3 free basis carried by Y; handle chain complex missing.',['R15.H1.I4']),('C2',62,'none given','Kernel basis algebra and geometric handle slides.',['R15.H2.B3B','R15.H2.C1']),('C3',63,'M','Class-to-tail bijectivity and class identification.',['R15.H2.A2','R15.H2.C1','R15.H2.C2']),('D1',64,'XL','Q+ handle structure, slide underneath and X=Z\\B.',['R15.H2.B2','R15.H2.B3B','R15.H2.C2']),('D2',65,'M','Pi1 isomorphisms for X and its faces.',['R15.H2.B1','R15.H2.D1']),('E1',66,'S','Selected tails, index_eq and low_unbounded provenance.',['R15.H1']),('E2',67,'L','Diagram 10.6 seven-fold inclusions and slab vertex labels.',['R15.H2.A2']),('E3',68,'M','Blueprint and export assembly.',['R15.H2.D1','R15.H2.D2','R15.H2.C3','R15.H2.E2'])]
known={'A2':'slabConventionR21','A3':'CollarSlabEquivalence','A4':'SmoothRealizationR5','B4':'chunkMorseProvenanceTargetR21','C3':'classToTailTargetR21','E1':'ChunkTailProvenanceR21','E2':'SlabConventionR21','E3':'H2TargetR21At'}
for id,ln,sz,desc,deps in h2:
 state=F if id in ['A2','B4','C3','E1','E3'] else D if id in known or id=='E2' else U
 add('R15.H2.'+id,15,known.get(id,'NOT STATED IN LEAN'),'h2',state,'PROOF_DAG.md',ln,deps,size=sz,source_size='M algebra + L geometry' if id=='C2' else 'M each (3)' if id=='B1' else 'M + M' if id=='C3' else sz,note=desc+(' Exact standalone leaf statement not located in H2R5Target/R21 or DAG; UNKNOWN is not a nonexistence assertion.' if state==U else ' Named output type/field contract only; actual producer open.'))
for id,nm,line,sz in [('A2D','inTailTarget5R21',92,'S'),('A2E','slabFacesTargetR21',93,'M'),('MIDDLE','middleLevelRegularTarget',95,'L')]:
 add('R15.H2.'+id,15,nm,'h2',F,'PROOF_DAG.md',line,['R15.H2.A2','R15.H2.E1'] if id=='A2D' else ['R15.H2.B3B'],size=sz)
# H2's additional R4 owner work is part of row15, even though specified by H3.
add('R15.H2.JOINT',15,'JointExportR4','h3',F,'PROOF_DAG.md',113,['R15.H2.FLOW','R15.H2.INIT','R15.H2.SUPPORT','R15.H2.PAIRS','R15.H2.ORBITS','R15.H2.COMPARE','R15.H2.IDENT'],note='Open H2 joint producer, not supplied by H3 conditional assembly.')
for id,nm,ln,sz in [('FLOW','FlowExportR3',81,'L'),('INIT','CellularExportR4.initialEmpty',136,'L'),('SUPPORT','IncidenceSupportR4',137,'L'),('PAIRS','PairCompatibilityR4',138,'L'),('ORBITS','JointExportR4.orbitSamples',140,'XL'),('COMPARE','JointExportR4.compare3',141,'XL'),('IDENT','JointExportR4.identified',142,'L')]:
 add('R15.H2.'+id,15,nm,'h3',F if id!='COMPARE' else D,'PROOF_DAG.md',ln,['R15.H2'],size=sz,note='Actual geometry on SAME blueprint/flow/canonical centres. compare_d alone permits zero maps: characteristic-chain normalization and homology/tail comparison remain explicit owner work.' if id=='COMPARE' else 'Record field/type exists; no producer of actual nonempty geometric joint export.')
# Row16, H3 revision4 and unchanged A/C/D leaves.
add('R16.H3',16,'H3StatementR4','h3',F,'PROOF_DAG.md',111,['R16.H3.A','R16.H3.B','R16.H3.C','R16.H3.D'])
add('R16.H3.A',16,'H3aTargetR4','h3',F,'PROOF_DAG.md',117,['R16.H3.A0','R16.H3.A1','R16.H3.A2','R16.H3.A3','R16.H3.A4','R16.H3.A5','R16.H3.A6','R16.H3.A7','R16.H3.A8','R16.H3.A10','R16.H3.A11'])
add('R16.H3.B',16,'h3b_of_jointR4','h3',C,'PROOF_DAG.md',118,['R15.H2.JOINT'],gate='AcceptH3DesignR4',note='Excision now derived from pair maps/support/tail fields; no longer an arbitrary excision input.')
add('R16.H3.C',16,'H3cTargetR4','h3',F,'PROOF_DAG.md',123,['R16.H3.B','R16.H3.C2','R16.H3.C3','R16.H3.C4'])
add('R16.H3.D',16,'H3dTargetR4','h3',F,'PROOF_DAG.md',124,['R16.H3.D1','R16.H3.D2','R16.H3.D3','R16.H3.D4','R16.H3.D5','R16.H3.D6','R16.H3.D7'])
for id,nm,ln,sz,deps,st in [
 ('A0','OrientedSheets',82,'L',['R15.H2.MIDDLE'],D),('A0FLIP','OrientedCharts.positive_transition',84,'M',['R16.H3.A0'],F),
 ('A1','SlabLevelsR2',33,'L',['R15.H2.E2','R15.H2.MIDDLE'],D),('A2','NOT STATED IN LEAN',34,'XL',['R15.H2.C3'],N),
 ('A3','BSystemR2.casson',35,'L',['R16.H3.A0','R16.H3.A2'],F),('A4','BSystemR2.cover',36,'XL',['R16.H3.A2','R16.H3.A3','R16.H3.TSHRINK'],F),
 ('A5','BSystemR2.signs',37,'M',['R16.H3.A3','R16.H3.A0'],F),('A6','KIsSurgery / KFlow / XFlow / DirectFlowR3',86,'L',['R15.H2.FLOW','R16.H3.A3'],F),
 ('A7','XCertificateR2',39,'M',['R15.H2.MIDDLE','R16.H3.A0'],F),('A8','A_negligible / D_negligible',40,'none given',['R16.H3.A6','R16.H3.A7'],F),
 ('A10','towers_off_sheets / CleanAttachment / XDisjointR3',87,'none given',['R16.H3.A4','R16.H3.D2'],F),('A11','MinusThreads / PushedCollar',88,'M',['R16.H3.A6','R15.H2.FLOW'],F),
 ('TSHRINK','NOT STATED IN LEAN',89,'M',[],D),('C2','NOT STATED IN LEAN',42,'M',[],U),('C3','NOT STATED IN LEAN',43,'L',['R15.H2.B3A'],D),
 ('C4','PostPassConfiguration',44,'M',['R16.H3.C3','R16.H3.A0'],F),('D1','NOT STATED IN LEAN',45,'none given',['R16.H3.A0','R16.H3.C4'],N),
 ('D2','PostPassTowers',46,'XL',['R16.H3.D1','R16.H3.TSHRINK'],F),('D3','PostPassTowers.sourceFrame / H3dCertificateR2.Battachment',47,'L',['R16.H3.D2'],F),
 ('D4','RequestFamily',48,'L',['R16.H3.D3','R15.H2.FLOW'],F),('D5','H3dCertificateR2.negligible',49,'M',['R16.H3.D2'],F),
 ('D6','not_moved / same_height',50,'S',['R16.H3.D4'],F),('D7','ThreadingRequestR3',95,'L',['R16.H3.A11','R16.H3.D4'],F)]:
 note='Source R4:150–151 explicitly retains unchanged A/C/D and collar-shrink obligations. '
 if st==N:note+='Source explicitly says not frozen: level H2/intersection form (A2), or group-ring delta (D1).'
 elif nm=='NOT STATED IN LEAN':note+='No standalone exact target located in H3TargetR2/R3/R4; '+('no nonexistence asserted.' if st==U else 'geometric statement/producer still needs a supplier.')
 add('R16.H3.'+id,16,nm,'h3',st,'PROOF_DAG.md',ln,deps,size=sz,source_size='M–L' if id in ['A8','D1'] else 'with A4/D2' if id=='A10' else sz,note=note)
add('R16.H3.ASSEMBLY',16,'h3StatementR4_of_subtargets','h3',C,'PROOF_DAG.md',112,['R15.H2.JOINT','R16.H3.A','R16.H3.C','R16.H3.D'],gate='AcceptH3DesignR4',note='The statement quantifies over a supplied Q; it does not construct Q.')
# H4 and H5: use the migrated R4 wrapper, unchanged request/return internals.
add('R16.H4',16,'H4StatementR4','mig',F,'OWNER_EDITS_456.md',9,['R16.H3','R16.H4.T0','R16.H4.T1','R16.H4.T2RAW','R16.H4.T2LIFT','R16.H4.T3','R16.H4.R0','R16.H4.R1'])
for id,nm,line,deps in [('T0','PlacementInput.geometry / SixStageGeometry',42,['R16.H3.D4','R08.1.INPUT']),('T1','sourceTheorem51Target',43,['R08.T51']),('T2RAW','RawModelComparison',44,['R08.8.RAW','R08.8.RAWCASSON']),('T2LIFT','CollarLift',44,['R08.8.LIFT']),('T3','RelativeOpenStandard',45,['R10.COMMON']),('R0','SameTrackTube',47,['R16.H3.A11']),('R1','TowerTube',48,['R16.H4.R0'])]:
 add('R16.H4.'+id,16,nm,'h45',D if id in ['T0','T3'] else F,'PROOF_DAG.md',line,deps,source_size={42:'>500',43:'>500',44:'200->500+ each',45:'>500',47:'>500',48:'200–500+'}[line],note='Source provides numeric estimates only; no S/M/L/XL conversion made. T1 still names old R2 interface; actual placement migration/compatibility must preserve the same selected source.')
add('R16.H4.RETURN',16,'TowerTube.returned','h45',C,'PROOF_DAG.md',49,['R16.H4.R1'],source_size='~40')
add('R16.H4.ASSEMBLY',16,'h4_assemblyR4','mig',C,'HANDOFF.md',5,['R16.H4.T0','R16.H4.T1','R16.H4.T2RAW','R16.H4.T2LIFT','R16.H4.T3','R16.H4.RETURN'],gate='AcceptH456Migration')
add('R16.H5',16,'H5StatementR4','mig',F,'OWNER_EDITS_456.md',9,['R16.H4','R16.H5.ACTION','R16.H5.BELTS','R16.H5.PAIR','R16.H5.W4','R16.H5.W5'])
for id,nm,line,sz,deps in [('ACTION','OneMoveActionR4',143,'L',['R16.H5.W0','R16.H5.W1','R16.H5.W2','R16.H5.W3','R16.H5.W4']),('BELTS','FinalBeltDataR4',144,'L',['R16.H5.ACTION','R16.H3.A6']),('PAIR','FinalPairingR4',145,'L',['R16.H5.BELTS','R16.H5.W2'])]:
 add('R16.H5.'+id,16,nm,'h3',F,'PROOF_DAG.md',line,deps,size=sz,note='Final embedding/M2-level and honest all-column pairing remain actual H5 producer obligations; K+ complex transport was removed in R4.')
for id,nm,line,deps,st in [('W0','NOT STATED IN LEAN',51,['R16.H4'],N),('W1','NOT STATED IN LEAN',52,['R16.H5.W0'],N),('W2','RemovesPair',53,['R16.H5.W0','R16.H5.W1'],D),('W3','OneMoveActionR4.half_casson / half_whitney',54,['R16.H5.W0','R16.H5.W1'],F),('W4','XSide.local_supports',55,['R16.H3.A10','R16.H5.W1'],F),('W5','H5BTarget / H5XTarget',56,['R16.H5.W2','R16.H5.W4'],F)]:
 add('R16.H5.'+id,16,nm,'h45',st,'PROOF_DAG.md',line,deps,source_size={51:'>500',52:'>500',53:'100–500 after W0/W1',54:'100–300 after W1',55:'200–500+',56:'100–400 after W0–W4'}[line],note='R4 deletes old W3 plus_transport, retaining Casson/Whitney concatenation. '+('Source explicitly identifies no named formula/extension producer.' if st==N else 'Geometric realization remains open; finite-set/time bookkeeping is not the output producer.'))
add('R16.H5.DELTA',16,'final_deltaR4','h3',C,'PROOF_DAG.md',146,['R16.H5.PAIR'],size='S',source_size='S, DONE',gate='AcceptH3DesignR4')
add('R16.H5.ASSEMBLY',16,'h5_assemblyR4','mig',C,'HANDOFF.md',5,['R16.H5.ACTION','R16.H5.BELTS','R16.H5.PAIR','R16.H5.W5'],gate='AcceptH456Migration')
add('R16.MIGRATION',16,'live_h45_to_h6','mig',C,'HANDOFF.md',7,['R16.H3','R16.H4','R16.H5','R16.H6.E'],gate='AcceptH456Migration',note='Owner API migration and deferred regression completed; no actual exchange/chunk existence upgrade. Both H6 versions preserved; no full legacy/core transport.')
# H6 open exchange and trajectory producers; generic cancellation is R12.CANCEL.
add('R16.H6.E',16,'oneChunkExchangeTarget','h6',F,'PROOF_DAG.md',13,['R15.H1','R15.H2','R16.H3','R16.H4','R16.H5','R16.H6.E1','R16.H6.E2','R16.H6.N1','R16.H6.E3','R16.H6.E4'],note='Both migrated H6 presentations need actual all-column exchanged presentation; API migration is not existence.')
for id,nm,ln,sz,deps,st in [('E1','TopCertificate',62,'L',['R15.H2','R16.H4','R16.H5'],F),('E2','CancellingPresentation',63,'L',['R15.H2','R16.H3.C','R16.H5.BELTS'],D),('N1','crossing / crossing_only',64,'none given',['R16.H3.D','R16.H5.PAIR'],D),('E3','side_eq / side_chart_eq',65,'S',['R15.H2.E2','R16.H5.ACTION'],D),('E4','NOT STATED IN LEAN',66,'L',['R16.H5.BELTS'],D)]:
 add('R16.H6.'+id,16,nm,'h6',st,'PROOF_DAG.md',ln,deps,size=sz,source_size='M–L' if id=='N1' else 'S after design' if id=='E3' else sz,note='R4 replaces complex K belts by honest FinalBeltData; original E4 risk now belongs to R16.H5.BELTS, not an extra independent old-complex sphere producer.' if id=='E4' else 'Actual topological exchanged chunk/relative attaching-tube geometry remains open.')
add('R16.H6.FINITE',16,'finiteChunks_of_oneChunk','h6',C,'PROOF_DAG.md',72,['R12.ACTUAL'],note='Finite iteration conditional on every actual one-chunk input; compatible seams recorded separately.')
add('R16.H6.SEAMS',16,'SharedSeams','h6',D,'PROOF_DAG.md',73,['R15.H2','R16.H6.E'])
add('R16.H6.ITINERARY',16,'Itinerary','h6',D,'PROOF_DAG.md',32,['R16.H6.T1A','R16.H6.T1B','R16.H6.T1C','R16.H6.T1D','R16.H6.T1E','R16.H6.T2'])
for id,nm,ln,sz,deps,st in [('T1A','Itinerary.faces / continuation / bottom_cover / forward / backward',80,'none given',['R15.H2','R16.H6.E'],D),('T1B','Itinerary.base / rooted / start_zero',81,'S',['R16.H6.T1A'],F),('T1C','Itinerary.start / stop / window / two_legs',82,'M',['R16.H6.T1A'],F),('T1D','Itinerary.side_agree',83,'none given',['R15.H2','R16.H6.T1C'],F),('T1E','Itinerary.unique',84,'none given',['R15.H2.E2'],D),('T2','CertifiedChunks.cover / locallyFinite',85,'none given',['R15.H1','R15.H2','R16.H5.W4'],F)]:
 add('R16.H6.'+id,16,nm,'h6',st,'PROOF_DAG.md',ln,deps,size=sz,source_size='M–L' if id=='T1D' else 'S–M' if id=='T2' else sz,note='Record-field obligations for actual chunks; no itinerary inhabitant supplied.')
add('R16.H7.BRIDGE',16,'h6ToH7Target_holds','h6',C,'PROOF_DAG.md',79,['R16.H6.FINITE','R16.H6.SEAMS','R16.H6.ITINERARY'],gate='AcceptH6OneChunk',note='The target is an implication consuming an actual Itinerary; bridge proof is not itinerary construction.')
add('R16.H7',16,'H7TargetR3','skel',F,'SKELETON_R3.md',158,['R16.H7.BRIDGE'],note='Local compact block charts. Universal Own solver is separately R13.BLOCKS.')
# Normalize exact gate roots; never infer a root name from its topic.
byid={x['id']:x for x in items}
def correct(id,**kw):byid[id].update(kw)
def gateev(name,needle):
 for p in (ROOT/'claude/research/git_claude/lead_accept'/name/'source').glob('*.lean'):
  for i,l in enumerate(p.read_text().splitlines()):
   if needle in l:return evidence(str(p.relative_to(ROOT)),i+1)
 raise AssertionError((name,needle))
correct('R08.2.SEAM',lean_name='Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds',evidence=[gateev('AcceptSingleSeamRounding','check `Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds'),{'gate':'AcceptSingleSeamRounding'}],notes='Single-seam model rounding proved in SSRim scope. Old seam-design and SmoothStage DAG OPEN entries are superseded; this does not prove global parent collars.')
correct('R08.2.A0',state=U,notes='Board says A0 PROVED. Exact A0 declaration/gate not located in SmoothStage DAG, SBaseStatements/block sources or gate roots inspected; declaration-level UNKNOWN, not a claim A0 is open.')
for id,nm in [('A1','a1_holds'),('A4','a4_holds')]:
 correct('R08.2.'+id,lean_name='Poincare4D.SBase.'+nm,evidence=[gateev('AcceptStageBaseA1A4','check `Poincare4D.SBase.'+nm),{'gate':'AcceptStageBaseA1A4'}],notes='Exact block boundary/child target; source budget numeric, no categorical size inferred.')
correct('R08.GP.AVOID',evidence=[evidence(SC['gp']+'/source/GPLAvoidance.lean',18),evidence(SC['gp']+'/PROOF_DAG.initial.md',9)],notes='Local author-proved coordinate avoidance; AcceptGPLayerDesign gates the design/disjointness, not this later root.')
correct('R10.B4.BOUNDARY',lean_name='BetaInteriorGeometry.regular_negative',evidence=[evidence(SC['bi']+'/source/BetaIntFieldsTarget.lean',15),evidence(SC['bi']+'/HANDOFF.md',21)],notes='Singleton q-fibers on actual negative face; not supplied from full BetaPresentation fields.')
for id,nm,gate in [('HA1','handleNeatModelTargetR21_holds','AcceptH1HandleHA1'),('HA2A','HM.modelRetractTarget_holds','AcceptH1HandleModelHA2a'),('HA2B','handleGlueTarget_holds','AcceptH1HandleHA2b')]:
 correct('R15.H1.'+id,lean_name='Poincare4D.H1.Handle.'+nm,evidence=[gateev(gate,nm),{'gate':gate}],notes='Exact frozen supplier checked in named gate; weak I2–I5 geometry is separate.')
correct('R15.H1.N',lean_name='Poincare4D.H1.neatLevelTarget_holds',evidence=[gateev('AcceptH1NeatLevel','neatLevelTarget_holds'),{'gate':'AcceptH1NeatLevel'}])
aliases={'R10.B1':'R10.J.ASSOC','R10.B5':'R10.B2'}
for old,new in aliases.items():
 byid[new].setdefault('aliases',[]).append(old);byid[new]['evidence'].extend(byid[old]['evidence'])
 byid[new]['notes']+=' Also covers '+old+': '+byid[old]['notes']
 if byid[new]['size']=='none given' and byid[old]['size']!='none given':
  byid[new]['size']=byid[old]['size'];byid[new]['source_size_verbatim']=byid[old]['source_size_verbatim']
items=[x for x in items if x['id'] not in aliases]
for x in items:x['depends_on']=list(dict.fromkeys(aliases.get(d,d) for d in x['depends_on'] if aliases.get(d,d)!=x['id']))
correct('R01.END',depends_on=['R13.BARE'])
add('R13.BARE',13,'product (binder of poincare_of_actual_bare_proper_product)','codex/research/git_codex/universe_actual_puncture_smoothing',F,'codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean',15,['R13.BARE_BINDING'],note='Literal universal hypothesis over eligible U/charts, through line34. Not definitionally OwnRealizationProduct.')
add('R13.BARE_BINDING',13,'NOT STATED IN LEAN','term',U,'source/OriginalRealizationTerminal.lean',37,['R13.PRODUCT'],note='No own-U-solver to stronger all-U bare-product implication found in terminal source/target, CURRENT §4 or skeleton. The proved own-U terminal bypasses it to reach the original conclusion. This is not a claimed or necessary implication on the own-U route.')
byid={x['id']:x for x in items}
for x in items:
 assert x['state'] in [P,C,F,D,N,U]
 assert x['size'] in ['S','M','L','XL','none given'],x['id']
 for d in x['depends_on']:assert d in byid,(x['id'],d)
 assert x['state']!=C or x['depends_on'],x['id']
(OUT/'register_draft.json').write_text(json.dumps(items,indent=2,ensure_ascii=False)+'\n')
print('Draft entries:',len(items))
# Post-checkpoint completed HNF author packet, read after it reached final handoff.
add('R15.H1.DOMAIN',15,'hnf_domainTarget_holds','nf',P,'source/HNFDomain.lean',61,note='Third input to the older normal-form reduction is supplied; not an extra unresolved hypothesis.')
add('R15.H1.HNF_REDUCE',15,'handleNormalFormTarget_of_HNF','nf',C,'source/HNFAssembly.lean',113,['R15.H1.SIGN','R15.H1.COORDS','R15.H1.DOMAIN'],note='Exact type has three inputs, including hnf_domainTarget. Checkpoint short formula omitted the supplied domain input.')
add('R15.H1.HANDLE_REDUCE',15,'handleNeatTargetR2_of_normalForm','has',C,'source/H1AChain.lean',33,['R15.H1.HA0C'],gate='AcceptH1HandleAssembly')
correct('R15.H1.COORDS',evidence=[evidence(SC['coords']+'/source/HNFCMain.lean',103),evidence(SC['coords']+'/HANDOFF.md',22)],notes='Current final handoff reports all six official receipts exit0 and throwing audit complete. Author-compiled proof; Claude gate/integration remains separate.')
correct('R15.H1.HA0C',lean_name='handleNormalFormTarget_holds',state=P,depends_on=[],scope_path=SC['coords'],evidence=[evidence(SC['coords']+'/source/HNFCFinal.lean',17),evidence(SC['coords']+'/HANDOFF.md',11),evidence(SC['coords']+'/HANDOFF.md',22)],notes='Current HNFCFinal-001 exit0, final audit reported complete; no extra supplier hypothesis. Author proof pending separate Claude acceptance.')
correct('R15.H1.HANDLE',lean_name='handleNeatTargetR2_holds',state=P,depends_on=[],scope_path=SC['coords'],evidence=[evidence(SC['coords']+'/source/HNFCFinal.lean',25),evidence(SC['coords']+'/HANDOFF.md',13),evidence(SC['coords']+'/HANDOFF.md',22)],notes='Unconditional for existing ambient parameters; HNFCFinal-001 author compiled and HNFCAudit-001 reported passing. Does not close weak I2–I5 geometry/frontier requirements; lead acceptance separate.')
correct('R04.ORIGINAL',evidence=[evidence('integration/research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean',83),evidence(SC['survey']+'/ROWS_STATE.md',55)])
correct('R04.COLIMIT',evidence=[evidence('codex/research/git_codex/actual_countable_buffered_attachments/ActualCountableColimit.lean',42),evidence(SC['survey']+'/ROWS_STATE.md',58)])
correct('R09.SHRINK',evidence=[evidence('integration/research/parallel_codex/countable_sphere_shrinking/CountableSphereShrinking.lean',72),evidence(SC['beta']+'/PROOF_DAG.md',61)])
# The live H45->H6 gate has four explicit retained side premises, not chunk existence.
for id,line,nm in [('PORTSUPPORT',60,'hs (whole Bmove support premise)'),('PORTBOUNDARY',61,'hb (whole-time B boundary premise)'),('PORTLEVEL',63,'hl (whole-time B level premise)'),('PORTFORMULA',93,'RemainingGeometryR3.whitney_formula')]:
 add('R16.H5.'+id,16,nm,'mig',D if id=='PORTFORMULA' else F,'source/H456Gate.lean',line,['R16.H5'],note='Explicit premise of live_h45_to_h6; none is discharged by migration. The formula-origin meaning remains a legacy geometric port, not inferred from coordinate equations.')
correct('R16.MIGRATION',depends_on=['R16.H3','R16.H4','R16.H5','R16.H5.PORTSUPPORT','R16.H5.PORTBOUNDARY','R16.H5.PORTLEVEL','R16.H5.PORTFORMULA'],evidence=[evidence(SC['mig']+'/source/H456Gate.lean',92),evidence(SC['mig']+'/HANDOFF.md',7),{'gate':'AcceptH456Migration'}],notes='Conditional live API/regression gate, exact retained support/boundary/level/formula premises. It does not require or construct an exchanged chunk. Both H6 interfaces migrated; no full legacy/core transport.')
# Source budgets are preserved even where no single categorical size was given.
correct('R15.H2.C3',size='none given',source_size_verbatim='M + M')
byid={x['id']:x for x in items}
# Bind source size evidence where the status evidence is elsewhere.
byid['R08.1.PREFIX']['evidence'].append(evidence(SC['pc']+'/DECOMPOSITION_R3.md',9))
byid['R15.H1.N']['evidence'].append(evidence(SC['h1']+'/PROOF_DAG.md',48))
for x in items:
 for d in x['depends_on']:assert d in byid,(x['id'],d)
 assert x['size'] in ['S','M','L','XL','none given']
(OUT/'register_draft.json').write_text(json.dumps(items,indent=2,ensure_ascii=False)+'\n')
# Round15 board is live. Historical board citations are relocated by its preserved section anchor.
for id,needle in [('R08.2.JUNCTION','junctionSmallTarget_holds'),('R08.3.MERIDIAN','r2_secondMeridianNullTarget_holds'),('R08.3.PI1','r2_lowSpinePi1Target_holds'),('R15.H1.S1','hcCompactLevelCollarsTarget_holds'),('R15.H1.T1','ha_flowRegularityTarget_holds'),('R15.H1.T2A','ha_centerChartTarget_holds'),('R15.H1.T2B','ha_radialFieldTarget_holds'),('R15.H1.T3','ha_shrinkTubeTarget_holds'),('R15.H1.T4','ha_adaptTubeTarget_holds')]:
 gate=next(e['gate'] for e in byid[id]['evidence'] if 'gate' in e)
 byid[id]['evidence'].insert(0,gateev(gate,needle))
# Ideal names are source-checked individually rather than attributed only to the later endpoint gate.
for x in items:
 if x['id'].startswith('R10.I.'):
  n=x['lean_name'];hit=None
  for p in (ROOT/'claude/research/git_claude').glob('ideal_*/source/*.lean'):
   for i,l in enumerate(p.read_text().splitlines()):
    if re.search(r'\btheorem\s+'+re.escape(n)+r'\b',l):hit=evidence(str(p.relative_to(ROOT)),i+1);break
   if hit:break
  if hit:x['evidence'].insert(0,hit)
  elif n=='idealTheorem81_holds':x['evidence'].insert(0,gateev('AcceptIdealTheorem81',n))
# Round15 accepted exact closures.
for id,nm in [('R15.H1.COORDS','hnf_coordinatesTarget_holds'),('R15.H1.HA0C','handleNormalFormTarget_holds'),('R15.H1.HANDLE','handleNeatTargetR2_holds')]:
 byid[id]['evidence'].extend([gateev('AcceptH1HandleChain',nm),{'gate':'AcceptH1HandleChain'}]);byid[id]['notes']='Round15 AcceptH1HandleChain verifies exact type/axioms. H1 still needs the four weak geometry inputs and stagesMeetFrontier; no full H1 producer claimed.'
for id,nm in [('SUPPORT','supportedAvoidanceTarget_holds'),('LOOP','loopAvoidanceTarget_holds')]:
 correct('R08.GP.'+id,lean_name=nm,state=P,depends_on=[],evidence=[gateev('AcceptGPLSupported',nm),{'gate':'AcceptGPLSupported'}],notes='Round15 accepted exact coordinate/protected target. Native finite-chart smoothing/cover/ledger transfer and disk target remain open; no native row4 leaf closed.')
add('R08.GP.NATIVE_LOOP',8,'NOT STATED IN LEAN','gp',D,'PROOF_DAG.md',15,['R08.GP.LOOP','R08.GP.CHARTS','R08.GP.COVER','R08.GP.BRIDGE'],note='Native chart subdivision/finite-cover transfer is the remaining actual loop layer after coordinate loop target closure.')
byid['R08.4.NEGL']['depends_on']=['R08.GP.NATIVE_LOOP','R08.GP.DISK']
# New H2 B2 feasibility source: eight explicitly unfrozen missing producers.
SC['b2']='codex/research/git_codex/lead_h2_b2_spike';SC['c2a']='codex-3/research/git_codex/lead_h2_c2_algebra'
for id,ln,sz,desc,deps in [('S1',16,'L','Compact-sided Morse seed and side-tangent field.',['R15.H2.A3','R15.H2.B1']),('S2',17,'L','Side-relative adjacent swaps and finite ordering.',['R15.H2.B2.S1']),('S3',18,'L','Connectivity to isolated 0/1 pairs and finite elimination.',['R15.H2.B1','R15.H2.B2.S1']),('S4',19,'L','Genuine local cancelling (2,3)-pair insertion.',['R15.H2.B2.S1']),('S5',20,'XL','Homotopic circles: embedding isotopy, supported ambient extension and normal-data transport.',['R15.H2.B2.S1']),('S6',21,'XL','B1-to-once-crossing handle trade and finite iteration.',['R15.H2.B2.S3','R15.H2.B2.S4','R15.H2.B2.S5']),('S7',22,'L','Smooth first cancellation relative to the fixed side collar.',['R15.H2.B2.S6']),('S8',23,'L','Duality, opposite-face use and final index control.',['R15.H2.B2.S1','R15.H2.B2.S2','R15.H2.B2.S3','R15.H2.B2.S4','R15.H2.B2.S5','R15.H2.B2.S6','R15.H2.B2.S7'])]:
 add('R15.H2.B2.'+id,15,'NOT STATED IN LEAN','b2',N,'VERDICT.md',ln,deps,size=sz,note=desc+' VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications.')
correct('R15.H2.B2',state=N,scope_path=SC['b2'],evidence=[evidence(SC['b2']+'/VERDICT.md',46),evidence(SC['h2']+'/PROOF_DAG.md',57)],depends_on=['R15.H2.B2.S'+str(i) for i in range(1,9)],notes='Round15 B2 spike identifies eight missing suppliers and explicitly no frozen B2 reduction. NO-GO is a current-library feasibility verdict, not mathematical impossibility. Size XL is the older H2 DAG category; source line budget 7100–14100 copied, not re-estimated.')
for id,nm,line in [('COLUMN','columnReductionTarget_holds',6),('KERNEL','kernelBasisTarget_holds',7)]:
 add('R15.H2.C2.'+id,15,nm,'c2a',P,'HANDOFF.md',line,gate='AcceptH2C2Algebra',note='Pure integer column operations/kernel basis. Geometric slide realization remains separate.');items[-1]['evidence'].insert(0,gateev('AcceptH2C2Algebra',nm))
add('R15.H2.C2.GEOMETRY',15,'NOT STATED IN LEAN','c2a',D,'HANDOFF.md',15,['R15.H2.B3A','R15.H2.C2.COLUMN'],note='Separately assigned actual handle-slide realization of the algebraic operations; exact geometric producer target not identified in algebra packet. H3 C3 is a related one-slide consumer, not automatically this construction.')
correct('R15.H2.C2',state=D,depends_on=['R15.H2.C2.COLUMN','R15.H2.C2.KERNEL','R15.H2.C2.GEOMETRY'],notes='Round15 closes both algebra targets; actual kernel basis realized by handle slides still open. The old combined UNKNOWN is now decomposed, without claiming a geometric proof.')
# Explicit absence evidence for the eight new statement gaps.
for x in items:
 if x['id'].startswith('R15.H2.B2.S'):x['evidence'].append(evidence(SC['b2']+'/VERDICT.md',46))
byid={x['id']:x for x in items}
(OUT/'register_draft.json').write_text(json.dumps(items,indent=2,ensure_ascii=False)+'\n')
# GPL continuation4 supersedes the old coordinate disk/Sard gaps; native application is still open.
correct('R08.GP.DISK',lean_name='diskTransversalityTarget_holds',state=P,depends_on=[],evidence=[evidence(SC['gp']+'/source/GPLDisk.lean',13),evidence(SC['gp']+'/HANDOFF.md',13),evidence(SC['gp']+'/PROOF_DAG.md',30)],notes='GPLDisk-001 official exit0, exact closed frozen coordinate target; author proof read while final all-owned audit was finishing. No complete native row4 leaf closed. Subsequent native requirements are at current DAG:48–57.')
correct('R08.GP.SARD',lean_name='GPLDiskRegular.exists_small_regular_on',state=P,depends_on=[],evidence=[evidence(SC['gp']+'/source/GPLDiskRegular.lean',11),evidence(SC['gp']+'/HANDOFF.md',16)],notes='Localized equal-dimension regular-value coordinate lemma now author-proved; old no-plan assessment superseded. It does not supply an immersed null homotopy or native chart globalization.')
for id in ['R08.GP.CHARTS','R08.GP.COVER','R08.GP.IMMERSION','R08.GP.BRIDGE','R08.GP.NATIVE_LOOP']:
 byid[id]['evidence'].append(evidence(SC['gp']+'/PROOF_DAG.md',50 if id!='R08.GP.BRIDGE' else 62))
byid['R08.3.DUAL']['depends_on'].append('R08.GP.BRIDGE')
correct('R15.H1.I1',evidence=[evidence('codex-desk/research/git_codex/lead_h1_improvement1/source/H1I1Target.lean',20),evidence(SC['has']+'/HANDOFF.md',31)])
# Do not design new supplier edges for the B2 spike; only S8's explicit after-S1–S7 relation is retained.
for x in items:
 if x['id'].startswith('R15.H2.B2.S') and x['id']!='R15.H2.B2.S8':
  x['depends_on']=[];x['notes']+=' No frozen per-supplier dependency signature is supplied; no new edges are inferred here.'
byid={x['id']:x for x in items}
(OUT/'register_draft.json').write_text(json.dumps(items,indent=2,ensure_ascii=False)+'\n')
# Keep a frozen output target separate from a proved adapter: no new composition proof is invented here.
correct('R12.ACTUAL',state=F,evidence=[evidence(SC['h6']+'/source/OneChunkTarget.lean',191),evidence(SC['h6']+'/PROOF_DAG.md',12)],notes='Actual existential oneChunkTarget remains open. Generic product implication exists in OneChunkReductions:27; no compiled producer for an actual ExchangedChunk is supplied. No new composition theorem is claimed by the audit.')
correct('R16.H6.FINITE',depends_on=['R12.CANCEL'],evidence=[evidence(SC['h6']+'/source/OneChunkReductions.lean',33),evidence(SC['h6']+'/PROOF_DAG.md',72)],notes='Exact adapter assumes universal oneChunkProductTarget. Generic cancellation supplies that function by OneChunkReductions:27. Actual chunk family and SharedSeams are quantified domain inputs; their producers are E/SEAMS, not this proof.')
add('R16.H6.CERTIFIED',16,'CertifiedChunks','h6',F,'source/OneChunkTarget.lean',206,['R16.H6.E','R12.CANCEL','R16.H6.T2'],note='Actual family of exchanged chunks, product fields, covering and local finiteness. This is the explicit first input of h6ToH7Target_holds; finite conditional iteration alone does not construct it.')
correct('R16.H7.BRIDGE',depends_on=['R16.H6.CERTIFIED','R16.H6.ITINERARY'],evidence=[evidence(SC['h6']+'/source/OneChunkReductions.lean',42),evidence(SC['h6']+'/PROOF_DAG.md',79),{'gate':'AcceptH6OneChunk'}],notes='Exact proved bridge takes CertifiedChunks and an Itinerary of its same ChunkSystem. Does not construct either input.')
byid={x['id']:x for x in items}
(OUT/'register_draft.json').write_text(json.dumps(items,indent=2,ensure_ascii=False)+'\n')
