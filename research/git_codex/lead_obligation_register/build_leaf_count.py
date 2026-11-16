from pathlib import Path
from collections import Counter,defaultdict
import json,re,hashlib,datetime,math
B=Path('/Users/zeng/Lean4D-worktrees');O=B/'claude-q/research/git_codex/lead_obligation_register'
base=json.loads((O/'obligations.json').read_text());reg={x['id']:x for x in base['obligations']}
und={k:v for k,v in reg.items() if v['state'] in ['DESIGN-OPEN','NOT STATED','UNKNOWN']}
frozen={k:v for k,v in reg.items() if v['state']=='FROZEN-OPEN'}
assert len(und)==79 and len(frozen)==112
sc=json.loads((O/'scopes.json').read_text());sc.update(b2='codex/research/git_codex/lead_h2_b2_spike',c2a='codex-3/research/git_codex/lead_h2_c2_algebra',i2='codex-3/research/git_codex/lead_h1_i2_geometry',thread='codex-3/research/git_codex/lead_threading_contract',pc2='codex-3/research/git_codex/lead_placement_contract_r2')
book='claude-q/research/sources/freedman1982.txt';cache={};leaves={};exp={};entryinfo={};boundaries={};booksteps=[];rollup_evidence={}
MODULES=['账本8 重嵌入','§10 H2','§10 H3','§10 H4','§10 H5','§10 H6','H7 + 账本12–14','§10 H1','账本10 实际比较','账本11 Whitney/DET','账本2、4–7残余']
def module(id):
 for pref,m in [('R08.',0),('R15.H2',1),('R16.H3',2),('R16.H4',3),('R16.H5',4),('R16.H6',5),('R15.H1',7),('R10.',8),('R11.',9)]:
  if id.startswith(pref):return MODULES[m]
 if id.startswith(('R12.','R13.','R14.','R16.H7')):return MODULES[6]
 return MODULES[10]
def file(path):
 path=sc.get(path,path)
 if path not in cache:cache[path]=(B/path).read_bytes()
 return cache[path].decode().splitlines()
def ev(path,line):
 s=file(path);assert 1<=line<=len(s),(path,line)
 return dict(path=path,line=line,quote=s[line-1].strip())
def doc(key,name):return sc[key]+'/'+name
def atom(parent,tag,name,path,line,kind='SOURCE',budget=None,cls=None,lean=None,status='SOURCE REQUIREMENT; closure of this sub-clause not independently determined'):
 key='L:'+tag
 if key not in leaves:leaves[key]=dict(id=key,name=name,kind=kind,module=module(parent),introduced_for=parent,evidence=[ev(path,line)],source_size_class=cls,source_line_budget=budget,lean_statement=lean,status=status,parents=[])
 if parent not in leaves[key]['parents']:leaves[key]['parents'].append(parent)
 return key
def named(parent,path,spec,note=''):
 # spec: (tag, source-named construction/field, source line[, budget, size class])
 exp[parent]=[atom(parent,a[0],a[1],path,a[2],budget=a[3] if len(a)>3 else None,cls=a[4] if len(a)>4 else None) for a in spec]
 entryinfo[parent]=dict(decomposition='SOURCE NAMED',notes=note,evidence=[ev(path,a[2]) for a in spec])
def refs(parent,children,path,line,note=''):
 exp[parent]=list(children);entryinfo[parent]=dict(decomposition='SOURCE NAMED / existing register children',notes=note,evidence=[ev(path,line)])
def none(parent,n,reason1,reason2):
 exp[parent]=[atom(parent,'EST:'+parent+':'+str(i+1),'Unresolved construction slot '+str(i+1)+' for '+parent,reg[parent]['evidence'][0]['path'],reg[parent]['evidence'][0]['line'],kind='ESTIMATE') for i in range(n)]
 entryinfo[parent]=dict(decomposition='NONE IN SOURCES',estimate=n,estimate_reasoning=[reason1,reason2],notes='Inventory allowance only, not a newly designed proof decomposition.',evidence=reg[parent]['evidence'])
def complete(parent,path,line,reason):
 exp[parent]=[];entryinfo[parent]=dict(decomposition='RESOLVED: no remaining work for the precise contract',notes=reason,evidence=[ev(path,line)])
def fields(parent,path,record,only=None):
 s=file(path);start=next(i for i,l in enumerate(s) if re.match(r'\s*structure '+re.escape(record)+r'\b',l));end=start+1
 while end<len(s):
  if end>start+1 and re.match(r'^(?:structure|def|theorem|lemma|end |section |namespace |variable |/--)',s[end]):break
  end+=1
 fs=[]
 for i in range(start+1,end):
  m=re.match(r'^  ([A-Za-z_][A-Za-z_0-9]*)\s*(?:\([^\n]*\))?\s*:',s[i])
  if m and (only is None or m[1] in only):
   fs.append(('FIELD:'+path+':'+record+'.'+m[1],record+'.'+m[1],i+1))
 assert fs,(parent,path,record,only)
 named(parent,path,fs,'Bottommost explicit schema fields in this record; bundled maps/structures are not recursively unfolded into implementation tactics. A field is a specification leaf, not a certified bounded theorem task.')
 return {a[1].split('.')[-1]:key for a,key in zip(fs,exp[parent])}
# Seven requested boundary investigations.
wpack='integration/stable435/formal/Poincare4D/Freedman/Proper/ActualWPackage.lean';wconsume='integration/stable435/formal/Poincare4D/Freedman/Proper/ActualBareProductConsumer.lean'
complete('R02.W',wpack,41,'exists_actual_W_package supplies the actual topological W contract; consumed by ActualBareProductConsumer:49. This does not prove the product or a four-dimensional middle-level pi1 theorem.')
boundaries['R02.W']=dict(result='COMPLETE for the row2 actual-W package contract',statements=['Poincare4D.ActualProductConsumer.exists_actual_W_package'],evidence=[ev(wpack,41),ev(wconsume,49)])
for id in ['R05.RESIDUAL','R06.RESIDUAL','R07.RESIDUAL']:
 places=['integration/coord/resumptions/20261110-claude-lead/CURRENT.md:116–118','claude-q/docs/PROJECT_STATE.md:86–114','claude-q/docs/PROOF_DAG.md:73–91','codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:9–16','integration/research/audit_whitney_20261020/REPORT.md:17–25','integration/research/git_codex/actual_original_residual_normal_tubes/source/OriginalResidualNormalTubeTarget.lean','integration/research/git_codex/actual_original_residual_normal_tubes/source/OriginalResidualTubeMain.lean']
 boundaries[id]=dict(result='NOT LOCATED: no exact row-wide residual output statement/consumer binding',searched=places,evidence=[ev('claude-q/docs/PROJECT_STATE.md',114 if id=='R07.RESIDUAL' else 96 if id=='R06.RESIDUAL' else 298)])
 none(id,1,{'R05.RESIDUAL':'The old row names finite Casson stages and marked attaching pairs; no exact remaining finite-output contract was located.','R06.RESIDUAL':'The old row names original disks/caps and unassembled intersection removal; fixed-model disks do not specify the original-family residual.','R07.RESIDUAL':'The normal-frame milestone excludes Whitney-circle framing extension, but no exact row7 residual declaration was located.'}[id],'One ESTIMATE slot preserves the unresolved denominator; it is not evidence that the unknown mathematics needs exactly one theorem.')
# Other source rollups and finite/smooth geometry.
refs('R04.RELATIVE',['R15.H1','R15.H2'],doc('survey','ROWS_STATE.md'),60,'The original all-stratum assembly is already proved; the remaining extension is H1/H2, not five extra independent leaves.')
named('R08.1.INPUT',doc('pc','DECOMPOSITION_R3.md'),[('input.category','Source category / actual geometric input realization',9),('input.terminals','Terminal reductions',9)])
named('R08.2.A0',doc('ss','PROOF_DAG.md'),[('a0.disjoint','Distinct closed seams disjoint',45),('a0.open','Block minus its closed seams is open and embeds openly',45),('a0.closed','seamLocus closed',45)],'Board reports A0 proved, but no exact all-A0 declaration was identified in the inspected sources. These are source-named clauses, unresolved at this audit binding.')
named('R08.4.TERMINAL',doc('r34','HANDOFF.md'),[('terminal.input','Full terminal finite-geometric input',33),('terminal.reassembly','Terminal reassembly interface',33)])
named('R08.4.NBHD_MODEL',doc('r4','SPEC.md'),[]) if False else none('R08.4.NBHD_MODEL',1,'The source requires an immersed normal-crossing disk neighborhood to be a smooth kinky handle.','No finer source decomposition is stated for B5.2; one geometric comparison slot is an ESTIMATE, not a proof plan.')
none('R08.4.WORDS',1,'The source requires the actual common word system {X} union {Y}.','No finer realization statement is located; one actual-word realization slot is an ESTIMATE.')
none('R08.4.FRAMING',1,'The source explicitly lacks a relative Euler-class/framing object.','The object and its required framing conclusion are one unresolved specification slot; no formal decomposition is supplied.')
none('R08.4.ADDENDUM',1,'The source says the inductive step of Theorem 3.2 is not formalized.','No finer induction supplier list is supplied there; one induction-program slot is an ESTIMATE.')
# Current global GPL source labels replace the former blanket five-way guess.
gpdag=doc('gp','PROOF_DAG.md')
G={n:atom('R08.GP.NATIVE_LOOP','GPL.'+n,name,gpdag,line,budget=budget) for n,name,line,budget in [('G1','G1 general chart-family pasting / both joint smooth directions',23,None),('G2','G2 native ImmersedSurface transport on the same source',24,'100–250'),('G3','G3 updated coordinate extensions / compact pair refinement / C1 bounds',25,None),('G4','G4 finite induction / composition / composed smallness',26,'150–300'),('G5','G5 finiteIntersections_of_finite_incidence',27,None)]}
refs('R08.GP.CHARTS',[G['G1']],gpdag,23,'Prepared finite source-chart pieces are input fields; arbitrary continuous-to-smooth production is not supplied by this pasting theorem.')
refs('R08.GP.COVER',[G['G3'],G['G4']],gpdag,25)
none('R08.GP.IMMERSION',1,'Native G2 transports a supplied immersion; the original continuous null homotopy still needs a relative immersed filling.','No source breakdown of this input-existence construction is supplied; one relative-filling slot is an ESTIMATE.')
refs('R08.GP.BRIDGE',[G['G5']],gpdag,27)
refs('R08.GP.NATIVE_LOOP',[G['G1'],G['G2'],G['G3'],G['G4'],G['G5']],gpdag,23,'Shared G nodes are counted once globally; native input/window/collar producers remain separate conditions, not silently solved by coordinates.')
# Book proof steps, never invented tactics. Iterative instances share one universal leaf.
def bs(row,tag,name,line,lean='NOT STATED IN LEAN',status='OPEN / no producer located',leanpath=None,leanline=None):
 k=atom('R08.'+str(row),'T51.'+str(row)+'.'+tag,name,book,line,lean=lean,status=status)
 rec=dict(row=row,id=k,step=name,evidence=[ev(book,line)],lean_statement=lean,lean_state=status)
 if leanpath:rec['evidence'].append(ev(leanpath,leanline))
 booksteps.append(rec);return k
b5=[bs(5,'SEVEN','Apply Theorem4.4 in seven successive shifted six-stage towers; set aside stages',1554,'R2.theorem44Target','FROZEN row4 target; seven-step supplier absent',doc('r34','source/R34Row4R2.lean'),117),bs(5,'DISCONNECTED','Apply to the possibly disconnected upper six-stage tower',1556),bs(5,'UNION','Reassemble the set-aside stages as the thirteen-stage tower',1559),bs(5,'DUAL','Build a geometrically dual sphere from transverse disk plus null homotopy',1565),bs(5,'PIPE','Pipe copies to make transverse spheres to all higher cores',1566),bs(5,'NEGL','Verify pi1-negligibility and first-three-core agreement',1563)]
refs('R08.5',b5,book,1554,'Seven successive applications are one parameterized construction leaf, not seven independently proved copies. The disconnected case and geometric dual/piping obligations are separate source-named clauses.')
b6=[bs(6,'TRUNCATE','Use Mitosis and truncate to twelve stages with zero pi1 inclusion',1713),bs(6,'SPINE','Upper six-stage union has a one-complex spine and is engulfable',1723),bs(6,'ENGULF','Boundary-fixed diffeomorphism puts upper components in disjoint closed small four-balls',1724),bs(6,'REPEAT','Apply Mitosis independently in every upper six-stage component',1726),bs(6,'RELATIVE','Repeat engulfing fixing the new tower boundary with epsilon/2 control',1731),bs(6,'ITERATE','Continue inclusions with pi0 isomorphism, zero pi1 and shrinking disjoint-ball bounds',1734)]
refs('R08.6',b6,book,1723,'No full frozen controlled-iteration/engulfing producer was located in the placement R3 source. These are book-named operations, not new statements frozen by this audit.')
pcg=doc('pc','source/PlacementGeometryR3.lean');pct=doc('pc','source/ControlledSBPlacementTargetR3.lean')
b7=[bs(7,'TREE','Signed infinitely extendable finitely branching tree with zero-framed standard generators',1595,'SBDefiningData.infinite / calibration','FROZEN input fields; calibration tool proved',pcg,55),bs(7,'LINKS','Realize nested normally framed ramified Whitehead links and thickenings',1616),bs(7,'SLICES','Choose each next family as standard unknotted/unlinked slices',1662,'SBDefiningData.slice','FROZEN field; actual coherent smooth slices open',pcg,59),bs(7,'CYLINDER','Arrange geometry so the intersection is the mapping cylinder over End(Q)',1667),bs(7,'FINITE','Finite exterior pair is an n-stage tower with the correct attaching-region link',1681,'SBDefiningData.finiteModel / finite_root','FROZEN fields; corrected finite-prefix topology proved only',pcg,64),bs(7,'UNIONDIFF','Coherent finite exterior comparisons yield the simple-union diffeomorphism d',1745,'SBDefiningData.finite_coherent / finite_forward / finite_inverse','FROZEN fields; full smooth exterior producer open',pcg,65),bs(7,'QUOTIENT','Form U_Q and K_Q with the designated negative/positive frontier',1673,'SBDefiningData.K / positiveFrontier','DEFINITIONS and topological adapters available; not full geometry',pcg,79)]
# Every extra geometric/smooth clause required by the frozen authored contract remains explicit.
fm=fields('R08.7.SMOOTH',pcg,'SBDefiningData')
for key in ['calibration','spines']:
 leaves[fm[key]]['status']='PROVED generic tool; no remaining independent supplier'
 leaves[fm[key]]['work']=False
# Book stages and record constraints overlap in purpose, but equivalence is not asserted.
exp['R08.7.SMOOTH']+=b7
entryinfo['R08.7.SMOOTH']['notes']+=' Book steps are separately tagged; when a step is merely the same record output it is aliased below, not recounted.'
# Verified literal schema aliases, not a theorem equating different geometric carriers.
field_alias={b7[0]:fm['infinite'],b7[2]:fm['slice'],b7[4]:fm['finiteModel'],b7[5]:fm['finite_coherent']}
for old,new in field_alias.items():
 leaves[new]['evidence']+=leaves[old]['evidence'];leaves[old]['alias_of']=new
b8=[bs(8,'CLOSURE','Define K as the closure of the controlled tower union with the original attaching region',1739,'SourcePlacement.defining / intoTower','FROZEN data; actual controlled supplier absent',pct,13),bs(8,'SKIN','Skinning K gives a smoothly embedded Casson handle of some tree Q',1743,'SourcePlacement.smooth_retained','FROZEN field; no full producer located',pct,23),bs(8,'LIMIT','Show closure minus simple union is exactly intersection of the shrinking ball families',1750),bs(8,'DISJOINT','Prove limit set L is disjoint from the simple union',1753),bs(8,'ENDS','Identify L with End(Q) and Whitehead decomposition elements',1754),bs(8,'EXTEND','Extend d to a one-to-one onto map of the closure with K_Q',1755,'SourcePlacement.intoTower / embedding','FROZEN output; conditional end-extension tools only',pct,15),bs(8,'CONTINUITY','Check continuity on L via defining-neighborhood/component bases',1756),bs(8,'SMOOTH','Prove smoothness off the limit set',1760,'SourcePlacement.smooth_regular','FROZEN field',pct,25),bs(8,'ROOT','Retain the full attaching region and exclude extra old-boundary contact',1589,'SourcePlacement.negative_eq / boundary_meet','FROZEN fields',pct,17),bs(8,'SPINES','Retain the first four spines',1593,'SourcePlacement.four_spines','FROZEN field',pct,20)]
refs('R08.8.ITERATION',b5+b6+exp['R08.7.SMOOTH']+b8,doc('pc','DECOMPOSITION_R3.md'),20,'This is the whole missing implication and therefore repeats prior-row work. Repeated leaf IDs are counted once globally; book proof steps and frozen fields are specification-level, not a proof-minimality certificate.')
none('R08.8.CHART',1,'The local collar theorem takes an actual root-chart configuration as an input.','The source gives no smaller actual-chart producer decomposition; one chart-realization slot is an ESTIMATE.')
# Alpha/beta actual comparison: source-named constructions, shared where the same tuple is required.
named('R10.J.FRONTIER',doc('joint','HANDOFF.md'),[('joint.frontier','Exact printed frontier intersection identity',77),('joint.nextface','Open next-attaching-face model',78)])
named('R10.J.EXTENSION',doc('joint','HANDOFF.md'),[('joint.extension','Full compact design extension',78),('joint.collars','Remaining frontier collar pieces',79)])
named('R10.B3',doc('beta','PROOF_DAG.md'),[('beta.disks','Transport the SAME selected disk family through g',55),('beta.embedded','Embeddedness and disjointness of actual disks',55),('beta.flat','Flatness after Whitehead collapse',55),('beta.incidence','Exact boundary/hole/gap incidences',55),('beta.diagonal','Upper-diagonal support bounds',55)])
named('R10.B4.METRIC',doc('beta','PROOF_DAG.md'),[('beta.compactfibers','Compact augmented-gap fibers',56),('beta.closed','Closed relation and appropriate closed-map/USC control',56),('beta.metric','Metric quotient realization',56)])
none('R10.B6.SOURCE',1,'The actual source interior X minus negative face must be identified with R4.','No exact producer or finer source decomposition is located; one source-interior recognition slot is an ESTIMATE.')
boundaries['R10.B6.SOURCE']=dict(result='NOT LOCATED',searched=[doc('beta','PROOF_DAG.md')+':58',doc('bi','HANDOFF.md')+':34–40'])
named('R10.B6.TARGET',doc('beta','PROOF_DAG.md'),[('beta.Yinterior','Actual alpha identifies the SAME Y interior with R4',58),('beta.Ycollar','Match that Y negative face/collar with the selected actual design',58)])
named('R10.B7',doc('beta','PROOF_DAG.md'),[('beta.saturation','Saturation of the removed negative face',59),('beta.interiorproper','Proper interior restriction',59),('beta.infinity','Continuity at infinity',59),('beta.spherefibers','Exact extended sphere fibers',59),('beta.spheretopology','One-point / explicit sphere quotient topology comparison',59)])
named('R10.B11.EXT',doc('beta','PROOF_DAG.md'),[('beta.modelmap','Marked model homeomorphism with Q versus T radius rescaling',63),('beta.fullcollar','Actual full-collar inclusion or admissible normalization extension',63),('beta.sameY','r compatible with the SAME q_alpha and Y',63)])
# Whitney/DET (source audit, not a new route).
wa='integration/research/audit_whitney_20261020/REPORT.md'
named('R11.DET',wa,[('DET.middle','W02 actual compatible four-dimensional middle, boundary and group data',18),('DET.pair','W03 actual algebraic opposite-sign pairing inputs',19),('DET.immersed','W04 general framed immersed Whitney disks from actual pair/dual data',20),('DET.embedded','W06 clean locally flat embedded disks with actual dual/framing/complement controls',22),('DET.moves','W08 actual controlled geometric intersection removal (beyond fixed model)',24)],'Historical audit identifies these actual-chain gaps. New H3/H4/H5 targets do not by themselves establish an equivalence of every audit input; no unproved alias is invented.')
cap= 'codex-2/research/git_codex/lead_cap_finger_r12/source/PairPreparationOfLabel.lean'
named('R11.CAPINPUT',cap,[('cap.witness','OriginalImmersionWitness for the SAME F,g',68),('cap.enumeration','Actual expanded hit enumeration E and kept-point/basepoint equalities',72),('cap.smooth','hSmoothG: smooth original g',77),('cap.rank','hRankG: injective differential',78),('cap.interior','hInteriorG: image in the regular interior',79),('cap.double','hDoubleG: finite actual double-point images',80),('cap.signs','hMu and prescribed opposite lower/upper oriented coefficients',81),('cap.whisker','selectedResidualWhiskerClause',92),('cap.thickened','repairedSphereAtWithThickenedCornersProperty',94)],'The source provides an exact conditional application, not these premises on every original family. Positivity/continuity/domain variables are retained in the quoted type, not separately advertised as hard geometric tasks. The parked iteration/empty-residual design remains a different issue.')
boundaries['R11.CAPINPUT']=dict(result='EXACT CONDITIONAL INPUTS LOCATED; actual universal extraction still missing',statements=['pairPreparation_of_label (premises at lines68–94)'],evidence=[ev(cap,61),ev(cap,68),ev(cap,94),ev('codex-2/research/git_codex/lead_cap_finger_r12/HANDOFF.md',8)])
refs('R13.UNIVERSAL',['R15.H1','R15.H2','R16.H3','R16.H4','R16.H5','R16.H6.E','R16.H6.ITINERARY'],doc('h6','PROOF_DAG.md'),87,'Universal quantification over the same own realization, not another independent five-leaf geometry package.')
none('R13.BARE_BINDING',0,'The old all-U product hypothesis is stronger than the sufficient own-U solver.','The proved terminal_of_ownProduct bypasses that stronger binding for the original conclusion; zero ESTIMATE work is charged, not a theorem asserting an all-U implication.')
boundaries['R13.BARE_BINDING']=dict(result='NOT LOCATED, and not a required edge on the proved sufficient own-U route',searched=[doc('term','source/OriginalRealizationTerminal.lean')+':32–59',doc('term','source/OriginalRealizationTerminalTarget.lean')+':50–70','codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:15–34'],evidence=[ev(doc('term','source/OriginalRealizationTerminal.lean'),32),ev(doc('term','source/OriginalRealizationTerminal.lean'),37)])
buildsrc=doc('survey','ROWS_STATE.md')
named('R14.BUILD',buildsrc,[('build.DS026','Recover/rebuild missing DS-026 source in reproducible paths',142),('build.DS027','Recover/rebuild missing DS-027 source in reproducible paths',142),('build.imports','Remove dependence on vanished temporary object paths',142),('build.validation','Validate complete actual theorem and source/kernel/axiom closure',142),('build.delivery','Required reproducible delivery',142)],'Engineering gates, not mathematical theorem leaves; listed and sized but excluded from mathematical leaf totals. Prove residual geometry is a prerequisite already inventoried, not an extra build leaf.')
for key in exp['R14.BUILD']:leaves[key]['engineering']=True
boundaries['R14.BUILD']=dict(result='ENGINEERING GATES LOCATED; no unconditional unified receipt located',searched=[buildsrc+':139–144',doc('term','source/OriginalRealizationTerminal.lean')],evidence=[ev(buildsrc,142)])
# H1 / H2 source decomposition.
none('R15.H1.CORNER',1,'The old handle design retains the at-least-four-corner incidence risk for actual I4 geometry.','No finer frozen corner producer is named; one unresolved incidence slot is an ESTIMATE and may be subsumed by I4.')
none('R15.H2.A1',1,'The source needs a compact smooth cornered chunk from two neat frontiers.','A1 has no named smaller supplier decomposition; one chunk-realization slot is an ESTIMATE.')
h2dag=doc('h2','PROOF_DAG.md')
named('R15.H2.A3',h2dag,[('H2.A3a','A3a local quadrant chamfer/rounding model',54,None,'M'),('H2.A3b','A3b globalization along corner collars',54,None,'L')])
fields('R15.H2.A4',doc('h2','source/H2R5Target.lean'),'SmoothRealizationR5')
named('R15.H2.B1',h2dag,[('H2.B1.Y','pi1(Y)=0',56,None,'M'),('H2.B1.zero','Three maps into Y+ vanish',56,None,'M'),('H2.B1.iso','Isomorphism conditions for Y+ and Q+',56,None,'M')],'Source explicitly gives M each (3); this preserves its grouping, not a new split of three zero-map clauses into three tasks.')
refs('R15.H2.B2',['R15.H2.B2.S'+str(i) for i in range(1,9)],doc('b2','VERDICT.md'),16,'The parent B2 and S1–S8 cannot all be charged as independent leaf bundles.')
none('R15.H2.B3A',1,'The source needs one genuine sided R5.1 handle attachment with corner smoothness off Corner k.','It gives no smaller named producer decomposition; one relative handle-instance slot is an ESTIMATE.')
named('R15.H2.B3B',h2dag,[('H2.B3b.induction','Induction over critical levels using B3a',59),('H2.B3b.regular','Regular cuts at the actual Morse height',59),('H2.B3b.horizontal','Horizontal level data',59),('H2.B3b.side','SideCollars',59)])
named('R15.H2.C1',h2dag,[('H2.C1.chain','Relative handle chain complex',75),('H2.C1.free','Only nonzero relative module: projective then free finite rank',61),('H2.C1.carried','Basis carried by some Y=W_n minus W_(n+k)',61)])
refs('R15.H2.C2',['R15.H2.C2.GEOMETRY'],doc('c2a','HANDOFF.md'),15,'Both pure algebra targets are already proved; no second estimate is charged to the parent.')
named('R15.H2.D1',h2dag,[('H2.D1.handles','Relative Q+ handle structure',64),('H2.D1.slide','Slide complement 3-handles underneath B',64),('H2.D1.order','Reorder levels',64),('H2.D1.X','Resulting only-2/3 handle structure on X=Z minus B',64)])
none('R15.H2.D2',1,'The source needs pi1 isomorphisms for X and its faces after D1.','No separate proof-ready decomposition of those maps is supplied there; one face-group comparison bundle is an ESTIMATE.')
named('R15.H2.E2',h2dag,[('H2.E2.seven','Seven-fold inclusions of Spec5',67),('H2.E2.slabs','Slabs S1 through S6 with Diagram10.6 vertex labels',67)])
h3dag=doc('h3','PROOF_DAG.md')
named('R15.H2.COMPARE',h3dag,[('H2.compare3','Canonical oriented characteristic-cell compare3',141),('H2.compare2','Canonical oriented characteristic-cell compare2',141),('H2.compare_d','Normalized chain-map equation compare_d',141),('H2.homology','Homology/tail comparisons',141)],'Zero comparison maps satisfy the bare equation; normalization remains part of the named actual comparison, not a solved map.')
# H3 formal schema fields and source-named geometric constructions.
fields('R16.H3.A0',doc('h3','source/H3TargetR2.lean'),'OrientedSheets')
fields('R16.H3.A1',doc('h3','source/H3TargetR2.lean'),'SlabLevelsR2')
named('R16.H3.A2',h3dag,[('H3.A2.H2','Level H2/intersection-form object',34),('H3.A2.Td','Integral descending duals T_d',34),('H3.A2.Ta','Integral ascending duals T_a',34)],'Not frozen per source. No extra Hurewicz/excision tasks are invented beyond the named objects.')
named('R16.H3.TSHRINK',h3dag,[('H3.shrink.remove','Remove first-stage disk collar',89),('H3.shrink.shadow','Identify the collar as the shadow annulus',89),('H3.shrink.reparam','Reparametrize the remaining tower onto Stage Q5',89)],'Budget M applies to the whole shrink bundle, not M to each child.')
none('R16.H3.C2',1,'The source asks for GL_n(Z) generation by slides, signs and permutations.','H2 C2 algebra now provides column/kernel targets, but no exact compiled H3 GL-generation bridge was located; one bridge slot is an ESTIMATE.')
named('R16.H3.C3',h3dag,[('geom.slide','One actual handle slide with band-summed sphere',43),('geom.sign','One actual sign change on the R2.1 export',43),('geom.permute','One actual handle permutation on the R2.1 export',43)])
refs('R15.H2.C2.GEOMETRY',exp['R16.H3.C3'],doc('c2a','HANDOFF.md'),15,'Shared elementary geometric-operation library requirement. Actual kernel-basis application/provenance remains in H2 C2; no equality of unrelated concrete passed configurations is asserted.')
none('R16.H3.D1',1,'The source asks for the group-ring delta pairing after the first pi1-death inclusion.','It explicitly says the statement is not frozen, and gives no smaller producer list; one labelled-pairing slot is an ESTIMATE.')
fields('R16.H4.T0',doc('pc2','source/ControlledSBPlacementTargetR2.lean'),'SixStageGeometry')
fields('R16.H4.T3',doc('thread','source/ThreadingChartTarget.lean'),'RelativeOpenStandard')
# Whitney formula/action source requirements.
wh=doc('h45','PROOF_DAG.md')
named('R16.H5.W0',wh,[('Whitney.formula','Framed local Whitney formula on the selected chart',23),('Whitney.effect','Paired endpoint effect / RemovesPair',51)],'No named local formula producer exists; these are the two source-described conclusions, not two newly frozen theorems.')
named('R16.H5.W1',wh,[('Whitney.ambient','Relative ambient extension',24),('Whitney.support','Required support control',24),('Whitney.clean','Clean other sheets',24)])
named('R16.H5.W2',wh,[('Whitney.finite','Finite composition / remove all paired points',25),('Whitney.standard','Protected matched standard transverse points',25)],'100–500 is the source budget for the whole W2 bundle after W0/W1, not a separate budget for each child.')
# H6 exact frozen record fields, and explicit reuse of the R4 belt producer.
pres=fields('R16.H6.E2',doc('h6','source/TopChunkTarget.lean'),'CancellingPresentation')
fields('R16.H6.N1',doc('h6','source/TopChunkTarget.lean'),'CancellingPresentation',only=['crossing','crossing_only'])
fields('R16.H6.E3',doc('h6','source/OneChunkTarget.lean'),'ExchangedChunk',only=['side_eq','side_chart_eq'])
refs('R16.H6.E4',['R16.H5.BELTS'],h3dag,144,'R4 replaces nonspherical K complex carriers by honest final belts. E4 is an old risk mapped to that supplier, not another independent belt-sphere library.')
fields('R16.H6.SEAMS',doc('h6','source/OneChunkTarget.lean'),'SharedSeams')
it=fields('R16.H6.ITINERARY',doc('h6','source/OneChunkTarget.lean'),'Itinerary')
fields('R16.H6.T1A',doc('h6','source/OneChunkTarget.lean'),'Itinerary',only=['faces','continuation','bottom_cover','forward','backward'])
fields('R16.H6.T1E',doc('h6','source/OneChunkTarget.lean'),'Itinerary',only=['unique'])
none('R16.H5.PORTFORMULA',1,'The migrated gate still needs the legacy formula-origin premise D.whitney_formula.','No independent certified meaning/producer is located for that legacy port; one binding slot is an ESTIMATE, not a redesigned Whitney action.')
# B2S1–S8: explicit construction requirements from INVENTORY, not 8*5 guessed tasks.
inv=doc('b2','INVENTORY.md')
b2spec={
 'S1':[(85,'Compact-sided smooth height with the lower/upper 0/1 equations'),(86,'Prescribed height on a side neighborhood'),(87,'No boundary critical points'),(87,'Finite interior Morse critical data'),(87,'Side-tangent gradient-like field'),(88,'SAME carrier and face identification')],
 'S2':[(116,'Side-relative adjacent swap'),(117,'Finite inversion induction'),(118,'Retain collar, faces and original chunk identifications')],
 'S3':[(145,'Bounded connection paths / lower-face nonemptiness'),(146,'Isolate suitable 0/1 pairs'),(146,'Finite elimination with decreasing count and unchanged other indices')],
 'S4':[(207,'Genuine local cancelling (2,3)-pair insertion'),(208,'Retain SAME chunk and fixed side'),(208,'Explicit inserted critical data'),(209,'Inserted 2-handle with movable attaching circle')],
 'S5':[(211,'From smooth circle homotopy to isotopy of embeddings'),(212,'Relative fixed-data condition'),(213,'Supported ambient isotopy/diffeomorphism extension'),(214,'Attaching normal-data transport'),(214,'Parametric self-intersection avoidance and compatible charts')],
 'S6':[(217,'B1 maps give homotopy to a once-traversing 1-handle loop'),(218,'Realize that isotopy in the handle/Morse data'),(219,'Unique transverse belt crossing'),(219,'Cancel the isolated (1,2) pair'),(220,'Decreasing-count iteration retaining added 3-handles and SAME relative chunk')],
 'S7':[(222,'Relative first cancellation supported off fixed side collar'),(224,'Return smooth Morse data'),(224,'Preserve exact surviving indices'),(224,'Preserve face/side equations')],
 'S8':[(237,'Reverse height and collars'),(238,'Opposite-face B1 data for the already-counted low-index pipeline'),(239,'Transport statements back'),(239,'Preserve already-removed indices')]
}
for id,spec in b2spec.items():named('R15.H2.B2.'+id,inv,[('B2.'+id+'.'+str(i+1),name,line) for i,(line,name) in enumerate(spec)],'These are source-listed requirements, some conjunctive. This is the exact explicit source frontier, not a claim they are proof-minimal or independently assignable tasks. The parent block line budget is not copied onto every requirement.')
# Extra source substructure on frozen parents, needed to expose repeated rollups.
frozen_rollups={
 'R08.T51':['R08.8.ITERATION'],
 'R08.2.SMOOTH':['R08.2.A0','R08.2.INJ','R08.2.EMB','R08.2.NEG','R08.2.LOCAL','R08.2.OUTSIDE','R08.2.CONE'],
 'R15.H1':['R15.H1.I2','R15.H1.I3','R15.H1.I4','R15.H1.I5','R15.H1.FRONTIER','R15.H1.CORNER'],
 'R15.H2':['R15.H2.'+s for s in ['A1','A2','A3','A4','B1','B2','B3A','B3B','B4','C1','C2','C3','D1','D2','E1','E2','E3','A2D','A2E','MIDDLE']],
 'R15.H2.JOINT':['R15.H2.'+s for s in ['FLOW','INIT','SUPPORT','PAIRS','ORBITS','COMPARE','IDENT']],
 'R16.H3':['R16.H3.A','R16.H3.C','R16.H3.D','R15.H2.JOINT'],
 'R16.H3.A':['R16.H3.'+s for s in ['A0','A0FLIP','A1','A2','A3','A4','A5','A6','A7','A8','A10','A11']],
 'R16.H3.C':['R16.H3.C2','R16.H3.C3','R16.H3.C4'],
 'R16.H3.D':['R16.H3.D'+str(i) for i in range(1,8)],
 'R16.H4':['R16.H4.'+s for s in ['T0','T1','T2RAW','T2LIFT','T3','R0','R1']],
 'R16.H5':['R16.H5.'+s for s in ['ACTION','BELTS','PAIR','W4','W5']],
 'R16.H5.ACTION':['R16.H5.W'+str(i) for i in range(5)],
 'R16.H6.E':['R16.H6.'+s for s in ['E1','E2','N1','E3','E4']],
 'R16.H6.CERTIFIED':['R16.H6.E','R16.H6.T2'],
 'R16.H7':['R16.H6.CERTIFIED','R16.H6.ITINERARY'],
 'R13.PRODUCT':['R13.BLOCKS'], 'R13.BLOCKS':['R13.UNIVERSAL'],
 'R13.BARE':[], 'R14.ORIGINAL':['R13.PRODUCT']
}
for id,ch in frozen_rollups.items():
 exp[id]=ch;rollup_evidence[id]=reg[id]['evidence']
# Exact repeated Itinerary field bundles (these three are baseline frozen entries).
for id,only in [('R16.H6.T1B',['base','rooted','start_zero']),('R16.H6.T1C',['start','stop','window','two_legs']),('R16.H6.T1D',['side_agree'])]:fields(id,doc('h6','source/OneChunkTarget.lean'),'Itinerary',only=only)
# Current I2 decomposition: graph and transfer now proved, only arc-site/routing remain.
i2hand=doc('i2','HANDOFF.md')
arc=atom('R15.H1.I2','I2.ArcSiteLeaf','ArcSiteLeaf U (actual neat arc sites)',doc('i2','source/H1I2Statements.lean'),45)
routing=[atom('R15.H1.I2','I2.routing.'+str(i+1),name,i2hand,line) for i,(name,line) in enumerate([('Finite controlled component connections',38),('Relative general position of the routing paths',38),('Finite cutting at rho=c',39),('Simultaneous injectivity of both physical end maps',39)])]
exp['R15.H1.I2']=[arc]+routing;rollup_evidence['R15.H1.I2']=[ev(i2hand,31)]
# Original H1 I3–I5 source lists already give subleaves; shared handle model is now closed.
for id,line,names in [('I3',51,['I3a controlled homotopy Delta','I3b embedded/transverse Delta in dimension five','I3c 2-handle exchanges along subdisks','I3d finiteness from compact frontier','I3e preserve Inv1 and Inv2']),('I4',52,['I4a finite generation of relative H2','I4b embedded 2-handle representatives / Hurewicz','I4c subtraction and defining function','I4d preserve Inv1–3 and parity']),('I5',53,['I5a finite generation of frontier pi1','I5b embedded one-sided disks for generators','I5c back-and-forth interior 2-handle trades','I5d preserve Inv1–4'])]:
 named('R15.H1.'+id,doc('h1','PROOF_DAG.md'),[(id+'.'+str(i+1),name,line) for i,name in enumerate(names)],'Older source decomposition: actual weak geometry remains unproved, but the shared local handle model is now proved. No source size is apportioned to every child.')
# Required total coverage check occurs before any reports are emitted.
assert set(und)<=set(exp),sorted(set(und)-set(exp))
# Count allowances where sources give no bottom decomposition: explicitly ESTIMATE, varied by required output constructions.
# These are not proposed lemmas, proof routes or frozen statements.
count_allowances={
 'R07.RESIDUAL':(2,'The unresolved boundary-framing problem needs the prescribed Whitney-circle boundary data and an extension compatible with the disk.','Allow two construction/check bundles; no exact row7 contract is located, so neither this number nor a finite upper bound is certified.'),
 'R08.4.NBHD_MODEL':(4,'The required comparison involves an actual neighborhood, a kinky-handle identification, smoothness, and matching attaching/framing data.','Allow one bundle for each of those four output aspects; no source claims they are independent or proof-minimal.'),
 'R08.4.WORDS':(2,'The missing word system needs actual geometric generators and identification of their common group words.','Allow two realization/comparison bundles; this is an estimate from the stated output, not a new proof route.'),
 'R08.4.FRAMING':(3,'The source lacks a relative Euler/framing object, its required extension, and compatibility with the prescribed boundary data.','Allow three specification/construction checks, compared in size with finished coordinate/framing-style packets; the source supplies no atomic task list.'),
 'R08.4.ADDENDUM':(4,'The omitted inductive step has a construction plus agreement, negligibility and framing conditions on its output.','Allow four output-check bundles at the source statement granularity; no inductive proof or new theorem statements are designed.'),
 'R08.GP.IMMERSION':(3,'The original relative filling needs smooth source data, an immersed representative with the fixed boundary, and finite/native incidence data.','Allow three construction/certification bundles; G2 only transports a supplied immersion and does not certify this count.'),
 'R08.8.CHART':(2,'The supplied root-chart input needs an actual chart and agreement with the prescribed root/collar geometry.','Allow two realization/compatibility bundles; the local supplied-chart theorem does not determine their atomic decomposition.'),
 'R10.B6.SOURCE':(2,'The source discussion requires genuine smooth engulfing/nested-ball geometry for the actual zero-framed source interior.','Allow two geometry/recognition bundles; no exact actual-source producer or finer proof-ready breakdown was located.'),
 'R15.H1.CORNER':(3,'The old corner risk concerns actual multi-corner incidence, suitability of the allowed local model, and compatibility with the resulting frontier.','Allow three checks within I4 geometry; they may collapse into that producer and are not asserted independent.'),
 'R15.H2.A1':(3,'The required chunk has cornered-manifold structure, compactness, and identification of its boundary faces.','Allow three output-construction checks; no exact smaller A1 producer list is stated in the source.'),
 'R15.H2.B3A':(3,'One relative handle attachment must produce the triad, the off-corner smooth structure, and the prescribed side collar.','Allow three output construction/check bundles; no new attachment proof is proposed.'),
 'R15.H2.D2':(3,'D2 asks for the ambient X and its two face inclusion/group comparisons.','Allow three group-map comparison bundles after D1; the exact separate Lean statements were not located.'),
 'R16.H3.D1':(2,'The required group-ring delta combines elimination of the labels through the death inclusion with the actual pairing comparison.','Allow two comparison bundles; the statement is explicitly unfrozen and no proof decomposition is certified.'),
 'R16.H5.PORTFORMULA':(2,'The port needs actual formula-origin geometry and a binding of it to the same legacy tuple/predicate.','Allow two geometry/binding bundles; no faithful replacement interpretation is designed by this inventory.')
}
for id,(n,r1,r2) in count_allowances.items():none(id,n,r1,r2)
# Additional explicit row8 adapter fields, already-frozen outputs in the accepted register.
fields('R08.8.COLLAR',pct,'AdmissibleCollar')
fields('R08.8.LIFT',pct,'CollarLift')
fields('R08.8.RAW',doc('pc','source/RawComparisonTargetR3.lean'),'RawStageComparison')
fields('R08.8.RAWCASSON',doc('pc','source/RawComparisonTargetR3.lean'),'RawCassonComparison')
frame=atom('R08.8.LIFT','FrameAgreement','FrameAgreement on the SAME chosen collar/raw tower bridge',doc('pc','source/RawComparisonTargetR3.lean'),25)
exp['R16.H4.T2LIFT']=['R08.8.LIFT',frame]
rollup_evidence['R16.H4.T2LIFT']=[ev(doc('pc','SPEC.md'),34)]
# Source budgets are collective when the source assigns one number to a parent bundle.
# Never multiply a parent budget by its number of named requirements.
bundles=[]
def bundle(id,text,path,line,cls=None):
 bundles.append(dict(id=id,source_line_budget=text,source_size_class=cls,evidence=[ev(path,line)]))
for i,(lo,hi,cls) in enumerate([(800,1600,'L'),(500,1000,'L'),(700,1400,'L'),(700,1400,'L'),(1800,3500,'XL'),(1400,2800,'XL'),(800,1600,'L'),(400,800,'L')],1):bundle('R15.H2.B2.S'+str(i),f'{lo}–{hi}',doc('b2','VERDICT.md'),15+i,cls)
for id,text,line in [('R16.H4.T0','>500',42),('R16.H4.T1','>500',43),('R16.H4.T2RAW','200->500+',44),('R16.H4.T2LIFT','200->500+',44),('R16.H4.T3','>500',45),('R16.H4.R0','>500',47),('R16.H4.R1','200–500+',48),('R16.H5.W0','>500',51),('R16.H5.W1','>500',52),('R16.H5.W2','100–500',53),('R16.H5.W3','100–300',54),('R16.H5.W4','200–500+',55),('R16.H5.W5','100–400',56)]:bundle(id,text,wh,line)
exp['R15.H2.B3.RESERVE']=['R15.H2.B3A','R15.H2.B3B']
bundle('R15.H2.B3.RESERVE','800–1600',inv,254,'L')
for key,line in [('G2',43),('G4',45)]:leaves[G[key]]['evidence'].append(ev(gpdag,line))
# Measured finished comparisons: exact files under source/, no build execution.
comparators={}
def comparator(k,name,scope,files):
 vals=[dict(path=scope+'/source/'+f,lines=len(file(scope+'/source/'+f))) for f in files]
 comparators[k]=dict(name=name,files=vals,measured_lines=sum(z['lines'] for z in vals),method='physical lines in the explicit source/ files, including comments/imports, excluding audits unless listed')
comparator('glue','handleTubularTarget_holds_unconditional',sc['has'],['H1ASuppliers.lean'])
comparator('coordinate','diskTransversalityTarget_holds',sc['gp'],['GPLBump.lean','GPLDiskRegular.lean','GPLDisk.lean'])
comparator('coordinates','hnf_coordinatesTarget_holds',sc['coords'],['HNFCProfile.lean','HNFCMap.lean','HNFCInverse.lean','HNFCMain.lean'])
comparator('algebra','kernelBasisTarget_holds',sc['c2a'],['C2AOps.lean','C2ARow.lean','C2ALift.lean','C2AIndependent.lean','C2AReduce.lean','C2AMain.lean'])
def canon(k):
 while k in leaves and leaves[k].get('alias_of'):k=leaves[k]['alias_of']
 return k
def bottom(k,stack=()):
 assert k not in stack,(k,stack)
 if k in leaves:
  if leaves[k].get('alias_of'):return bottom(leaves[k]['alias_of'],stack+(k,))
  return {k} if leaves[k].get('work',True) else set()
 if k in exp:return set().union(*(bottom(c,stack+(k,)) for c in exp[k])) if exp[k] else set()
 if k in reg:return {k} if reg[k]['state'] not in ['PROVED (unconditional)','CONDITIONAL'] else set()
 raise AssertionError(k)
# 112 baseline frozen entries remain in the sizing inventory even when rollups.
for k,x in frozen.items():
 if k not in leaves:
  leaves[k]=dict(id=k,name=x['lean_name'],kind='SOURCE FROZEN STATEMENT',module=module(k),introduced_for=k,evidence=x['evidence'],source_size_class=x['size'] if x['size']!='none given' else None,source_line_budget=None,source_size_verbatim=x['source_size_verbatim'],lean_statement=x['lean_name'],status='FROZEN-OPEN in accepted baseline; not independently rebuilt',parents=[])
# bottom must honor explicit expansions before treating a frozen parent as an atom.
def bottom(k,stack=()):
 assert k not in stack,(k,stack)
 if k in leaves and leaves[k].get('alias_of'):return bottom(leaves[k]['alias_of'],stack+(k,))
 if k in exp:return set().union(*(bottom(c,stack+(k,)) for c in exp[k])) if exp[k] else set()
 if k in leaves:return {k} if leaves[k].get('work',True) else set()
 if k in reg:return {k} if reg[k]['state'] not in ['PROVED (unconditional)','CONDITIONAL'] else set()
 raise AssertionError(k)
roots=list(und)+list(frozen)
frontier=set().union(*(bottom(k) for k in roots))
assert all(k in leaves for k in frontier)
engineering={k for k in frontier if leaves[k].get('engineering')};mathfront=frontier-engineering
# Attach named bundle budgets to frozen atomic statements, or collectively to their descendant frontier.
def parsebudget(text):
 if not text:return None
 s=text.replace('–','-').replace('—','-'); nums=[int(n) for n in re.findall(r'\d+',s)]
 if not nums:return None
 if s.startswith('>'):return [nums[0]+1,None]
 if s.startswith('<'):return [0,nums[0]-1]
 if len(nums)>=2:return [nums[0],None if '+' in s else nums[1]]
 if s.startswith('~'):return [nums[0],nums[0]]
 return [nums[0],nums[0]]
for k,x in frozen.items():
 raw=x['source_size_verbatim']
 if parsebudget(raw):
  # Avoid categorical source notes such as R2.1 or named historical line numbers.
  if re.search(r'^\s*(?:[<>~]|\d)',raw):
   leaves[k]['source_line_budget']=raw
   if not any(b['id']==k for b in bundles):bundles.append(dict(id=k,source_line_budget=raw,source_size_class=leaves[k]['source_size_class'],evidence=x['evidence']))
for k in frontier:
 x=leaves[k]
 if x.get('source_line_budget') and not any(z['id']==k for z in bundles):bundles.append(dict(id=k,source_line_budget=x['source_line_budget'],source_size_class=x.get('source_size_class'),evidence=x['evidence']))
# Size estimates are comparisons, not proof designs or promises. Kept separate from source numbers.
def estimated_size(x):
 text=x['name'].lower();src=x.get('source_size_class')
 if x['kind']=='ESTIMATE':
  parent=x['introduced_for'];text+=' '+reg[parent]['notes'].lower()+' '+' '.join(entryinfo.get(parent,{}).get('estimate_reasoning',[])).lower()
 if src in ['S','M','L','XL']:cls=src
 elif re.search(r'general framed immersed|clean locally flat embedded|boundary-fixed diffeomorphism|parametric self-intersection',text):cls='XL'
 elif re.search(r'isotop|engulf|homology|pi1|whitney|immers|normal|fram|transvers|filling|slic|dual|field|chart|smooth|extend|realization|neighborhood|neighbourhood',text):cls='L'
 elif re.search(r'equation|identif|coheren|finite|index|incidence|support|bound|inject|proper|closed',text):cls='M'
 else:cls='M'
 if cls=='S':comp='glue';factors=(1,3)
 elif cls=='M':comp='coordinate';factors=(1,3)
 elif cls=='L':comp='coordinates';factors=(2,8)
 else:comp='coordinates';factors=(4,16)
 if cls in ['S','M'] and re.search(r'gl_n|matrix|pure algebra|kernel basis|column reduction',text):comp='algebra'
 n=comparators[comp]['measured_lines']
 return dict(label='ESTIMATE',size_class=cls,lines=[n*factors[0],n*factors[1]],comparison=comp,measured_reference_lines=n,factors=list(factors),reason='Comparative allowance for the stated construction/compatibility bundle relative to the named finished source packet. No statement that this scale is sharp or an upper bound.')
size_ids=set(frozen)|frontier
sizes=[]
for k in sorted(size_ids):
 x=leaves[k];source_range=parsebudget(x.get('source_line_budget'))
 est=estimated_size(x)
 x['estimate_size']=est
 sizes.append(dict(id=k,name=x['name'],module=x['module'],kind=x['kind'],counted_in_frontier=k in frontier,mathematical=k not in engineering,rollup_of=sorted(bottom(k)) if k in exp else [],source_size_class=x.get('source_size_class'),source_line_budget=x.get('source_line_budget'),source_line_range=source_range,source_evidence=x['evidence'],estimated_size_class=None if x.get('source_size_class') else est['size_class'],estimated_line_range=None if source_range else est['lines'],estimate=est if (not source_range or not x.get('source_size_class')) else None))
for row in sizes:
 if not row['mathematical']:
  row.update(estimated_size_class=None,estimated_line_range=None,estimate=None,line_estimate_status='NOT APPLICABLE: engineering gate, not a new mathematical proof-line construction; source recovery cost not located')
# Nonoverlapping collective source budgets. Coverage is explicit; per-child estimates under a covered bundle are NOT summed again.
covered=set();chosen=[];excluded=[]
for z in sorted(bundles,key=lambda z:(-len(bottom(z['id'])),z['id'])):
 cov=bottom(z['id'])&mathfront
 if not cov:continue
 if cov&covered:excluded.append(dict(**z,reason='Overlaps an earlier chosen source budget; no second charge'));continue
 ran=parsebudget(z['source_line_budget'])
 if not ran:continue
 z=dict(**z,coverage=sorted(cov),line_range=ran,module=(leaves[z['id']]['module'] if z['id'] in leaves else module(z['id'])))
 chosen.append(z);covered|=cov
# Source XL blocks retain their original source labels; remove only a parent with explicitly XL-labelled registered children.
source_xl=[k for k,z in reg.items() if z['state'] not in ['PROVED (unconditional)','CONDITIONAL'] and z['size']=='XL']
nonparent_xl=[k for k in source_xl if not any(d!=k and d.startswith(k+'.') for d in source_xl)]
xl_coverage=set().union(*(bottom(k) for k in nonparent_xl))
stats={}
for m in MODULES:
 f={k for k in mathfront if leaves[k]['module']==m};cb=[z for z in chosen if z['module']==m]
 srlo=sum(z['line_range'][0] for z in cb);srhi=None if any(z['line_range'][1] is None for z in cb) else sum(z['line_range'][1] for z in cb)
 unc=f-covered;elo=sum(leaves[k]['estimate_size']['lines'][0] for k in unc);ehi=sum(leaves[k]['estimate_size']['lines'][1] for k in unc)
 stats[m]=dict(sourced_leaves=sum(leaves[k]['kind']!='ESTIMATE' for k in f),estimated_leaves=sum(leaves[k]['kind']=='ESTIMATE' for k in f),engineering_gates=sum(leaves[k]['module']==m for k in engineering),source_xl_blocks=[k for k in nonparent_xl if module(k)==m],estimated_xl_labels=[k for k in f-xl_coverage if leaves[k]['estimate_size']['size_class']=='XL' and not leaves[k].get('source_size_class')],sourced_lines=[srlo,srhi],estimated_uncovered_lines=[elo,ehi],covered_leaf_count=len(f&covered),uncovered_leaf_count=len(unc))
# Existing proved/conditional tools corresponding to book steps; actual geometric inputs remain open.
tools_for_steps={
 'L:T51.6.ITERATE':('CassonGeometricControl.exists_controlled_compactification','PROVED conditional tool; ControlledRegions, strict nesting, d and region matching are explicit inputs','integration/research/parallel_codex/casson_geometric_control/ActualTreeEnds.lean',55),
 'L:T51.7.TREE':('SBDefiningData.infinite; correctedCalibrationTarget_holds','Infinite extension still an actual output; generic corrected calibration PROVED',doc('pc','source/PlacementSuppliersR3.lean'),79),
 'L:T51.7.FINITE':('SBDefiningData.finiteModel; prefixComparisonTarget_holds','Corrected finite-prefix topology PROVED; actual coherent smooth exterior comparison OPEN',doc('prefix','source/PrefixComparisonProof.lean'),19),
 'L:T51.7.QUOTIENT':('correctedUnionTarget_holds / quotientEndsTarget_holds','PROVED topological tools on their own specified data; actual smooth defining geometry OPEN',doc('pres','source/CorrectedCarrier.lean'),50),
 'L:T51.8.ENDS':('CassonDecompositionEnds.Regions.endHomeomorph','PROVED abstract region/end tool, not the actual controlled-region producer','integration/research/parallel_codex/casson_decomposition_ends/QuotientEnds.lean',91),
 'L:T51.8.EXTEND':('CassonDecompositionEnds.extensionHomeomorph','PROVED conditional extension on compact X,H with strict nesting, d and hmatch; actual inputs OPEN','integration/research/parallel_codex/casson_decomposition_ends/ControlledQuotientExtension.lean',132),
 'L:T51.8.CONTINUITY':('CassonDecompositionEnds.extensionHomeomorph','Conditional tool includes continuity/inverse; actual strict nesting and component matching OPEN','integration/research/parallel_codex/casson_decomposition_ends/ControlledQuotientExtension.lean',137)
}
for z in booksteps:
 if z['id'] in tools_for_steps:
  name,status,path,line=tools_for_steps[z['id']];z['lean_statement']=name;z['lean_state']=status;z['evidence'].append(ev(path,line));leaves[z['id']]['lean_statement']=name;leaves[z['id']]['status']=status
boundaries['R07.RESIDUAL']['known_narrower_completion']={'theorem':'originalResidualTubesPairTarget_holds','producer':ev('integration/research/git_codex/actual_original_residual_normal_tubes/source/OriginalResidualTubeMain.lean',15),'consumer':ev('integration/research/git_codex/actual_original_residual_normal_tubes/source/OriginalResidualTubeForget.lean',31),'limit':'This does not identify/close a whole row7 Whitney-boundary framing contract.'}
file('integration/coord/lead/SCHEDULE.md')
# Snapshot-backed source evidence is immutable for this continuation.
for path,data in cache.items():
 p=O/'leaf_evidence_snapshots'/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
for x in leaves.values():
 for e in x['evidence']:
  if e.get('path') in cache and not e.get('snapshot_path'):e['leaf_snapshot_path']='leaf_evidence_snapshots/'+e['path']
# Every requested baseline entry is present, with a literal bottom-source/estimate separation.
entries=[]
for k,x in und.items():
 bskeys=sorted(bottom(k));s=[t for t in bskeys if leaves[t]['kind']!='ESTIMATE'];e=[t for t in bskeys if leaves[t]['kind']=='ESTIMATE']
 info=entryinfo[k]
 entries.append(dict(id=k,baseline_state=x['state'],baseline_lean_name=x['lean_name'],module=module(k),**info,bottom_leaf_ids=bskeys,sourced_bottom_leaf_ids=s,estimated_bottom_leaf_ids=e,sourced_count=len(s),estimated_count=len(e),engineering_count=sum(t in engineering for t in bskeys),deduplication='Counts for different parents overlap; only the global canonical frontier is summed.'))
assert len(entries)==79
meta=dict(schema='lead-leaf-inventory/v1',audit_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),baseline_entries=262,baseline_frozen=112,baseline_undecomposed=79,baseline_open=191,count_rule='Bottommost explicitly named source task/requirement/schema field, stopping at bundled mathematical objects; no imported-library recursion. Universal repeated constructions count once. Certified source aliases and explicit parent rollups are deduplicated; unresolved overlaps are not merged. This is a source specification frontier, not a proof-minimality certificate.',exact_proof_leaf_count='NOT DETERMINABLE from these sources: unknown contracts and indivisibility remain; estimates are not merged into sourced counts.',sourced_mathematical_frontier=sum(leaves[k]['kind']!='ESTIMATE' for k in mathfront),estimated_mathematical_slots=sum(leaves[k]['kind']=='ESTIMATE' for k in mathfront),engineering_gates=len(engineering),retained_baseline_frozen_atoms=len(mathfront&set(frozen)),baseline_frozen_rollups=sum(k in exp for k in frozen),none_in_sources_entries=sum(e['decomposition']=='NONE IN SOURCES' for e in entries),source_xl_label_count=len(source_xl),source_xl_parent_excluded=[k for k in source_xl if k not in nonparent_xl],source_xl_nonparent_count=len(nonparent_xl),budgets_note='Collective source bundle budgets are counted once. Per-child estimates are provided but excluded from estimated totals when covered by a source budget. Source lower-only budgets retain an unbounded upper total. Physical source line measures include comments/imports; estimates are uncalibrated comparisons, not forecasts.')
meta.update(source_budget_total=[sum(z['sourced_lines'][0] for z in stats.values()),None if any(z['sourced_lines'][1] is None for z in stats.values()) else sum(z['sourced_lines'][1] for z in stats.values())],estimated_uncovered_line_total=[sum(z['estimated_uncovered_lines'][i] for z in stats.values()) for i in range(2)],schema_field_requirements=sum(k.startswith('L:FIELD:') for k in mathfront),source_non_schema_requirements=sum(not k.startswith('L:FIELD:') and leaves[k]['kind']!='ESTIMATE' for k in mathfront))
result=dict(metadata=meta,entries=entries,leaf_nodes=list(leaves.values()),frontier_ids=sorted(mathfront),engineering_frontier_ids=sorted(engineering),frozen_inventory_ids=sorted(frozen),frozen_rollups=frozen_rollups,aliases=field_alias,book_rows_5_to_8=booksteps,boundary_investigations=boundaries,size_inventory=sizes,comparators=comparators,chosen_collective_source_budgets=chosen,excluded_overlapping_source_budgets=excluded,module_totals=stats)
(O/'leaf_count.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
(O/'LEAF_SIZES.json').write_text(json.dumps(dict(comparators=comparators,size_inventory=sizes,chosen_source_budgets=chosen),indent=2,ensure_ascii=False)+'\n')

(O/'leaf_source_manifest.json').write_text(json.dumps({'snapshot_utc':meta['audit_utc'],'sources':[{'path':p,'snapshot':'leaf_evidence_snapshots/'+p,'sha256':hashlib.sha256(d).hexdigest(),'bytes':len(d)} for p,d in cache.items()]},indent=2)+'\n')
