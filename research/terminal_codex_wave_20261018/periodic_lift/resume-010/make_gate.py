"""Mechanical adaptation of ROOT_ACCEPTED resume009 gate, HERE-only writes."""
from pathlib import Path
import difflib
H=Path(__file__).resolve().parent;base=H.parent/'resume-009/verify.py';s=base.read_text()
s=s.replace('frozen resume-006 fresh7, three accepted peers.','frozen resume-007 fresh4, four accepted peers.')
s=s.replace("casson_whitehead_geometry/resume-006'","casson_whitehead_geometry/resume-007'")
s=s.replace("PRIOR005 = AUTHOR.parent / 'resume-005'", "PRIOR005 = AUTHOR.parent / 'resume-005'\nPRIOR006 = AUTHOR.parent / 'resume-006'")
s=s.replace("PEER005 = HERE.parent / 'resume-008'", "PEER005 = HERE.parent / 'resume-008'\nPEER006 = HERE.parent / 'resume-009'")
s=s.replace("FRESH = ['ReverseClaspDisk', 'ReverseClaspIntersections', 'ReverseClaspAssembly', 'ReverseClaspNormalCoordinates', 'ReverseClaspLocalHomology', 'ReverseClaspClassNormalization', 'Audit006']", "FRESH = ['ReverseClaspLocalization', 'ReverseClaspTubeHomology', 'ReverseClaspZeroFraming', 'Audit007']")
s=s.replace("AUDIT = 'IndependentReverseClaspAudit'", "AUDIT = 'IndependentZeroFramingAudit'")
s=s.replace('FROZEN_FINAL_TARGETS_AND_THREE_ACCEPTED_PRIORS','FROZEN_FINAL_TARGETS_AND_FOUR_ACCEPTED_PRIORS')
s=s.replace("    av = load(AUTHOR / 'verification.json')", "    assert sha(PEER006 / 'verification.json') == inputs['accepted006_verification_sha256'] == 'a820626c3beee309cd8382ffe71980c5f8167afafb5d20784f086a927dbdc906'\n    v006 = load(PEER006 / 'verification.json')\n    r006 = load(PEER006 / 'root-acceptance.json')\n    assert v006['pass'] and v006['independent_mathematical_review'] and v006['all_compiled_declaration_count'] == 195\n    assert r006['status'] == 'ROOT_ACCEPTED_CASSON006_REVERSE_DISK_AND_ACTUAL_LOCAL_HOMOLOGY'\n    assert r006['verification_sha256'] == sha(PEER006 / 'verification.json')\n    av = load(AUTHOR / 'verification.json')")
s=s.replace("av['all_own_compiled_declarations'] == 195", "av['all_own_compiled_declarations'] == 88")
s=s.replace("assert not av['intrinsic_zero_framing_theorem_proved']", "assert av['intrinsic_zero_framing_theorem_proved']")
s=s.replace("loader = list(map(Path, load(PEER005 / 'environment.json')['LEAN_PATH'].split(':')))", "loader = list(map(Path, load(PEER006 / 'environment.json')['LEAN_PATH'].split(':')))")
s=s.replace("loader == [PEER005 / 'objects-fresh2',", "loader == [PEER006 / 'objects', PEER005 / 'objects-fresh2',")
s=s.replace("load(PEER005 / 'actual-loader.json')]", "load(PEER005 / 'actual-loader.json'), load(PEER006 / 'actual-loader.json')]")
s=s.replace("load(PEER005 / 'hashes-before.json')]", "load(PEER005 / 'hashes-before.json'), load(PEER006 / 'hashes-before.json')]")
s=s.replace("    prior = {**prior003, **prior004, **prior005}", "    prior006 = {name: ROOT / item['source'] for name, item in v006['sources'].items() if name != 'Audit006'}\n    assert len(prior006) == 6\n    prior = {**prior003, **prior004, **prior005, **prior006}")
s=s.replace("else (PEER005, PRIOR005, v005))", "else ((PEER005, PRIOR005, v005) if name in prior005 else (PEER006, PRIOR006, v006)))")
s=s.replace("oldloaders[0 if name in prior003 else (1 if name in prior004 else 2)][name]", "oldloaders[0 if name in prior003 else (1 if name in prior004 else (2 if name in prior005 else 3))][name]")
s=s.replace('import Audit006','import Audit007')
start=s.index('#check Poincare4D.ReverseClasp.reverseDisk_boundary');end=s.index("''')",start)
s=s[:start]+'''#check Poincare4D.ReverseClasp.other_localization_zero
#check Poincare4D.ReverseClasp.localDiskClass_normalization
#check Poincare4D.ReverseClasp.root_margin
#check Poincare4D.ReverseClasp.localTranslationIso_hom
#check Poincare4D.ReverseClasp.small_translation_square
#check Poincare4D.ReverseClasp.localDiskClass_from_small
#check Poincare4D.ReverseClasp.radialTube_fixed_radius
#check Poincare4D.ReverseClasp.tubeCoordinates_boundary
#check Poincare4D.ReverseClasp.small_punctured_factorization
#check Poincare4D.ReverseClasp.actual_local_contribution
#check Poincare4D.ReverseClasp.frozen_zeroFraming
#print Poincare4D.ClaspSpanning.ZeroFraming
#check (Poincare4D.ReverseClasp.frozen_zeroFraming :
  ∀ (b : Bool) (c : DifferentialGeometry.Topology.integralSingularHomology 1 Circle),
    DifferentialGeometry.Topology.integralSingularHomologyMap 1
      (Poincare4D.ClaspSpanning.parallelInComplement b) c = 0)
'''+s[end:]
s=s.replace('Exact ROOT_ACCEPTED resume003/004/005 independent source/object closure','Exact ROOT_ACCEPTED resume003/004/005/006 independent source/object closure')
s=s.replace('accepted_research_prefixes=list(map(str,loader[:3]))','accepted_research_prefixes=list(map(str,loader[:4]))')
s=s.replace('Six complete new mathematical sources and the frozen author command-audit source freshly rebuilt; three ROOT_ACCEPTED peer prefixes','Three complete new mathematical sources and the frozen author command-audit source freshly rebuilt; four ROOT_ACCEPTED peer prefixes')
s=s.replace('== 195\n    counts =','== 88\n    counts =')
s=s.replace('AuthorAudit006Fresh','AuthorAudit007Fresh').replace("AUTHOR / 'Audit006.lean'", "AUTHOR / 'Audit007.lean'")
s=s.replace('fresh_mathematical_source_count=6','fresh_mathematical_source_count=3')
s=s.replace('author_expected_header_count=6970','author_expected_header_count=6974').replace('len(actual)==6970','len(actual)==6974')
s=s.replace("scope='Literal actual reverse disk for frozen corrected reflected parallel; exhaustive four cubic core preimages; direct original-core-complement H1 excision assembly; actual orientedTube normal parameters and common-meridian H1 transport; actual Frechet-derivative/local singular H2 sign action; localization of WHOLE disk relative class at each puncture to common origin class. No excision-summand shrinking comparison or punctured-tube H1 comparison is asserted.'", "scope='The ORIGINAL unchanged ClaspSpanning.ZeroFraming b for both signs: actual equal-pair localization eliminates other three summands; actual kth summand normalization and translation/excision shrinking; original reflected radial tube and relative exactness remove radius and extending longitude; actual local H2 action and arbitrary-circle phase normalization give actual local contribution; real finite sum cancels in the ORIGINAL sphereCurve complement. No Whitehead/Casson or ambient relative recognition is asserted.'")
s=s.replace('local_excision_summand_comparison_proved=False','local_excision_summand_comparison_proved=True').replace('punctured_tube_boundary_comparison_proved=False','punctured_tube_boundary_comparison_proved=True').replace('intrinsic_zero_framing_proved=False','intrinsic_zero_framing_proved=True')
s=s.replace('INDEPENDENT CLASP006 PASS','INDEPENDENT CLASP007 PASS')
compile(s,str(H/'verify.py'),'exec');(H/'verify.py').write_text(s)
(H/'gate-adaptation.diff').write_text(''.join(difflib.unified_diff(base.read_text().splitlines(True),s.splitlines(True),fromfile='ROOT_ACCEPTED009/verify.py',tofile='resume-010/verify.py')))
print('Adapted gate: four frozen whole targets, four ROOT_ACCEPTED prefixes, empty own output required.')
