from pathlib import Path
import json,shutil,hashlib,datetime
b=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex');s=b/'actual_original_protected_field_euler';old=b/'actual_original_global_push_off';parent=b/'actual_same_g_protected_normal_field'
env=json.loads((parent/'environment/environment.json').read_text()); inherited=env['LEAN_PATH'].split(':');new=[str(s/'objects')]
for d in [str(old/'objects'),str(b/'actual_original_incoming_orientation_assembly/objects')]:
 if d in inherited: continue
 for p in Path(d).glob('*.olean'):
  hits=[Path(x)/p.name for x in inherited if (Path(x)/p.name).exists()]
  if hits: raise SystemExit(f'new provider shadow {p.name}: {hits[0]}')
 new.append(d)
env['LEAN_PATH']=':'.join(new+inherited);env['task_id']='CX-ORIGINAL-PROTECTED-FIELD-EULER-20261101';env['purpose']='ENTIRE immediate old original ledger plus actual same-G protected regular field/Euler and whole-field SAME U';env['parent_environment']=str(parent/'environment/environment.json');env['new_nonshadowing_providers']=new
(s/'environment/environment.json').write_text(json.dumps(env,indent=2)+'\n');shutil.copyfile(parent/'environment/environment.json',s/'environment/parent_environment.json')
text=(old/'source/OriginalGlobalPushOffTarget.lean').read_text()
text=text.replace('import OriginalRoundMarkerConsumer\nimport SameGGlobalPushOffTarget','import OriginalGlobalPushOffConsumer\nimport SameGProtectedFieldTarget')
text=text.replace('Poincare4D.ActualOriginalGlobalPushOff','Poincare4D.ActualOriginalProtectedFieldEuler')
text=text.replace('NormalizedRealizedWithGlobalPushOff','NormalizedRealizedWithProtectedFieldEuler').replace('OriginalGlobalPushOffReady','OriginalProtectedFieldEulerReady').replace('originalGlobalPushOff','originalProtectedFieldEuler')
text=text.replace('open ActualSameGGlobalPushOff ActualRoundMarkerPullback','open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar\nopen ActualSameGGlobalPushOff ActualRoundMarkerPullback')
needle="        ∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U)"
append='''        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
        ∀ (S : MarkedBoundarySolidTorus cap c β a)
          (R : MarkedBoundaryRefinement cap g C c β a S)
          (Dov : SameGMarkedOverlap cap g C P G' c β a S R U)
          (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
          (D : NormalizedMarkedComparison cap P G' c β M),
          ∃ L : SameGProtectedNormalFieldData Dov B M D E,
            ∀ u ∈ disk, G'.H (u,L.h u) ∈ U)'''
assert text.count(needle)==1;text=text.replace(needle,append)
text=text.replace('ActualOriginalRoundMarkerPullback.OriginalRoundMarkerPullbackReady','ActualOriginalGlobalPushOff.OriginalGlobalPushOffReady').replace('ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget','ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget')
(s/'source/OriginalProtectedFieldTarget.lean').write_text(text)
orig=(old/'source/OriginalGlobalPushOffTarget.lean').read_text()
ob=orig[orig.index('def NormalizedRealizedWithGlobalPushOff'):orig.index('\n/-- ENTIRE same-original ledger')]
nb=text[text.index('def NormalizedRealizedWithProtectedFieldEuler'):text.index('\n/-- ENTIRE same-original ledger')]
assert nb.replace('NormalizedRealizedWithProtectedFieldEuler','NormalizedRealizedWithGlobalPushOff').replace(append,needle)==ob
or_=orig[orig.index('def OriginalGlobalPushOffReady'):orig.index('\n/-- Exact original-only upgrade')]
nr=text[text.index('def OriginalProtectedFieldEulerReady'):text.index('\n/-- Exact original-only upgrade')]
assert nr.replace('OriginalProtectedFieldEulerReady','OriginalGlobalPushOffReady').replace('NormalizedRealizedWithProtectedFieldEuler','NormalizedRealizedWithGlobalPushOff')==or_
(s/'environment/OLD_BODY_BYTES.json').write_text(json.dumps({'normalized_bytes':len(ob.encode()),'ready_bytes':len(or_.encode()),'normalized_sha256':hashlib.sha256(ob.encode()).hexdigest(),'ready_sha256':hashlib.sha256(or_.encode()).hexdigest(),'byte_exact_modulo_only_predicate_token_and_append':True,'old_source':str(old/'source/OriginalGlobalPushOffTarget.lean'),'actual_provider_commit':'2d2a2b17fc43499b8e575fff2ebd27127f017ab4'},indent=2)+'\n')
(s/'STATUS.json').write_text(json.dumps({'task':'CX-ORIGINAL-PROTECTED-FIELD-EULER-20261101','status':'RAW_COMPILING','writer':'/root/marked_frontier_spec_20261031','at':datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2)+'\n')
print('raw source prepared; old normalized',len(ob.encode()),'old Ready',len(or_.encode()),'byte checks PASS; new provider modules unique')
