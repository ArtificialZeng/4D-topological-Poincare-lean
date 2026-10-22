from pathlib import Path
r=Path(__file__).resolve().parent.parent
base=Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_prescribed_normal_thickening/source/AuditPrescribedThickeningCP1.lean').read_text()
base=base[:base.index('  for (n,c) in #[')]
prefix='Poincare4D.ActualIntegerSignedCrossing.'
cpmodules=['IntegerSignedCrossingTarget','NativeNormalJet','NativeAddedFirstJet','SignedDeterminantAlgebra','AuditNativeSignedCP1']
edges=[
('native_added_first_jet',prefix+'room_normal_jet'),
('native_added_first_jet','Poincare4D.ActualIntegerGlobalInsertion.multi_plateau_derivative'),
('native_added_first_jet','Poincare4D.ActualIntegerPostInsertionLedger.integer_scaled_normal_derivative'),
('native_added_first_jet','Poincare4D.ActualIntegerFrequencyTwistPatch.multi_crossing_derivative'),
('source_derivative_coordinates','Poincare4D.ActualSourceOrientation.actualSourceOrientationTarget_holds')]
for full in [False,True]:
 name='AuditNativeSigned' if full else 'AuditNativeSignedCP1'
 modules=cpmodules+(['NativeSignedCrossingCore','NativeSignedLedgerFinal','NativeSignedConsumers','AuditNativeSigned'] if full else [])
 s=base.replace('import PrescribedThickeningConsumer','import NativeSignedConsumers\nimport AuditNativeSignedCP1' if full else 'import NativeAddedFirstJet\nimport SignedDeterminantAlgebra')
 s=s.replace('AuditPrescribedThickeningCP1',name)
 a=s.index('  let owned : Array Name := #[');b=s.index('\n',a);s=s[:a]+'  let owned : Array Name := #['+', '.join('`'+m for m in modules)+']'+s[b:]
 s=s.replace('if count==0 && m != `'+name+' then', 'if count==0 && m != `'+name+(' && m != `AuditNativeSignedCP1' if full else '')+' then')
 es=edges+([
 ('native_added_det',prefix+'source_normal_det'),
 ('native_added_det',prefix+'native_added_first_jet'),
 ('nativeSignedIntegerSheetCrossingTarget_holds','Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds'),
 ('nativeSignedIntegerSheetCrossingTarget_holds',prefix+'native_added_sign'),
 ('nativeSignedIntegerLedgerTarget_holds',prefix+'native_added_sign'),
 ('zero_frequency_added_ledger_empty','Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_zero'),
 ('exact_raw_native_signed_integer_sheet_crossings',prefix+'nativeSignedIntegerSheetCrossingTarget_holds'),
 ('exact_raw_native_signed_integer_ledger',prefix+'nativeSignedIntegerLedgerTarget_holds')] if full else [])
 s+='  for (n,c) in #[\n'+',\n'.join('    (`'+prefix+n+',`'+c+')' for n,c in es)+'''] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual proof body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualSourceOrientation.actualSourceOrientationTarget_holds,`SourceOrientationCore),
    (`Poincare4D.ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds,`IntegerNativeCrossings),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_crossing_derivative,`FrequencyIncidence)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  liftIO <| IO.println s!"COUNT\\t{total}"
'''
 s+='  liftIO <| IO.println "'+('BOTH_UNCHANGED_NATIVE_SIGNED_INTEGER_CROSSING_LEDGER_TARGETS_EXPANDED_ORIGINAL_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS' if full else 'ACTUAL_NATIVE_FULL_NORMAL_JET_AND_POSITIVE_SOURCE_ORIENTATION_ALL_OWNED_STD3_SAFETY_PASS')+'"\n'
 (r/'source'/(name+'.lean')).write_text(s)
