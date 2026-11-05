#!/usr/bin/env python3
"""Prepare exact current task binding config only; no compiler/Git/network."""
import hashlib,json,pathlib
r=pathlib.Path(__file__).resolve().parent.parent
b=r.parent
h=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
e=json.loads((r/'environment/environment.json').read_text())
oldcfg=json.loads((b/'actual_original_colevel_boundary_matrix/environment/verification_config.json').read_text())
mods=['OriginalSignedMatrixTarget','OriginalSignedMatrixLiteral','OriginalSignedMatrixExpansion','OriginalSignedPhysicalTarget','OriginalSignedPhysicalRows','OriginalSignedPhysicalCore','OriginalSignedPhysicalLiteral','OriginalSignedMatrixFamily','OriginalSignedMatrixRows','OriginalSignedMatrixCore','OriginalSignedMatrixMain','AuditOriginalSignedMatrix']
raws=json.loads((r/'environment/RAW_RECEIPTS_VERIFIED.json').read_text())
pins={x['module']:x['source_sha256'] for x in raws['raws']}
for m,v in pins.items():assert h(r/'source'/(m+'.lean'))==v
cfg={
'task':'CX-ORIGINAL-COHERENT-SIGNED-MATRIX-20261105',
'gate':'AuditOriginalSignedMatrix','owned':mods,
'current_source_sha256':{m:h(r/'source'/(m+'.lean')) for m in mods},
'raw_source_sha256':pins,
'raw_freeze_commit_root_reported':'565b9758ce5620b82ac3986fd841bd82b2c93573',
'raw_freeze_ACK':'Root delivered explicit four-source raw/completeExpansion freeze; source/snapshot/log/object/receipt/ZERO/std3 checked. Supplier authorized after this ACK.',
'parent_environment_sha256':e['immediate_parent_environment_sha256'],
'parent_verification':str(b/'actual_original_matrix_forward_zero/VERIFICATION.json'),
'parent_verification_sha256':h(b/'actual_original_matrix_forward_zero/VERIFICATION.json'),
'fixed_gen_verification':str(b/'actual_native_coherent_fixed_gen/VERIFICATION.json'),
'fixed_gen_verification_sha256':h(b/'actual_native_coherent_fixed_gen/VERIFICATION.json'),
'environment_sha256':h(r/'environment/environment.json'),
'exact_after_parent_supplements':e['exact_after_parent_supplements'],
'allowed_attempt_environment_sha256':[e['explicit_transitive_provider_authorization']['entire_previous_prefix_sha256'],h(r/'environment/environment.json')],
'old_target':str(b/'actual_original_matrix_forward_zero/source/OriginalMatrixForwardZeroTarget.lean'),
'old_target_sha256':h(b/'actual_original_matrix_forward_zero/source/OriginalMatrixForwardZeroTarget.lean'),
'published_provider_commits':{},
'boundary_marker':'SAME_ORIGINAL_REALIZATION_ENTIRE_OLD_MATRIX_NATIVE_RADIAL_ZERO_TUPLE_SAME_R2_RT_SHARED_ALPHA_B_ORIENTATION_ROW_COLUMN_SIGNS_BEFORE_ALL_PAIRS_NORMALS_TRUE_FORWARD_NATIVE_DEGREES_NO_VANISHING_OR_INVERTIBILITY_OR_FULL_THEOREM',
'scope_boundary':'Entire SAME original realization/stages/matrix/read/native/radial/zero-iff tuple plus actual coherent separated row/column signs multiplying TRUE forward original native degrees for ALL original normalparameters. No actual count/entry vanishing, identity/unit/invertibility of matrix, prescribed Whitney zero, DET, Casson, cancellation, SAME-W or full theorem.'
}
for k in ['mathlib_source','differential_geometry_source','inherited_overlay_map','inherited_overlay_map_sha256']:cfg[k]=oldcfg[k]
(r/'environment/verification_config.json').write_text(json.dumps(cfg,indent=2)+'\n')
print('Exact current source/parent/provider/guard/config pins prepared')
