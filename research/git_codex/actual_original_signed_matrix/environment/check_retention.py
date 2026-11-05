#!/usr/bin/env python3
"""Exact inverse check of the new raw's retained original mathematical blocks."""
import hashlib, json, pathlib
s=pathlib.Path(__file__).resolve().parent.parent
b=s.parent
oldpath=b/'actual_original_matrix_forward_zero/source/OriginalMatrixForwardZeroTarget.lean'
old=oldpath.read_text()
assert hashlib.sha256(oldpath.read_bytes()).hexdigest()=='cdfa34b21bf4662b9627b0a1bf49edc22e68fd8c1bd2be7a35ec89b9b31c3afc'
new=(s/'source/OriginalSignedMatrixTarget.lean').read_text()
literal=(s/'source/OriginalSignedMatrixLiteral.lean').read_text()
def block(x,start,end): return x[x.index(start):x.index(end)].strip()
def sha(x): return hashlib.sha256(x.encode()).hexdigest()
rows=block(new,'def uniformSignedMatrixRowsProperty','/-- ORIGINAL realization-only target')
cut=rows.rindex(') ∧\n    let _ : IsManifold')
r=rows[:cut]
k=r.index('∃Rt :'); pos=r.index('(∀p₂ :',k)
r=(r[:pos]+r[pos+1:]).replace('def uniformSignedMatrixRowsProperty','def uniformMatrixForwardZeroRowsProperty').rstrip()
o=block(old,'def uniformMatrixForwardZeroRowsProperty','def originalMatrixForwardZeroTarget')
assert r==o,'retained whole rows mismatch'
lit=block(literal,'def originalSignedMatrixLiteral','#print axioms originalSignedMatrixLiteral')
cut=lit.rindex(') ∧\n    let _ : IsManifold')
r2=lit[:cut]+')'
k=r2.index('∃Rt :');pos=r2.index('(∀p₂ :',k)
r2=(r2[:pos]+r2[pos+1:]).replace('def originalSignedMatrixLiteral','def originalMatrixForwardZeroLiteral').rstrip()
o2=block(old,'def originalMatrixForwardZeroLiteral','theorem originalMatrixForwardZero_full_expansion')
assert r2==o2,'retained full native/count inline literal mismatch'
outer=block(new,'def originalSignedMatrixTarget','#print axioms nativeEntrySignedProperty').replace('originalSignedMatrixTarget','originalMatrixForwardZeroTarget').replace('uniformSignedMatrixRowsProperty','uniformMatrixForwardZeroRowsProperty')
o3=block(old,'def originalMatrixForwardZeroTarget','/-- Complete retained native')
assert outer==o3,'retained original-only outer mismatch'
result=dict(status='PASS_EXACT_TRIMMED_BLOCK_BYTES',old_target=str(oldpath),old_target_sha256=hashlib.sha256(oldpath.read_bytes()).hexdigest(),checks={name:dict(original_sha256=sha(a),recovered_sha256=sha(c)) for name,a,c in [('entire_old_rows',o,r),('full_native_count_inline_literal',o2,r2),('original_only_outer',o3,outer)]},current_sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (s/'source').glob('*.lean')})
(s/'environment/RETENTION_VERIFIED.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS: exact old rows, original outer, and full native/count literal retained')
