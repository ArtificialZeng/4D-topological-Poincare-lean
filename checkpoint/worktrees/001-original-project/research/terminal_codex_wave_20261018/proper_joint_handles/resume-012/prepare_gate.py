from pathlib import Path
import json,hashlib,re,datetime
R=Path(__file__).resolve().parent;W=R.parent
names=['RegularSublevelTransport','OrderedCriticalValues','ActualRegularGaps','IteratedAttachmentStages','OrderedSlabAttachment','ActualOrderedSlabAttachments']
def save(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save(R/'source-order.json',names);save(R/'reference-order.json',[])
a=(W/'resume-011/NativeFiniteAttachmentAxiomAudit.lean').read_text().replace('import ActualNativeFiniteAttachments','import ActualOrderedSlabAttachments')
a=re.sub(r'let targets : Array Name := #\[.*\]', 'let targets : Array Name := #['+', '.join('`'+n for n in names)+']',a)
(R/'NativeOrderedSlabAxiomAudit.lean').write_text(a)
a=(W/'resume-011/NativeFiniteAttachmentAuditCheck.lean').read_text().replace('NativeFiniteAttachmentAxiomAudit','NativeOrderedSlabAxiomAudit');(R/'NativeOrderedSlabAuditCheck.lean').write_text(a)
for src,dst in [('verify011.py','verify012.py'),('verify_auxiliary.py','verify_auxiliary.py'),('verify_frozen_pairs.py','verify_frozen_pairs.py')]:
 s=(W/'resume-011'/src).read_text()
 s=s.replace('resume-011','resume-012').replace('resume-010','resume-011').replace('resume-018','resume-019').replace('nonauthor010','nonauthor011').replace('ROOT_ACCEPTED010','ROOT_ACCEPTED011').replace('nonauthor018','nonauthor019').replace('peer018','peer019').replace('peer010','peer011').replace('frozen010','frozen011').replace('Frozen010','Frozen011').replace('FROZEN010','FROZEN011').replace('resume010','resume011').replace('through010','through011').replace('verify011.py','verify012.py').replace('range(3,11)','range(3,12)')
 s=s.replace('NativeFiniteAttachmentAxiomAudit','NativeOrderedSlabAxiomAudit').replace('NativeFiniteAttachmentAuditCheck','NativeOrderedSlabAuditCheck')
 s=s.replace("['NativeClusterAxiomAudit','NativeClusterAuditCheck']","['NativeFiniteAttachmentAxiomAudit','NativeFiniteAttachmentAuditCheck']")
 if src=='verify011.py':
  s=s.replace('finite_original_lower_handle_sigma_adjunction_to_aggregate_rounding_constructed=True,complete_shared_value_interior_cluster_handle_crossing_proved=True,','finite_ordered_iterated_attachment_constructed=True,whole_original_lower_to_entire_original_upper=True,')
  s=s.replace('actual_simultaneous_lower_full_cell_seam_continuity_bijectivity_and_protected_preimages=True,','actual_transported_full_face_maps_and_recursive_quotient=True,')
  s=s.replace('arbitrary_multivalue_band_composition_proved=False','arbitrary_multivalue_band_composition_proved=True')
 (R/dst).write_text(s)
old=(W/'resume-011/ActualNativeFiniteAttachments.lean').read_text();new=(R/'ActualOrderedSlabAttachments.lean').read_text()
def sig(s,n):return s[s.index('theorem '+n):s.index(' := by\n  obtain ⟨U',s.index('theorem '+n))]
o=sig(old,'exists_actual_joint_handles_and_finite_cluster_attachments');n=sig(new,'exists_actual_joint_handles_and_ordered_slab_attachments')
n=n.replace('exists_actual_joint_handles_and_ordered_slab_attachments','exists_actual_joint_handles_and_finite_cluster_attachments').replace('HasJointFiniteClusterAttachments U g f₀ f₁ ℓ ∧\n                    HasOrderedInteriorSlabAttachments U g f₀ f₁)','HasJointFiniteClusterAttachments U g f₀ f₁ ℓ)')
assert n==o
save(R/'supplier-signature-comparison.json',dict(exact_original_signature_after_removing_only_new_conjunct=True,old_source=str(W/'resume-011/ActualNativeFiniteAttachments.lean'),old_sha256=sha(W/'resume-011/ActualNativeFiniteAttachments.lean'),new_source=str(R/'ActualOrderedSlabAttachments.lean'),new_sha256=sha(R/'ActualOrderedSlabAttachments.lean'),change='Rename theorem; append only HasOrderedInteriorSlabAttachments U g f₀ f₁ as final conjunct. Original h,p,c,hc/all witnesses/controls verbatim.',new_bounded_premises='Original g regular at selected endpoints and original f₀/f₁ regular throughout selected closed slab, inside new property only.'))
refs=[W/'resume-011'/n for n in ['HANDOFF.md','GAP.md','ActualNativeFiniteAttachments.lean','ClusterFiniteAdjunction.lean','ClusterAdjunctionGeometry.lean','ClusterEntireUpperAttachment.lean','FiniteDisjointAdjunction.lean']]+[W/'resume-010'/n for n in ['ActualNativeClusterComparisons.lean','ActualClusterScales.lean','NativeClusterSuspension.lean','ClusterCompleteFlow.lean']]+[W/'JointHandleSeparation.lean']
save(R/'inspected-reference-sha256.json',{str(p):sha(p) for p in refs})
p=R/'progress.json';d=json.loads(p.read_text());d.update(milestone='Actual finite recursion and arbitrary original regular-endpoint slab all-witness consumer compile. Explicit original full-face, seam and stage point formulas under final development check.',next='Fresh whole-source gate, all-owned native axiom/safety audit, exact peer019 provenance and immutable input recheck, final freeze',updated_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save(p,d)
print('prepared eight-source gate; exact old supplier signature plus one conjunct verified')
