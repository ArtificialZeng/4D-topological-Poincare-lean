from pathlib import Path
import json,hashlib,datetime
OUT=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/review_unit_relative_integer_repair_20261101')
ROOT=OUT.parent/'actual_unit_cap_relative_integer_change'
PIN='eefcdf3cba17c5ec1fb0a6cf8f3ef6b27c3d03a5';RAW='63cb5b8152f8aeb18e1f47f1ed62dd8a9ed9a4a5'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
claims=json.loads((OUT/'SEMANTIC_CLAIMS.json').read_text())
claims['status']='PASS_WITH_SCOPE';claims['final_root_proof_commit']=PIN
(OUT/'SEMANTIC_CLAIMS.json').write_text(json.dumps(claims,indent=2,ensure_ascii=False)+'\n')
files=['FINAL_BINDINGS.json','FIXED_DEPENDENCY_BINDINGS.json','SELECTED_PREREQUISITE_BINDINGS.json','SELECTED_INHERITED_BINDINGS.json','ROOT_PROOF_GIT_BINDINGS.json']
artifacts={fn:json.loads((OUT/fn).read_text()) for fn in files}
assert all(x['all_pass'] for x in artifacts.values())
review={
 'status':'PASS_WITH_SCOPE','task':'CX-REVIEW-UNIT-RELATIVE-INTEGER-REPAIR-20261101',
 'reviewed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer_independence':'Fresh reviewer; did not author mathematical packets; no mathematical edits, Lean builds, subagents, commits, pushes, account or security changes.',
 'exclusive_writable_scope':str(OUT),'root_proof_commit':PIN,'raw_freeze_commit':RAW,
 'blocking_defects':[],
 'accepted_claims':['same actual family global winding change = old winding - s*m','same actual framing-data integer value change = old actual value - s*m','all integer values attainable in the same fixed-scale family','m = s*Dold.winding.value gives actual new integer zero','HasNonzeroExtension of the literal same chart-first-column F.Sec.sigma at that frequency','primitive producer internally supplies F from the explicit old-cap/collar/room/normal-data feeds'],
 'remaining_explicit_inputs':['old smooth cap and immersion','old cap interior and U interior','same genuine PolarRoom E','positive caller and collar width','actual old collar equality and source membership','literal old marked frame M','actual old integer framing data Dold for M.sigma'],
 'not_established':['original T-only factory application','independent geometric Whitney sheet/corner prescription equals this marked chart first-column section','full newcap self-intersection/mixed-intersection/avoidance/plumbing ledger','Whitney move or actual handle cancellation','DET','infinite Casson construction','original full theorem'],
 'verification':artifacts['FINAL_BINDINGS.json']['gate_summary'],
 'final_successful_modules':8,'fixed_prerequisite_packets':7,'fixed_prerequisite_final_modules_bound':63,'selected_earlier_prerequisite_modules_bound':9,'selected_inherited_definition_modules_bound':6,'tracked_root_packet_files_bound':49,
 'actual_resolved_source_object_receipt_providers':30,
 'historical_root_attempts':artifacts['FINAL_BINDINGS.json']['attempt_summary'],
 'semantic_claim_map':str(OUT/'SEMANTIC_CLAIMS.json'),
 'evidence':str(OUT/'EVIDENCE.json'),
 'limitations':'Existing inherited compatibility objects and aliases remain the recorded trust/reproducibility boundary. This review checked selected current source/object/receipt/Git bindings and the actual type-and-value closure gate; it did not rebuild or re-hash the entire inherited library. Old review36 was not repeated. New torus angular and gclear/mixed producers are outside this review.'
}
evidence={
 'status':'PASS_WITH_SCOPE','root_proof_commit':PIN,'raw_freeze_commit':RAW,
 'task_file':'/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-REVIEW-UNIT-RELATIVE-INTEGER-REPAIR-20261101/TASK.md',
 'root_verification':{'path':str(ROOT/'VERIFICATION.json'),'sha256':sha(ROOT/'VERIFICATION.json')},
 'root_gate_receipt':{'path':str(ROOT/'build/AuditUnitRelativeInteger-001.json'),'sha256':sha(ROOT/'build/AuditUnitRelativeInteger-001.json')},
 'root_gate_log':{'path':str(ROOT/'build/AuditUnitRelativeInteger-001.log'),'sha256':sha(ROOT/'build/AuditUnitRelativeInteger-001.log')},
 'semantic_claim_map':{'path':str(OUT/'SEMANTIC_CLAIMS.json'),'sha256':sha(OUT/'SEMANTIC_CLAIMS.json'),'claims':claims['claims']},
 'binding_evidence':[{'path':str(OUT/fn),'sha256':sha(OUT/fn),'all_pass':artifacts[fn]['all_pass']} for fn in files],
 'exact_source_type_value_closure_gate':{'source':str(ROOT/'source/AuditUnitRelativeInteger.lean'),'source_sha256':sha(ROOT/'source/AuditUnitRelativeInteger.lean'),'owned_std3_and_safety_lines':'14-38','raw_and_expanded_literal_lines':'39-57','actual_type_and_value_closure_lines':'58-103','counts':artifacts['FINAL_BINDINGS.json']['gate_summary']},
 'reproducibility_scripts':[str(OUT/'verify_fixed_bindings.py'),str(OUT/'verify_final_bindings.py')],
 'scope_and_limits':review['not_established'],'blocking_defects':[]
}
(OUT/'REVIEW.json').write_text(json.dumps(review,indent=2,ensure_ascii=False)+'\n')
(OUT/'EVIDENCE.json').write_text(json.dumps(evidence,indent=2,ensure_ascii=False)+'\n')
report=f'''# Independent semantic review: actual unit-cap relative integer repair

**PASS_WITH_SCOPE. No blocking defect found in the fixed, scoped claim.**

Reviewed root proof: `{PIN}`. Frozen raw target: `{RAW}`. All 49 tracked packet files at the fixed proof commit match current bytes. The eight final module sources, successful receipts, snapshots and logs match the fixed Git version; current objects match those receipts and are the first resolved objects in the recorded environment. This is independent semantic acceptance of this milestone, distinct from source integration.

The accepted statement is

`new actual value(m) = Dold.winding.value - F.common.s * m`,

with the same actual family, actual `s ∈ {{1,-1}}`, every integer value attained, and actual zero at `m = F.common.s * Dold.winding.value`. At that frequency the proof yields `HasNonzeroExtension` of the **literal same** `(F.Sec m).sigma`. This means a continuous, everywhere nonzero normal-quotient section on the disk agreeing exactly with the prescribed boundary section. The proof does not assume the old obstruction is zero.

The chosen-family result retains the caller's `M`, `Dold`, and `F`. The primitive producer constructs `F` internally from the old cap and the explicit room, collar, source-membership, interior and normal-data inputs. The old marked frame and old integer framing data remain inputs. No claim that the original T-only application already supplies them is accepted here.

## Semantic findings

1. **Actual objects and denominator.** The index construction, ratio construction and relative comparison consume the same `F.L`, `F.Sec`, `F.Match`, and selected `J.R`. The old denominator is not a model-assigned nonzero value: it is the genuine old global coordinate of the quotient class of the actual old chart derivative of `e1`, over the entire real rectangle. Its nonzero proof differentiates the real baseline equality on open `L.V`, uses the genuine invertible source derivative and actual chart jet, then excludes `e1` from the baseline tangent range.

2. **Native-to-global topology and physical bottom.** The new reading is the actual quotient class of `R.A(e1)` evaluated by the existing `Mat.integer.diskCoordinates`. The transition is `R.Q.symm` followed by that actual real-linear trivialization; joint continuity uses the existing coinduced `NormalTotal`, not only fibrewise equalities. Both new and old bottom traces are identified with the literal chart first column by explicitly cancelling positive physical epsilon. Rectangle-bottom compatibility holds for every actual bottom supplier, so it applies to `F.Bot`.

3. **Unchanged sides and genuine transport.** Left, right and top sides lie outside the changed patch and have the actual old germ. Coordinate equality uses `Mat.unchanged_matching` and `tangentTransport` indexed by a real old/new ambient-point equality. The outside-circle comparison and common-left-anchor comparison also use genuine transport composition. No equality of constant native model fibre types is substituted for an unproved equality of ambient base points.

4. **Real/complex frontier and denominator contraction.** `scalarFront` explicitly carries the complex rectangle frontier to the real product frontier using `Complex.equivRealProdCLM.toHomeomorph` and `preimage_frontier`. The boundary-base equality is proved before identifying the quotient loop. The actual Punctured-valued old denominator contracts through the real convex rectangle, giving boundary winding zero without a favourable old integer hypothesis.

5. **Positive whole circle, wrap and excision sign.** The true bottom starts at `theta0 * exp(-epsilon/2)`. The whole-circle parameter advances positively by `2*pi*t` from that start. Early bottom coverage and late exclusion are proved using the genuine angular clock, source-chart injection and `Circle.exp` injectivity on `(0,2*pi]`; `t=1` wraps to START. The unit-circle quotient and positive rectangle bottom have the same argument displacement, hence **PLUS** excision. The old lens minus convention is not imported.

6. **Native minus sign and one common orientation.** The native whole-boundary model has winding `-m`; the actual moving invertible transition changes it to `-s*m`. The rectangle corner is the real LEFT bottom anchor. Equality of the full left matrices for all frequencies is proved through unchanged old coordinates at the same physical source and point. One `E/D/b/epsilon` is chosen before all `m`; `s` is the actual orientation of the fixed `m=0` left matrix. Negative orientation remains available.

7. **Actual integer and exact extension.** Real-argument lift independence proves `IntegerLoopData.value = integerWinding` for the actual old and new loops. The final algebra treats both sign cases and chooses `m=s*old actual value`. The final extension is then obtained from that same new data's actual `extension_iff`, whose type is tied to that exact `F.Sec.sigma`. There is no replacement section or hidden zero-success input.

Each finding has precise source-line references in [SEMANTIC_CLAIMS.json]({OUT}/SEMANTIC_CLAIMS.json), also embedded in [EVIDENCE.json]({OUT}/EVIDENCE.json).

## Source, object, receipt and Git evidence

- Eight final modules: ZERO warnings, successful source-bound receipts, exact snapshots, current objects, first-object resolution and stable exact environment. Source scan found no `sorry`, `admit`, new axiom, unsafe/partial declaration or implementation substitution in those mathematical sources.
- The fixed audit source was read. It checks every owned declaration, including generated/private declarations, against the three standard axioms and rejects owned axioms/unsafe/partial/implementation replacements. It checks the two frozen raw types exactly, their two expanded literal consumers definitionally, and follows **both types and values** of the actual producer/literal closure. It checks actual supplier reachability rather than import or name existence alone.
- Actual audit: **ALL40 / private0 / generated7 / closure55069 / 24 suppliers / 2 exact raws / 2 literal consumers / std3**. The inherited closure is checked for unsafe constants; no fresh whole-library rebuild or complete fresh inherited-source certification is claimed.
- Thirty actual resolved provider source/object/successful-receipt/current-Git bindings pass. All 63 final module bindings in the seven exact fixed prerequisite packets pass. Nine selected earlier section/matching/uniform/bottom modules and six directly read inherited definitions/lemmas are additionally bound to their actual source/object/receipt/Git records. These counts overlap and are not a new count of independent theorem modules.
- All 10 root attempts remain recorded, including two ordinary failed `UnitRelativeWinding` attempts. Their snapshots/logs/receipts are preserved and bound. There were zero guard hits. No prior failure, historical warning limit, old checkpoint, or WIP was removed.

The complete per-file checks are in [FINAL_BINDINGS.json]({OUT}/FINAL_BINDINGS.json), [FIXED_DEPENDENCY_BINDINGS.json]({OUT}/FIXED_DEPENDENCY_BINDINGS.json), [SELECTED_PREREQUISITE_BINDINGS.json]({OUT}/SELECTED_PREREQUISITE_BINDINGS.json), [SELECTED_INHERITED_BINDINGS.json]({OUT}/SELECTED_INHERITED_BINDINGS.json), and [ROOT_PROOF_GIT_BINDINGS.json]({OUT}/ROOT_PROOF_GIT_BINDINGS.json).

## Accepted boundary

This is chart-prescribed first-section integer repair. It does **not** prove that this first-column section equals an independently prescribed geometric Whitney sheet/corner section; does not produce the full newcap self/mixed/avoidance/plumbing ledger; and does not establish a Whitney move, actual handle cancellation, DET, infinite Casson, or the original theorem. The inherited compatibility objects and explicit aliases remain the recorded reproducibility boundary. The old review36 was not repeated. The new torus angular and gclear/mixed producers were not added to this review's scope.

The reviewer did not author or edit mathematical packets, build Lean modules, spawn agents, commit, push, or alter accounts/security. All reviewer writes are confined to `{OUT}`. Root may host these review files separately; this report itself contains no new theorem or expanded proof claim.
'''
(OUT/'REPORT.md').write_text(report)
print(json.dumps({'status':review['status'],'root_proof_commit':PIN,'blocking_defects':0,'report':str(OUT/'REPORT.md'),'review':str(OUT/'REVIEW.json'),'evidence':str(OUT/'EVIDENCE.json')},indent=2))
