"""Freeze the bounded NONAUTHOR source-reparameterization review in resume-005."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

R = Path(__file__).resolve().parent
ROOT = R.parents[3]
A = ROOT / 'research/parallel_codex/source_reparametrization_from_image'
P = ROOT / 'research/parallel_codex/lashof_handle_contract_independent'
E = R / 'evidence'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p): return json.loads(p.read_text())
def save(p,d): p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def link(label,p,line): return f'[{label}]({p}:{line})'


def main():
    v=read(E/'native-verification.json')
    mv=read(E/'math-loader-verification.json')
    m=read(R/'MATHEMATICAL_REVIEW.json')
    assert v['status']=='NATIVE_PASS_PENDING_SEMANTIC_REPORT'
    assert m['status']=='PASS_BOUNDED_MATHEMATICAL_REVIEW'
    assert all(c['result']=='PASS' for c in m['claims'])
    assert mv['status']=='PASS' and mv['actual_mathematical_loader_count']==v['mathematical_header_count']==5175
    assert v['all_owned_declarations']==9 and v['public_declarations']==5
    assert not v['unproved_lashof_inputs_reachable']
    sources=read(E/'source-resolution.json')
    ledger=[]
    intervals=[('SourceReparametrization',[(1,156)],'Complete target body: all five public declarations and auxiliary proofs'),
        ('LashofHandleContract',[(1,268)],'Complete accepted contract; actual adapter :77-122 and unproved Prop definitions :206 and :223 checked'),
        ('Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding',[(1,151)],'Complete critical native parametric-openness proof and actual open-domain producer'),
        ('DifferentialGeometry.Topology.InvarianceOfDomainManifold',[(1,130)],'Critical finite-dimensional same-rank theorem implementation :19-45 and comparison with separate manifold APIs'),
        ('Mathlib.Topology.Homeomorph.Lemmas',[(154,183),(408,421)],'setCongr and actual embedding-to-range homeomorphism implementation'),
        ('Mathlib.Topology.Homeomorph.Defs',[(436,460)],'Actual inducing-equiv homeomorphism and inverse continuity'),
        ('Mathlib.Topology.Compactness.Compact',[(726,764)],'Real generalized_tube_lemma and hypotheses/implementation'),
        ('Mathlib.Topology.IsLocalHomeomorph',[(239,266)],'Actual local-homeomorphism plus injection to open embedding')]
    for n,rs,scope in intervals:
        p=Path(sources[n]['source'])
        assert sha(p)==sources[n]['sha256']
        ledger.append(dict(module=n,source=str(p),sha256=sha(p),read_ranges=rs,scope=scope))
    save(E/'manual-source-review.json',ledger)
    obj=R/'objects/SourceReparametrization.olean'
    assert sha(obj)==v['fresh_object_sha256']
    family=read(E/'fresh-object-artifacts.json')
    for p,h in family.items(): assert sha(Path(p))==h and Path(p).is_relative_to(R/'objects')
    save(R/'OBJECT_MANIFEST.json',dict(fresh=dict(SourceReparametrization=dict(
        source=str(A/'SourceReparametrization.lean'),source_sha256=v['source_sha256'],
        object=str(obj),sha256=sha(obj),bytes=obj.stat().st_size,initially_absent=True,
        companions=family,all_owned_declarations=9,public_declarations=5,internal=4,private=0)),
        accepted_lashof_source_sha256='abc8751dd332d9ec9586713d84cd4364f3c7a476952672e42a8ed0e13aa38258',
        accepted_lashof_object=str(P/'evidence/objects/LashofHandleContract.olean'),
        accepted_lashof_object_sha256='575f8cc703d9c363a874157bc03d70b292d4f06902e021b242f08db66060ff44',
        accepted_research_objects=1,native_objects=5896,
        exact_reused_source_object_family_pairs='evidence/cache-provenance.json',
        author_final_census_compared=False,author_native_census_claimed=False))
    s=A/'SourceReparametrization.lean'
    contract=Path(sources['LashofHandleContract']['source'])
    native=Path(sources['Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding']['source'])
    tube=Path(sources['Mathlib.Topology.Compactness.Compact']['source'])
    source_link=lambda label,line:link(label,s,line)
    report=f'''**PASS — bounded NONAUTHOR mathematical review of SourceReparametrization.**

The complete frozen 156-line source and all five declarations were reviewed.
Official Lean 4.35.0 freshly compiled the whole source into an initially absent
independent object with zero diagnostics. All nine owned compiled declarations
(five public and four generated/internal proofs; zero private names) pass native
std3 and safety checks. No mathematical source defect was found. Root acceptance
and canonical integration are separate.

Target: `{s}`. Exact source SHA-256:
`a907516a0917bce7db6c8ba3c68a3ccb4378d7e512f0f9d36e004c8057c56939`.
Reviewer: NONAUTHOR gpt-6.1-sol/max. The author's SOURCE_FREEZE, complete source,
development environment, compile runner and empty development compile log were
read. The accepted Lashof peer's receipt, verification, source and artifact
freezes, actual adapter implementation, and critical native implementations were
checked read-only. The detailed read ranges and hashes are in
`evidence/manual-source-review.json`; declaration assessments are in
`MATHEMATICAL_REVIEW.json`.

1. **Actual total homeomorphism, with both joint continuities.**
   {source_link('familyTotalHomeomorph',15)} uses the actual maps
   `(p,x) ↦ (p,R p x)` and `(p,x) ↦ (p,(R p).symm x)`. The left and right inverse
   laws use that same fiber homeomorphism. `hR` and `hRi` are the two required
   joint evaluation continuities, and taking their product with the first
   projection proves continuity of the two total maps. The theorem does not
   replace joint continuity by a family of separately continuous slices or a
   bare map into an unspecified homeomorphism-space topology.

2. **Equal fiber images produce a genuine family of source homeomorphisms.**
   {source_link('exists_source_homeomorph_family',28)} assumes the actual two
   total embeddings `F(p,x)=(p,f(p,x))` and `G(p,x)=(p,g(p,x))`. Its `f` and `g`
   are continuous maps on the total product. The pointwise equality of spatial
   fiber images is used at lines39–48 to prove equality of the parameter-preserving
   total ranges. The chosen total homeomorphism is exactly

   ```text
   H = (embedding of G onto range G)
       followed by the identity between the equal range subspaces
       followed by (embedding of F onto range F)^(-1).
   ```

   Mathlib's actual IsEmbedding.toHomeomorph and Homeomorph.setCongr
   implementations preserve those point values and supply inverse continuity.
   The equation at line51 is `F(H(p,x))=G(p,x)`. Its first component proves H
   preserves p. Applying this to H's inverse proves the inverse also preserves p.
   Thus the restrictions `R p x=(H(p,x)).2` and
   `(R p).symm x=(H.symm(p,x)).2` are inverse fiber homeomorphisms. Both joint
   evaluation continuities are the second projections of the two actual total
   homeomorphisms, as line88 explicitly returns.

   The direction is exactly `f(p,R p x)=g(p,x)`. If `g(p,x)=f(p,x)`, injectivity
   of the original F-total embedding gives `R p x=x` (lines83–87). If this equality
   holds for every x in one fiber, Homeomorph.ext gives `R p=Homeomorph.refl X`
   (lines89–91). These conclusions retain the same R and do not infer total
   embeddings from continuity in the generic X,Y case. Equality of fiber images
   is an explicit input, not a conclusion of this source.

3. **The Euclidean total-embedding premise has an actual accepted producer.**
   {source_link('isOpenEmbedding_total',98)} feeds the SAME actual f to
   {link('RegularFamily.ofInjectiveEuclidean',contract,77)}. I checked its full
   implementation: the real open set is `D=univ×U` in `P×E`; the provisional
   ambient function agrees pointwise with `(p,f(p,x))` there; its continuity
   and fiber injection hold on D; and the actual product/subtype identification
   is an open embedding. The adapter invokes
   {link('native open-domain parametric openness',native,128)}, not either of the
   unproved Lashof propositions. Its proof uses compact spatial ball/sphere
   separation, the actual finite-dimensional invariance-of-domain theorem on E,
   and connected-ball coverage (ParametricOpenEmbedding:16–97). Native
   InvarianceOfDomainManifold:19–45 converts equal finite-dimensional normed
   spatial spaces to Euclidean coordinates. It puts no manifold hypothesis on P.

   The exact scope is arbitrary topological P, open `U` in a finite-dimensional
   real normed vector space E, joint continuity of f, and injectivity on every
   spatial fiber. The total map preserves P, so its injectivity follows from the
   fiber injection; the actual regularity gives an open embedding. No Hausdorff,
   local compactness, metric, manifold or interval-only assumption on P is added.
   This is not an assertion that continuity alone gives openness on arbitrary
   spatial spaces.

   {source_link('exists_euclidean_source_homeomorph_family',108)} applies this
   producer twice and supplies the resulting actual total embeddings to item 2.
   It retains equal fiber images as a premise and returns both joint continuities,
   the correct intertwining equation, pointwise fixing, and whole-fiber identity
   for the same family R.

4. **The common compact neighborhood proves the inverse equation in the right
   direction on every point of N.**
   {source_link('exists_inverse_agreement_neighborhood',126)} is genuinely generic
   in topological P and X. The native public signature confirms that the preceding
   section's Euclidean E/finite-dimensional parameters do not enter this theorem.
   Its C is an actual compact subset of the open subtype U, with all its points
   lying in open V. The actual base map is `f(p₀,x)=x.val` on all U. The actual
   endpoint family g is fixed on V for every parameter. The chosen R and its
   intertwining equation are explicit inputs to this last lemma, and are the
   outputs of items 2/3 when their hypotheses have been supplied.

   The set `f⁻¹(U∩V)` is open in `P×U`; by the base equation it contains
   `{{p₀}}×C`. The actual
   {link('generalized_tube_lemma',tube,746)} applies to the compact singleton
   and compact C without a separation or local compactness assumption on P or X.
   It provides ONE open P₀ containing p₀ and ONE open N in U containing C, with
   `f(P₀×N)⊆U∩V`. This both allows the value `y=f(p,x)` to be regarded as a point
   of the ORIGINAL U and places it in g's actual fixed region.

   For **every** p∈P₀ and **every** x∈N, the proof computes

   ```text
   f(p, R p y) = g(p,y) = y.val = f(p,x),  where y.val=f(p,x).
   ```

   Fiber injectivity of f gives `R p y=x`. Applying that same R's inverse gives
   `((R p).symm x).val=f(p,x)`, exactly the displayed conclusion. It neither
   reverses f/g nor concludes a formula only on C. N is explicitly open in U;
   since U is open in X, its image is also an ambient open spatial neighborhood.
   The lemma constructs the neighborhoods, not the equal-image or fixed-region
   inputs. It needs no additional desired-output certificate for those neighborhoods.

The two unproved definitions in the imported contract,
`LashofHandleContract.CubicalIndexOneHandleInput` and
`LashofHandleContract.TheoremCOpenEuclideanInput`, remain unproved Props. Merely
passing an axiom check on a Prop definition would not discharge it. Here the
five actual public signatures contain neither, and an independent native
fixed-point traversal of types and available definition/theorem/opaque bodies
from ALL nine owned constants finds **53,715** dependency constants with neither
Input name reachable. It does find the actual ofInjectiveEuclidean adapter,
native parametric-openness theorem and generalized_tube_lemma. The exact closure
and traversal method are frozen in `evidence/proof-dependency-closure.json`.
This dependency traversal is not a new blanket axiom/safety certification of
the imported old declarations.

The concrete finite-compact-deformation consumer must still supply actual
fiber-image equality from its separate compact-support injective-homotopy
image-constancy proof, together with its actual endpoint fixed region. Where
those two input maps already agree outside a compact K, item 2 gives R=id there;
where a whole parameter fiber agrees it gives the corresponding parameter
identity. This source itself introduces no K, proves no actual image constancy,
and produces no endpoint fixed region. Terminal parametric014's ambient identity
extension from a supported R is separate work, not an imported prerequisite or
a result certified by this review. The actual local ambient extension and full
Lashof C, B/S2 and Poincare conclusions remain outside this packet.

The independent fresh gate used official Lean4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with executable SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
It compiled the complete frozen source using the real author root for its module
name, with output only at `resume-005/objects/SourceReparametrization.olean`.
The object was initially absent; its SHA-256 is
`c36ff36b06e59b393ab98a24a8b1a132aee7f9310a98d83b41e981d1ca52300f`.
The compile log is empty. No author target/development prefix or object was used
as a fallback, and no imported source/reference library was rebuilt.

The only research prerequisite on LEAN_PATH is the exact ROOT_ACCEPTED
independent Lashof peer at `{P}/evidence/objects`.
Its source SHA-256 is
`abc8751dd332d9ec9586713d84cd4364f3c7a476952672e42a8ed0e13aa38258`;
the selected physical LashofHandleContract object SHA-256 is
`575f8cc703d9c363a874157bc03d70b292d4f06902e021b242f08db66060ff44`.
The root receipt binds verification SHA-256
`91ad8cd50be2264fdbbccfa2b8796867d7feee170008ab2e709408b57c5c39f1`
and freeze SHA-256
`852cb3991fdd5aecd506c44aac2a501dfa4838ffca7f93452feaa4b828017d4b`.
All 31 peer-frozen artifacts were checked. The original native sources and
physical cache families are exact hash matches to that accepted peer's
provenance. All 5,896 native modules in the audit closure are reused read-only;
there are zero additional unaccepted source/object pairs. Presence of build
companions (.ilean.hash/.trace and others where recorded) is not a claim they
were loaded by Lean.

The target source's real recursive headers and a separate unaugmented native
loader both contain **5,175** modules. The command reader explicitly imports Lean
and Lean.Compiler.ImplementedByAttr, adding **723** native modules. Its recursive
headers and actual native header/findOLean set both contain **5,898** modules.
That audit closure consists of the one fresh target, one accepted Lashof object
and 5,896 original native objects. Both loader runs check exact selected paths,
resolved physical objects and hashes. The accepted LashofContractAudit module
is not imported or counted as a new target. The reader is a recorded stdin
command, not an extra mathematical source module.

Native module ownership with `env.setExporting false` censused every owned
public, generated and private-name candidate. The actual result is five public
names plus `familyTotalHomeomorph._proof_1` through `_proof_4`, all internal and
none private. Recursive native collectAxioms permits only `propext`,
`Classical.choice`, `Quot.sound`. Each row passed native rejection of own axiom,
unsafe, partial and implemented_by flags. The JSON/TSV census, full native log
and all five native signatures are preserved. The author's evidence supplies
only a development whole-source compile and source freeze. No author-final
census comparison or author native audit is claimed.

The header parser is mechanically reused read-only from the accepted proper-flow
gate; native census mechanics and cache enumeration follow the accepted Lashof
peer. This is disclosed shared infrastructure, separate from the independent
mathematical review above. One pre-compilation setup stop is preserved under
attempts/setup-001: the older narrow cache-family helper omitted the accepted
peer's .ilean.hash/.trace companions. The final gate uses the peer's exact
broader enumeration and checks all bytes. No author proof was patched, and the
stop occurred before any Lean compilation.

All **65,019** captured source/object-family/tool/config/accepted-receipt and
protected-artifact hashes match before and after the gate. The six captured
author source/development artifacts, all 31 accepted Lashof peer artifacts,
the previous 50-artifact accepted Casson008 review and its root receipt remain
unchanged. The finalization pass repeats the read-only hash comparison after
the supplemental native loader query. `SOURCE_FREEZE.json`,
`OBJECT_MANIFEST.json`, `verification.json`, the complete evidence directory,
`artifact-sha256.json` and `FINAL_REVIEW_FREEZE.json` provide the final record.
Every reviewer write is inside resume-005. No old proof, source, object,
reference, toolchain, config or acceptance receipt was modified.
'''
    (R/'REPORT.md').write_text(report)
    (R/'FREEZE_SCOPE.md').write_text('''Freeze all review-authored files, evidence, the single fresh object,
and the preserved pre-compilation mechanical setup attempt. Exclude the two
self-referential manifests FINAL_REVIEW_FREEZE.json and artifact-sha256.json,
and externally controlled RESUME.md, STEERING.md, process.json,
previous-process.json, events.jsonl, stderr.log, exit.json, FINAL.txt and
root-acceptance.json. An optional finalize.log is runtime progress only; native
logs and final checks under evidence/ are frozen. Root acceptance is separate.
No imported or earlier source/evidence/object/tool/config file is written.
''')
    print('REPORT WRITTEN; FINAL READONLY CHECK',flush=True)
    before=read(E/'hashes-before.json')
    assert before==read(E/'hashes-after.json')
    final={}
    for i,(p,h) in enumerate(sorted(before.items()),1):
        assert sha(Path(p))==h,('readonly drift at finalization',p)
        final[p]=h
        if i%12000==0: print('FINAL HASHES',i,'/',len(before),flush=True)
    save(E/'hashes-final.json',final)
    save(E/'final-readonly-check.json',dict(status='PASS',hashes=len(final),
        before_after_final_equal=True,author_source_and_development_unchanged=True,
        accepted_peer_and_previous_review_unchanged=True,
        recorded_utc=datetime.now(timezone.utc).isoformat()))
    out=dict(v)
    out.update(status='PASS_BOUNDED_NONAUTHOR_SOURCE_REPARAMETRIZATION',
        native_gate_status=v['status'],semantic_review_status=m['status'],
        all_156_source_lines_and_five_declarations_reviewed=True,source_defects=[],
        public_claims={c['declaration']:c['result'] for c in m['claims']},
        actual_mathematical_loader_count=mv['actual_mathematical_loader_count'],
        mathematical_header_loader_exact=True,reader_added_module_count=mv['reader_added_count'],
        before_after_final_hashes_unchanged=True,final_hash_count=len(final),
        native_verification_sha256=sha(E/'native-verification.json'),
        source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),
        object_manifest_sha256=sha(R/'OBJECT_MANIFEST.json'),
        report_sha256=sha(R/'REPORT.md'),mathematical_review_sha256=sha(R/'MATHEMATICAL_REVIEW.json'),
        remaining_input_scope=m['remaining_inputs'],ambient_extension_proved=False,
        S2_proved=False,root_acceptance_status='PENDING_SEPARATE_ROOT_REVIEW',
        mechanically_shared_infrastructure_separate_from_independent_mathematics=True,
        finalization_utc=datetime.now(timezone.utc).isoformat())
    save(R/'verification.json',out)
    exclusions={'FINAL_REVIEW_FREEZE.json','artifact-sha256.json','RESUME.md','STEERING.md',
        'process.json','previous-process.json','events.jsonl','stderr.log','exit.json',
        'FINAL.txt','root-acceptance.json','finalize.log'}
    artifacts={}
    for p in sorted(R.rglob('*')):
        n=p.relative_to(R).as_posix()
        if p.is_file() and n not in exclusions:
            assert not p.is_symlink()
            artifacts[n]=dict(sha256=sha(p),bytes=p.stat().st_size)
    freeze=dict(status='FROZEN_BOUNDED_NONAUTHOR_REVIEW',verdict=out['status'],
        root_acceptance_performed=False,artifact_count=len(artifacts),artifacts=artifacts,
        exclusions=sorted(exclusions),source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),
        verification_sha256=sha(R/'verification.json'),report_sha256=sha(R/'REPORT.md'),
        recorded_utc=datetime.now(timezone.utc).isoformat())
    save(R/'FINAL_REVIEW_FREEZE.json',freeze)
    save(R/'artifact-sha256.json',{n:d['sha256'] for n,d in artifacts.items()})
    for n,d in artifacts.items():
        assert sha(R/n)==d['sha256'] and (R/n).stat().st_size==d['bytes']
    print('FINAL PASS',len(artifacts),'artifacts;',len(final),'unchanged hashes;',
        sha(R/'FINAL_REVIEW_FREEZE.json'),flush=True)


if __name__=='__main__': main()
