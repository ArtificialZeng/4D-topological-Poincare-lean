# LEAD-CX-ANNULAR-PROOF — DONE

`Poincare4D.IdealHandleModel.annularMajorant_holds : annularMajorantTarget` is proved with exactly the frozen type. [Endpoint](source/AnnularMajorant.lean), [report](REPORT.md), [audit](source/AuditAnnularMajorant.lean).

- Official endpoint build `AnnularMajorant-001`: exit **0**.
- Official audit `AuditAnnularMajorant-001`: exit **0**; 173 owned constants, exact type/origin/source-object hashes, safe declarations, standard three axioms only.
- All 22 official builds: exit **0**, zero failed official builds for every module. 26 failed probes total; all under the 15-failure limit per module. No cap change or watchdog kill.
- Frozen statement sources unchanged; both entries of the supplier `TARGET_FREEZE.sha256` check OK (exit 0).
- Original theorem **INCOMPLETE**. This package proves the annular majorant obligation only; Step 3 is explicit in the unchanged target. No proof of Theorem 8.1 or of the R2 reduction is claimed.

## Leaf lemmas for a weak prover

None. All mathematical intermediate lemmas used by the endpoint are proved and officially compiled. No open hypotheses beyond the frozen target's inputs have been introduced.

## Failure counts per module

| Module | Failed official builds | Failed probes | Last probe exit | Official final exit |
|---|---:|---:|---:|---:|
| AmbientCoreAnnular | 0 | 0 | 0 | 0 |
| AnnularComposite | 0 | 3 | 0 | 0 |
| AnnularMajorant | 0 | 1 | 0 | 0 |
| AuditAnnularMajorant | 0 | 0 | 0 | 0 |
| ClosedExtension | 0 | 1 | 0 | 0 |
| CompactLayers | 0 | 2 | 0 | 0 |
| CountableNullOpen | 0 | 3 | 0 | 0 |
| DisjointPieces | 0 | 1 | 0 | 0 |
| FinitePiecePreservation | 0 | 2 | 0 | 0 |
| FirstChangeCells | 0 | 2 | 0 | 0 |
| FirstChangeSupports | 0 | 0 | 0 | 0 |
| FirstChangeWords | 0 | 2 | 1 | 0 |
| IdealAnnularFactors | 0 | 1 | 0 | 0 |
| IdealFirstFactorOpen | 0 | 2 | 0 | 0 |
| IdealNullFactorData | 0 | 0 | 0 | 0 |
| IdealNullFactorsOpen | 0 | 0 | 0 | 0 |
| LayerPasting | 0 | 0 | 0 | 0 |
| MajorantComposition | 0 | 1 | 0 | 0 |
| RestrictionGeometry | 0 | 3 | 0 | 0 |
| ScalarLayers | 0 | 1 | 0 | 0 |
| WordCoreApprox | 0 | 0 | 0 | 0 |
| WordPieces | 0 | 1 | 0 | 0 |

`FirstChangeWords` last probe exit 1 was solely an output-file creation error after full elaboration; official 001 passed the same source. See REPORT for details and the run archives for exact errors.

## Retained incremental progress record

**LEAD-CX-ANNULAR-PROOF — progress record**

PLAN.md is written. Required import probe passed (002-Imp). G1 is proved: `LayerPasting-001.json`, exit 0. Probe 003 also exit 0. No failures. No target proof yet. Next: G4 and the compact layer machinery. Original theorem INCOMPLETE.

G4 officially compiled: `MajorantComposition-001`, exit 0. One failed probe (004) corrected explicit positivity and triangle intermediate point; probe 005 passed. Next scalar wall/layer construction. No target proof yet.

`ScalarLayers-001` officially passed, exit 0. Proved countability of nontrivial values, strictly decreasing levels avoiding a countable set, and a compact locally finite band cover with singleton walls/interior control. One failed probe (006, iUnion membership destructuring) corrected in 007. No official failures.

`CompactLayers-001` officially passed, exit 0. Two failed probes (008 stray unfinished named argument; 009 subtype inference) corrected in 010. Proved exact compact restricted star-like/null approximation fixing walls and A. No official failures.

G2 complete and officially compiled: `CountableNullOpen-001`, exit 0. Probes 011–013 failed on untyped subtype binders/let inference and Ne.symm; 014 passed. Open localization now follows by compact singleton-wall layer pasting with full source-majorant and relative control. Application not yet proved.

G3 complete and officially compiled: `DisjointPieces-001`, exit 0. Probe 015 failed on subtype minimum/type inference and a cast, corrected in 016. All G1–G4 are now proved, but endpoint/application remain open; this is not completion.

`IdealAnnularFactors-001` officially passed, exit 0: actual composite/factor saturation, relative-open images, compact model spaces, and restriction-type conversions. Probe 017 fixed by unfolding named open sets; 018 and extended 019 passed. Null/chart data for the actual second and third factors are next.

`IdealNullFactorData-001` officially passed on first attempt; probe 020 passed. It extracts/reuses the existing disk and hole fibre classifications, nullity and star-like chart proofs for the exact model maps, with Step 3 explicit for holes. No new shrinking theorem is assumed.

`IdealNullFactorsOpen-001` officially passed, exit 0; probe 021 passed. The actual Step 2 and Step 3 annular majorant lemmas are proved with exactly their planned relative sets and explicit Step 3. Remaining Step 1 and endpoint assembly.

`FirstChangeCells-001` officially passed. Proved exact scalar cell formulas, containment in (0,1), pairwise disjointness and local finiteness. Probes 022–023 failed on simplification/coercion/limit normalization; 024 passed. No official failures.

`FinitePiecePreservation-001` officially passed, exit 0; probe 027 passed after two failed probes 025–026 (finite closed-union API and inequality direction). Arbitrary prescribed relative sets are retained. No official failures.

`FirstChangeWords-001` officially passed (after probes 028 syntax/simp issues and 029 output path issue; mathematical elaboration passed in 029). First-change prefixes cover every all-stage point at an interior height. The Step-1 application groups all finitely many paths of one word into one compact support; this is equivalent geometry with a simpler index.

`WordPieces-001` officially passed, exit 0. Probe 030 failed on an append-nil simplification, 031 passed. Proved finite word-support compactness, ancestor containment, successor-stage interior control and exact Step-1 saturation.

`RestrictionGeometry-001` officially passed, exit 0. Probes 032–034 failed on subtype binders, structure elaboration and syntax; 035 passed. Provides proper saturated restrictions and metric-preserving nested source/image identifications.

`WordCoreApprox-001` officially passed on first attempt; probe 036 passed. The existing compact Step-1 approximants now yield homeomorphisms of every finite word support to its exact image, fixed off the successor stage.

`FirstChangeSupports-001` officially passed; probe 037 passed, no failures. All G3 support hypotheses except the final compact-approximation transfer are instantiated, including injectivity outside interiors.

`IdealFirstFactorOpen-001` officially passed. Probe 038 failed on nested codomain coercions, 039 on a frontier lemma name, 040 passed. All three actual annular factor majorant statements are proved; Step 3 remains explicit. Next composition, quotient comparison, and spatial collar pasting.

`AnnularComposite-001` officially passed. Probes 041–043 failed on dependent image-type normalization; 044 passed. Proved the actual three-factor core-annulus composite with source majorants relative to the core collar, plus fine postcomposition and quotient-comparison transport.

`ClosedExtension-001` officially passed, exit 0. Probe 045 failed on preimage unfolding and locallyFinite arguments; 046 passed. Proved two-closed-piece relative majorant pasting, fixed pointwise on the exterior, with overlap reflection checked.

`AmbientCoreAnnular-001` officially passed; probe 047 passed on first attempt. The actual metric realization qa is compared with the proved core-annular composite by two proper quotient maps with exactly matching fibres.

`AnnularMajorant-001` officially passed, exit 0. Probe 048 failed on two subtype equality/coercion issues, 049 passed. The exact frozen endpoint `annularMajorant_holds : annularMajorantTarget` is now proved. The required all-owned audit remains pending.

`AuditAnnularMajorant-001` officially passed, exit 0; probe 050 passed. The audit throws on type/origin/hash mismatches, owned axioms or unsafe/partial/implementedBy declarations, and any axiom beyond propext/Classical.choice/Quot.sound. It checked 173 owned constants and printed the exact endpoint std3 dependencies. Status DONE for this obligation; final report and complete file inventory follow.

## SHA-256 inventory

Every other scope file existing at completion is hashed below, except this HANDOFF and the companion inventory (self-reference). [FILE_SHA256.sha256](FILE_SHA256.sha256) additionally hashes this HANDOFF and REPORT and excludes only itself. No symlinks are present. Scratch hashes record diagnostics only; official receipts and their object/log/source hashes are the evidence.

```text
21e3e05c54c24e39decbbf6f8d4e3ccbbad8ac40c83893d9b1c98db3c2e3c38f  PLAN.md
3aff21be7162725a7d6614953a8d905c3a59f5a405a943790e8e98bd9e621590  REPORT.md
907b47867e9d302858cb4b4818736f8a2272d0a5f25dd15154ce77514a7978c1  TASK.md
64b54c7118d423cb5aa55157a2be54111f02ffb38e4c12657102e4bc79860136  build/AmbientCoreAnnular-001.json
ef145fa9dbc4a71c7d4f48de64e8fbe223ca91e9f0126f8e6f3841c11f66f7ed  build/AmbientCoreAnnular-001.log
7499565e6d30dc676d09ace93a5345d7d64f848d939c29c6ce60fcce17d787cd  build/AmbientCoreAnnular-001.source.lean.txt
aff0a30c378ab7239a3493e84c7e484725c442a5969ccd12a3d4f20e9366ea42  build/AnnularComposite-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/AnnularComposite-001.log
faefb8446becd307d5af8d02b337baf19002192271c7a9cbef2fa7505ef6edcf  build/AnnularComposite-001.source.lean.txt
1ce6efcd165dff2741453b38ae39e9916f1c65e069a275f61bf74fd6138e15fd  build/AnnularMajorant-001.json
14ef173d840440dc98e95bbead0574ec1a902610312370f82b6fa2f46fe4a952  build/AnnularMajorant-001.log
a9821c4b0e25ea5c3680f9a9a056ae6ee72b0c2585fa73ecc168c8a524aadf58  build/AnnularMajorant-001.source.lean.txt
7414c8d10813c849d6854bbaec0f4ca40045a2b2a18076decfda094844e91fe9  build/AuditAnnularMajorant-001.json
1f5e5933b45448b0531738b0f9c7bc8f2669b5dc3608c3090c5b4af67c76d507  build/AuditAnnularMajorant-001.log
41308b1ecbb696fc030b1a9bf0836780fc342cc2c5f58bbdc198bb265431c446  build/AuditAnnularMajorant-001.source.lean.txt
4015f5b057a912c25db10defd4d99ce06a23ec6d30d5191e8389159e3fb9cd9d  build/ClosedExtension-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/ClosedExtension-001.log
465396e3406a1714300fd12921c64286ed43d87a61e2fbc298d8066bc1787c84  build/ClosedExtension-001.source.lean.txt
f3502dc9d41379878bd0fb0f42061f4fda0b1a6edfc265c478b7b3984fedf3ce  build/CompactLayers-001.json
28a419625db8562b298a5530f58c3387a83f61fdc2c42b44ff5e04a20db8b36a  build/CompactLayers-001.log
8fc987de001b53a0672d28a04b2aad61585e669a02abe8d37d51d12bd3c90fe7  build/CompactLayers-001.source.lean.txt
451fda093050eb176520f0a21a18486a82ba9a348ce2b37f07aa6aaf121f44b1  build/CountableNullOpen-001.json
5685771fa1f02c30ca04a1c9b26d64eea50bbeee199a1bc0044accbd9c95a2f3  build/CountableNullOpen-001.log
8f709d7e864cc7209dcf297e9b0d6ff6f34fab2f9e433c9a02689fdf15aa4ba8  build/CountableNullOpen-001.source.lean.txt
80a0cc5b0f462e0021e6c2d9cc431293cb9b9f0e55f8000d6ba9365a86fcd1eb  build/DisjointPieces-001.json
b791838db4434a0f5962ae8e318c594d70c8075e16b9de4a6d0475ec3ef5a2f2  build/DisjointPieces-001.log
8b63ee64a259b654a52c4c09d8ea766e212ca4da9d7a33da2b4482b116bff371  build/DisjointPieces-001.source.lean.txt
e5a06fec01f19a5b5aa9d644f8fe6712eb0c90cad92d5679a438f90fea633a82  build/FinitePiecePreservation-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/FinitePiecePreservation-001.log
76fa7610bfcdb99c69783e060c283bbc9d9c57dc7c2934a36497cfb5725e25b8  build/FinitePiecePreservation-001.source.lean.txt
b6508f5c21b0442fc93b37fe20c0d8282194b12f6bb5a27c39ec787fa9fb4712  build/FirstChangeCells-001.json
1b97dd73d5bf329c7232c29d8a18c0fe2aa01a672d5bda6e4e5678915b3f0a06  build/FirstChangeCells-001.log
c8fc4c20f3c26a4a4bc5c634782181d386e8e0dd2e090d2dcd446214cf684c05  build/FirstChangeCells-001.source.lean.txt
1bacedd3f398afb68bf0deaa144183d1e4df3e30a843865ce45ef498924b875b  build/FirstChangeSupports-001.json
838dc2396bdc1382e7e7153fa85f5192e03b01515b620a7a35d7b40fbb2c39ce  build/FirstChangeSupports-001.log
7e3e955eed8d4a236bca886330509b881971a8ddcc0dc4ef1b17d6342d7cece9  build/FirstChangeSupports-001.source.lean.txt
220dfcdd07e68c2301d8ddda438bda52bf396541b33bff74d9246b761ab3d944  build/FirstChangeWords-001.json
4e2b88cad2d9ef3a7155c73cbb2e4cf6e287e418a982c89d32ad21a645779195  build/FirstChangeWords-001.log
ea04cf568bc876c77c9727b7b3fe541d20adff117ec5ddb1db1b4e0b50b9af30  build/FirstChangeWords-001.source.lean.txt
5176038efc7e9fd77c10e723cbd50380fd17cf78a2d25f13c13f3e1aa7aa1e02  build/IdealAnnularFactors-001.json
c6febf5249a3e1171ba381e852980709f92ff669ad30ba46227cf9ec2dc0f0b1  build/IdealAnnularFactors-001.log
62d8364eaa816f7cf0057270ec4bbeda85799de6aa0884285eb718f4faf99273  build/IdealAnnularFactors-001.source.lean.txt
627200c90c5ae39cfbf3f07dd8dd963d7fb9775150ce2a9138465a32e0d3b14a  build/IdealFirstFactorOpen-001.json
e2cdedfffc474a3a65c907f8218237c10dda233bce18315ad828908745946fe9  build/IdealFirstFactorOpen-001.log
8cddd559294a0410567e51db11900b992214ea8e06a291cc883a0aa71374bb8a  build/IdealFirstFactorOpen-001.source.lean.txt
21b88b5f5df418038be4098c6bd62a0fdef791f2277c981f5f86af0e6368754d  build/IdealNullFactorData-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/IdealNullFactorData-001.log
4bd5fa3746577a25469a9bcfd7ff57d51a5af7e2d95c5e9656178180e2a77738  build/IdealNullFactorData-001.source.lean.txt
0474a654a27193b9ffdcaff51665cc44425438525b61101d43faa013a1bf95b1  build/IdealNullFactorsOpen-001.json
ccb2f97202ad612feb770db26fbb031d37b60f6e33b02a59e3fcacec5ca59f6f  build/IdealNullFactorsOpen-001.log
c8b87e7accd838a84ec07a01c106efc23717c80a95187a6db3223ea470d51a07  build/IdealNullFactorsOpen-001.source.lean.txt
581667f997d49dcaedcadfacd78dbae8868a1031feefbf9138fc1b978cc9f825  build/LayerPasting-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/LayerPasting-001.log
c3b11a8b172a48c5d48935f56c991bcba0f380b00cd148d410db6c96bd6aeace  build/LayerPasting-001.source.lean.txt
758f07d6103b4716374bce67767a10af508eebe11033877bead817fa5c7bfa69  build/MajorantComposition-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/MajorantComposition-001.log
943cab4db7c239b41269471a9195100cc7b75243aeddd60171b8245bc994a2e1  build/MajorantComposition-001.source.lean.txt
c1228664c4320fc50b08b0cb55f4d80c70006217d3216bad199ed3562083bb01  build/RestrictionGeometry-001.json
41177ca606a939e966a4e61ee3dd743ec8f68081a2cfffd24a95bfdeb5d69283  build/RestrictionGeometry-001.log
918de303035a1f1152486abfec102844cd38a628701cee336f2e035861ba2db9  build/RestrictionGeometry-001.source.lean.txt
cfba9933d83b84c3b2d594afdd0a894ae484b14d2e87f643c40bef1407fc7741  build/ScalarLayers-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/ScalarLayers-001.log
4ea7d40b210cbb6f0776c4f07c86e464f2609fe9d363f66c7aff652ba47fc728  build/ScalarLayers-001.source.lean.txt
8681098db06a8e7f2c050e61ef816a33af4487645f0a3b72249fc86587d29ccf  build/WordCoreApprox-001.json
a0c67a9d582b93d730b8f6b3585aee95e8d430d1a96815dd495e51878ec75c00  build/WordCoreApprox-001.log
5a5dc3bc874b91bb1a9b6b82b22b27981371fab4a8a1ddd122a87fb2794534dd  build/WordCoreApprox-001.source.lean.txt
96aa3dfd79f49a1b563238585354b62a31b64d096d0b8d1aea9d3302d246bf16  build/WordPieces-001.json
2a4c89f3275535ddcc55c3c8b0ae4fd98143442f16dd33bd8bc27e811e1a97df  build/WordPieces-001.log
5a401be0fbb1456803827a0770a31b86e9f419cbd25f9acb66a2b6880c1408ef  build/WordPieces-001.source.lean.txt
7499565e6d30dc676d09ace93a5345d7d64f848d939c29c6ce60fcce17d787cd  dev/probe/AmbientCoreAnnular.lean
faefb8446becd307d5af8d02b337baf19002192271c7a9cbef2fa7505ef6edcf  dev/probe/AnnularComposite.lean
a9821c4b0e25ea5c3680f9a9a056ae6ee72b0c2585fa73ecc168c8a524aadf58  dev/probe/AnnularMajorant.lean
41308b1ecbb696fc030b1a9bf0836780fc342cc2c5f58bbdc198bb265431c446  dev/probe/AuditAnnularMajorant.lean
465396e3406a1714300fd12921c64286ed43d87a61e2fbc298d8066bc1787c84  dev/probe/ClosedExtension.lean
8fc987de001b53a0672d28a04b2aad61585e669a02abe8d37d51d12bd3c90fe7  dev/probe/CompactLayers.lean
8f709d7e864cc7209dcf297e9b0d6ff6f34fab2f9e433c9a02689fdf15aa4ba8  dev/probe/CountableNullOpen.lean
8b63ee64a259b654a52c4c09d8ea766e212ca4da9d7a33da2b4482b116bff371  dev/probe/DisjointPieces.lean
76fa7610bfcdb99c69783e060c283bbc9d9c57dc7c2934a36497cfb5725e25b8  dev/probe/FinitePiecePreservation.lean
c8fc4c20f3c26a4a4bc5c634782181d386e8e0dd2e090d2dcd446214cf684c05  dev/probe/FirstChangeCells.lean
7e3e955eed8d4a236bca886330509b881971a8ddcc0dc4ef1b17d6342d7cece9  dev/probe/FirstChangeSupports.lean
ea04cf568bc876c77c9727b7b3fe541d20adff117ec5ddb1db1b4e0b50b9af30  dev/probe/FirstChangeWords.lean
62d8364eaa816f7cf0057270ec4bbeda85799de6aa0884285eb718f4faf99273  dev/probe/IdealAnnularFactors.lean
8cddd559294a0410567e51db11900b992214ea8e06a291cc883a0aa71374bb8a  dev/probe/IdealFirstFactorOpen.lean
4bd5fa3746577a25469a9bcfd7ff57d51a5af7e2d95c5e9656178180e2a77738  dev/probe/IdealNullFactorData.lean
c8b87e7accd838a84ec07a01c106efc23717c80a95187a6db3223ea470d51a07  dev/probe/IdealNullFactorsOpen.lean
f8a238a28711203eed85fd2d7c215633d704844010fe8b66e554771817371b81  dev/probe/Imp.lean
c3b11a8b172a48c5d48935f56c991bcba0f380b00cd148d410db6c96bd6aeace  dev/probe/LayerPasting.lean
943cab4db7c239b41269471a9195100cc7b75243aeddd60171b8245bc994a2e1  dev/probe/MajorantComposition.lean
918de303035a1f1152486abfec102844cd38a628701cee336f2e035861ba2db9  dev/probe/RestrictionGeometry.lean
4ea7d40b210cbb6f0776c4f07c86e464f2609fe9d363f66c7aff652ba47fc728  dev/probe/ScalarLayers.lean
5a5dc3bc874b91bb1a9b6b82b22b27981371fab4a8a1ddd122a87fb2794534dd  dev/probe/WordCoreApprox.lean
5a401be0fbb1456803827a0770a31b86e9f419cbd25f9acb66a2b6880c1408ef  dev/probe/WordPieces.lean
0894ea93341aceb16427a1ec06e7bd719cbf69a0c0668f6ce9be20a1e55bfb4a  dev/probe/objs/CompactLayers.olean
0a6183ffdfc92f2c5d7eb8a27482812f307c38a879339b20456f27177f327ba0  dev/probe/objs/CountableNullOpen.olean
a5fdf0da742aeb6249416fb65f0915c2189d668ee2b6317d2ef122daab0624df  dev/probe/objs/DisjointPieces.olean
2cabd5475155eabe342128828de2df8e72e19990b85453ccc5001adfe1436b09  dev/probe/objs/FinitePiecePreservation.olean
8d43378ac45a230fad3c0c038056c191fdc74c483d471df002987a62f01631e1  dev/probe/objs/FirstChangeCells.olean
9b1b94fb87d9562e0d70632d545b80fb1bb41626b7ddc2dd07b2962a22b0be04  dev/probe/objs/IdealAnnularFactors.olean
79c4b9c942f0417f5a298807a3a0e0f4b779ab9309478e1e38cb330a546b5399  dev/probe/objs/IdealNullFactorData.olean
897036495336d2ff478df74eaf495967230313d77f4aa137af8de99602f6d9e9  dev/probe/objs/IdealNullFactorsOpen.olean
6bd08da306690d271d816c3faa1be0b2c59c9dcbc5ede89a33fced455c0f0556  dev/probe/objs/LayerPasting.olean
540c3ec0c4af1ddb475f301b5a5779a49a6c7c86173fa17bf0df42b18a14709b  dev/probe/objs/MajorantComposition.olean
249f4f4d46ff83b8f236a360aacd6c787c1a024e6ca26a371fa347f3b6ac36c2  dev/probe/objs/ScalarLayers.olean
2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5  dev/probe/run.py
f8a238a28711203eed85fd2d7c215633d704844010fe8b66e554771817371b81  dev/probe/runs/001-Imp/Imp.lean.txt
f7ead4b8802458f711d780786f3b4f80a55ba06102a8dbc67a92629b87d82abf  dev/probe/runs/001-Imp/log.txt
f8a238a28711203eed85fd2d7c215633d704844010fe8b66e554771817371b81  dev/probe/runs/002-Imp/Imp.lean.txt
e553eb94b8b1ea6ef88d745e8e2eaea15150a39b0425bf55ccd35f799960c3cb  dev/probe/runs/002-Imp/log.txt
c3b11a8b172a48c5d48935f56c991bcba0f380b00cd148d410db6c96bd6aeace  dev/probe/runs/003-LayerPasting/LayerPasting.lean.txt
6306bf7deea4932eb8a0fe4e5dcefc1fbf00a9ccc7444ead15b9a781630269ab  dev/probe/runs/003-LayerPasting/log.txt
bc78f9a7620fd94e7450aa4efa380863b4e535e15f343b66e7e019755cf23e3d  dev/probe/runs/004-MajorantComposition/MajorantComposition.lean.txt
e7e77575763abccc31ac2bdd06c5d95e67371f57df2ba18f594f7a86211768fd  dev/probe/runs/004-MajorantComposition/log.txt
943cab4db7c239b41269471a9195100cc7b75243aeddd60171b8245bc994a2e1  dev/probe/runs/005-MajorantComposition/MajorantComposition.lean.txt
dbea9ce104d65355a5b8e4fdbdfbc8ca79e4a8d8b3b2d7fe9aea30acc23cf300  dev/probe/runs/005-MajorantComposition/log.txt
155dd8ef96a6a513c97e6a6783c576f37faf3adeafd9fe958a0c3d9c3c58b842  dev/probe/runs/006-ScalarLayers/ScalarLayers.lean.txt
38d6bc182878b6e76831884a4a67e39e80575ccbd1642490fd46666f3cdf9a4b  dev/probe/runs/006-ScalarLayers/log.txt
4ea7d40b210cbb6f0776c4f07c86e464f2609fe9d363f66c7aff652ba47fc728  dev/probe/runs/007-ScalarLayers/ScalarLayers.lean.txt
a736a9ed7eb48cb6975e85a58bcbe71f1ceffedc8cd59e746a43eb0fad15cd77  dev/probe/runs/007-ScalarLayers/log.txt
7a03a846d971e7603f7f6e8d1ad1453a2a4e95c31883af8b8c2ab6a6ceb334a3  dev/probe/runs/008-CompactLayers/CompactLayers.lean.txt
d76b70b25925736f08f0cf64ace46d62629fd2ef0efc5d3cc76218248a16816a  dev/probe/runs/008-CompactLayers/log.txt
3e6d1c9a1942768635004d104ea0bdc3e5f9f5dc33b7291d31a72cb4279d707b  dev/probe/runs/009-CompactLayers/CompactLayers.lean.txt
4eee6714a731294261b718dfd353080d69e5e4375f90669badc9fcb247739317  dev/probe/runs/009-CompactLayers/log.txt
8fc987de001b53a0672d28a04b2aad61585e669a02abe8d37d51d12bd3c90fe7  dev/probe/runs/010-CompactLayers/CompactLayers.lean.txt
00a83f5df480dbc8a5434bc4415ab098b441aa8d5ce7c703278d4307fe82db4f  dev/probe/runs/010-CompactLayers/log.txt
3c90c98fcb8226fb5500652b03c2929274976815a6866fae1c6c29fa1d02deaa  dev/probe/runs/011-CountableNullOpen/CountableNullOpen.lean.txt
0dec124209ef25e4e338c128878e0734c0218fb67158f5c1fc7fd3f469215c0b  dev/probe/runs/011-CountableNullOpen/log.txt
e992084886ffd710b12995ed5d78154d5cc83f046a64089333e2d926bfd0b954  dev/probe/runs/012-CountableNullOpen/CountableNullOpen.lean.txt
81fc3d60b12a1e6d24747c74436216e88ec52a0fe971fedfcdfef4ad794d8c9a  dev/probe/runs/012-CountableNullOpen/log.txt
9e40b550778036985945e56bf7fe0bcf50742ed7040640085389f94d39e8747b  dev/probe/runs/013-CountableNullOpen/CountableNullOpen.lean.txt
e602cf932898cfaeaee5c980838f10a345e546400f05247f5dead11dc0e94c1e  dev/probe/runs/013-CountableNullOpen/log.txt
8f709d7e864cc7209dcf297e9b0d6ff6f34fab2f9e433c9a02689fdf15aa4ba8  dev/probe/runs/014-CountableNullOpen/CountableNullOpen.lean.txt
c2d72a710d9297852dc1345e088d7ca3b530c1fcbf15ec248ee3fb22673dadca  dev/probe/runs/014-CountableNullOpen/log.txt
2a9b76d57904b87e122801b587916a83056fdb7b62bbfb690ad1f4d499c0f246  dev/probe/runs/015-DisjointPieces/DisjointPieces.lean.txt
0b51d2aa038125d4717052ae13b9f86deda68564e9839cf9b5e3723565789d46  dev/probe/runs/015-DisjointPieces/log.txt
8b63ee64a259b654a52c4c09d8ea766e212ca4da9d7a33da2b4482b116bff371  dev/probe/runs/016-DisjointPieces/DisjointPieces.lean.txt
5a120d703eeaa91808165fcd5c68de7d14ada9002fa9eef24281b432d92e9f35  dev/probe/runs/016-DisjointPieces/log.txt
93e0095e09679ff1793f37c8f234b50e1b52b95875ef5ec8a8c56539d3b8a9ce  dev/probe/runs/017-IdealAnnularFactors/IdealAnnularFactors.lean.txt
a36244d7ae56da5f23746b13277107cebb3e8bbf9f3a93b520eec0e84eca8010  dev/probe/runs/017-IdealAnnularFactors/log.txt
71d30c264c2fea94c46503f2c5cd3de464870654449625fa7259c592296f29eb  dev/probe/runs/018-IdealAnnularFactors/IdealAnnularFactors.lean.txt
eeb94cd239152ead20985ddb69ed597cab059288958bee878da569a6b48ebfd0  dev/probe/runs/018-IdealAnnularFactors/log.txt
62d8364eaa816f7cf0057270ec4bbeda85799de6aa0884285eb718f4faf99273  dev/probe/runs/019-IdealAnnularFactors/IdealAnnularFactors.lean.txt
4edfc5be7bacd5e1280176d9ac0e06358bd81c81eb473b073d9474a7289d78ac  dev/probe/runs/019-IdealAnnularFactors/log.txt
4bd5fa3746577a25469a9bcfd7ff57d51a5af7e2d95c5e9656178180e2a77738  dev/probe/runs/020-IdealNullFactorData/IdealNullFactorData.lean.txt
ff54282d9b13d8c53e558e6797a6f71e3e68633e9bd8e86f5b6b318263f1fe0f  dev/probe/runs/020-IdealNullFactorData/log.txt
c8b87e7accd838a84ec07a01c106efc23717c80a95187a6db3223ea470d51a07  dev/probe/runs/021-IdealNullFactorsOpen/IdealNullFactorsOpen.lean.txt
3a2dd922e79fffb35a710e87de1f800fe9b58498faf99b9f2c7354a83c439475  dev/probe/runs/021-IdealNullFactorsOpen/log.txt
bb0eee790f36378a19a25b41b01e4475bcfaa0fff5b8191339da97852b20a6f8  dev/probe/runs/022-FirstChangeCells/FirstChangeCells.lean.txt
54b4c291cea3748a8576741888951d3d07b7e3f2e20e0fba39e9162ba1235718  dev/probe/runs/022-FirstChangeCells/log.txt
95e3dc516b2f685da697d49228c2493d7248b48d92db77d7292e91ec90119c5a  dev/probe/runs/023-FirstChangeCells/FirstChangeCells.lean.txt
d7f82b7022e80453f0f6722221305c906f4487d681d120e0f6545eed923f1e8b  dev/probe/runs/023-FirstChangeCells/log.txt
c8fc4c20f3c26a4a4bc5c634782181d386e8e0dd2e090d2dcd446214cf684c05  dev/probe/runs/024-FirstChangeCells/FirstChangeCells.lean.txt
41fddbaf2e6fe446a0d0a3e8b2e23c74f721b9d908651d1d449d9d98af4cdb71  dev/probe/runs/024-FirstChangeCells/log.txt
8df2a05cf54197cb8b6a36c4aaf23b974ac81033fe3253604b3fcd791d7c3bc7  dev/probe/runs/025-FinitePiecePreservation/FinitePiecePreservation.lean.txt
c33fce0ac4cbcba1cc287d56a890ebfb366f233022db9179fdc1a6636b21f9eb  dev/probe/runs/025-FinitePiecePreservation/log.txt
edffa05d1b0539b4ce10692d4d6c45106184e585acd302fb28cb8ab60a673772  dev/probe/runs/026-FinitePiecePreservation/FinitePiecePreservation.lean.txt
ecb85e6a3c84912b3d5cc2bbec7752149fe2ae9c874a705c606dbc9df8793573  dev/probe/runs/026-FinitePiecePreservation/log.txt
76fa7610bfcdb99c69783e060c283bbc9d9c57dc7c2934a36497cfb5725e25b8  dev/probe/runs/027-FinitePiecePreservation/FinitePiecePreservation.lean.txt
6f42dd9092391364bf37b8f730383fb4018db88e15c2185c178817e1a480c0fc  dev/probe/runs/027-FinitePiecePreservation/log.txt
1bf55f547773d6f2f1732d711b7d9eb0d8f8ab856d078b8f540138c74ae6abe5  dev/probe/runs/028-FirstChangeWords/FirstChangeWords.lean.txt
c0753ad4cd11657e1f99fc1d7ee19d3ba9e3636f5e4024b7efad3aba7c8b5e86  dev/probe/runs/028-FirstChangeWords/log.txt
ea04cf568bc876c77c9727b7b3fe541d20adff117ec5ddb1db1b4e0b50b9af30  dev/probe/runs/029-FirstChangeWords/FirstChangeWords.lean.txt
58ff27ddc2cd6eefe98407d8cf3cb92eeec4cdda5fdd6b22f4b53e377950b67b  dev/probe/runs/029-FirstChangeWords/log.txt
c569dd4dd86d13069582019d7a3e4eb0ae42bde1ad078302bc1c6117d11b4798  dev/probe/runs/030-WordPieces/WordPieces.lean.txt
18baaba27e48ed84b2312d999ff9c20e4cae9417c4479c01a0b2b412bba353be  dev/probe/runs/030-WordPieces/log.txt
5a401be0fbb1456803827a0770a31b86e9f419cbd25f9acb66a2b6880c1408ef  dev/probe/runs/031-WordPieces/WordPieces.lean.txt
85d3f2047d3af2a8fc766f403568bcd9c6038a2395b7abd8f69625c3c3010279  dev/probe/runs/031-WordPieces/log.txt
2402ca6541bfab4a065a1e3f868d73fb5a64cb154c32cfe26548a94879254f08  dev/probe/runs/032-RestrictionGeometry/RestrictionGeometry.lean.txt
c09369aa9aa61087329ee10b50abc97dc574f817647d3ab5e61ca568929f075b  dev/probe/runs/032-RestrictionGeometry/log.txt
1ebea15bb904e6070c7224cba4e326831e4e015a84cf19d6029f573b1b564469  dev/probe/runs/033-RestrictionGeometry/RestrictionGeometry.lean.txt
576335a1a911be4abf444d0a8eea6a142aee6694de74477ccf92e4341bef61ad  dev/probe/runs/033-RestrictionGeometry/log.txt
62f6755a008010c97fce3e9d89041ac1bfe77c34c80b1fb7d013d3757a091dc5  dev/probe/runs/034-RestrictionGeometry/RestrictionGeometry.lean.txt
74060be559777421009afee48de4d72f531a77cec461520e4479c27f882c270f  dev/probe/runs/034-RestrictionGeometry/log.txt
918de303035a1f1152486abfec102844cd38a628701cee336f2e035861ba2db9  dev/probe/runs/035-RestrictionGeometry/RestrictionGeometry.lean.txt
e38f5692f72621c6a49891be1122bc6e9421e6deb774862aba47adff879aec24  dev/probe/runs/035-RestrictionGeometry/log.txt
5a5dc3bc874b91bb1a9b6b82b22b27981371fab4a8a1ddd122a87fb2794534dd  dev/probe/runs/036-WordCoreApprox/WordCoreApprox.lean.txt
bd00f669fd27e4186b56d492883ea0c363e09d9e8812ec28719815d9abe351f9  dev/probe/runs/036-WordCoreApprox/log.txt
7e3e955eed8d4a236bca886330509b881971a8ddcc0dc4ef1b17d6342d7cece9  dev/probe/runs/037-FirstChangeSupports/FirstChangeSupports.lean.txt
f58c7d1f3e817c9566011275dc3fd16b4d0b66cd3158dbdb1f1e29615df12515  dev/probe/runs/037-FirstChangeSupports/log.txt
ac49366f9ee91d2f9c2f62b207ec4b75f90bc908921d90dff9999db56afae01d  dev/probe/runs/038-IdealFirstFactorOpen/IdealFirstFactorOpen.lean.txt
d142fa32fc6444c1d93e39ea01813cb1665115e6e69474fb10513c2bb5111527  dev/probe/runs/038-IdealFirstFactorOpen/log.txt
b005091e07b804593174a5f877fc3010c6538ef2749d8012627cbf4ad1fd3940  dev/probe/runs/039-IdealFirstFactorOpen/IdealFirstFactorOpen.lean.txt
a8af278cd3c1610ca18988f01427a0fedfc30b2e5d2aec120ac5690cbef4af20  dev/probe/runs/039-IdealFirstFactorOpen/log.txt
8cddd559294a0410567e51db11900b992214ea8e06a291cc883a0aa71374bb8a  dev/probe/runs/040-IdealFirstFactorOpen/IdealFirstFactorOpen.lean.txt
e30c20eb9856d56d21f05a181e3e07a4e85e383176fcbb07eb17ee28c0ed8ed6  dev/probe/runs/040-IdealFirstFactorOpen/log.txt
bf7e3431a90fc320465786b7ea5a6bb2d99d87f57ebe0372c0d86f64f28dd905  dev/probe/runs/041-AnnularComposite/AnnularComposite.lean.txt
03eb0bd7dca44c88b4eb1a6d5599dfc8958e8b5057362e5f7a4590be4c14b9dc  dev/probe/runs/041-AnnularComposite/log.txt
a0c574e2038292e13d90222f8f9ca7b0276fb117688079ebbc2acbfc0deff094  dev/probe/runs/042-AnnularComposite/AnnularComposite.lean.txt
2ebec69a6ba4775a567f2f2bd7d0a2e3ff677a2984ae0985231790a6e92a863c  dev/probe/runs/042-AnnularComposite/log.txt
06eb4f531914c9dcfd790abf248da950130e1a4308fb38a59b1caa0184609d99  dev/probe/runs/043-AnnularComposite/AnnularComposite.lean.txt
7f7da0018a950c84a58c1ab3e37c1b55284badeeb3e8b7451b6fdc00dae22dde  dev/probe/runs/043-AnnularComposite/log.txt
faefb8446becd307d5af8d02b337baf19002192271c7a9cbef2fa7505ef6edcf  dev/probe/runs/044-AnnularComposite/AnnularComposite.lean.txt
02e1a1bd908fe8972ad2874e12cc84b789e12297f845f4227159f751c47748eb  dev/probe/runs/044-AnnularComposite/log.txt
3ea713111fe833d6b64911f1d81eae816d5ae6e915ad234bc0c5f676641ba4cd  dev/probe/runs/045-ClosedExtension/ClosedExtension.lean.txt
e896658b72c658b3b639eb61db185ea74f7a29e180acc7cdd2e9dab86709eb00  dev/probe/runs/045-ClosedExtension/log.txt
465396e3406a1714300fd12921c64286ed43d87a61e2fbc298d8066bc1787c84  dev/probe/runs/046-ClosedExtension/ClosedExtension.lean.txt
615637d66751df839fb3bb3308d8313f55a8c67ed4de249244998251c68ce0b6  dev/probe/runs/046-ClosedExtension/log.txt
7499565e6d30dc676d09ace93a5345d7d64f848d939c29c6ce60fcce17d787cd  dev/probe/runs/047-AmbientCoreAnnular/AmbientCoreAnnular.lean.txt
7c0dad6dad2e75834b62773a10f00382db107ed789715f64ef955f4c21508194  dev/probe/runs/047-AmbientCoreAnnular/log.txt
af43eddfcb9c008b5bee892ed9a89d90786791e8f2d12a6cc1da77a94d5df4d9  dev/probe/runs/048-AnnularMajorant/AnnularMajorant.lean.txt
f1fdfc7f2b2dbce20fd26c78bb18a54b57fb3af75b64b6c422748e3e7d737a0f  dev/probe/runs/048-AnnularMajorant/log.txt
a9821c4b0e25ea5c3680f9a9a056ae6ee72b0c2585fa73ecc168c8a524aadf58  dev/probe/runs/049-AnnularMajorant/AnnularMajorant.lean.txt
cab09666aefdf9d613dfeb3c07c6cf5aeeb4d7b9f0fe257c3e34ae74136effce  dev/probe/runs/049-AnnularMajorant/log.txt
41308b1ecbb696fc030b1a9bf0836780fc342cc2c5f58bbdc198bb265431c446  dev/probe/runs/050-AuditAnnularMajorant/AuditAnnularMajorant.lean.txt
d7fed18bb37ac2facb80af78d3fc6457b41cf715410ac652d53422cab8cd928e  dev/probe/runs/050-AuditAnnularMajorant/log.txt
7d16e2930e3c777330e1126ce967aa8f096c26daa6e884ca55cd60f7f42aac11  dev/probe/write_final_docs.py
d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434  environment/build.py
275cdf64fcc1acf55b32370e5faa5ded31f4b250e7500247122f19724b9a5fb0  environment/environment.json
f5ac42c7655e79799253b4943bbab8a27f6291ba46e5988dc606b7b1845abb8f  objects/AmbientCoreAnnular.olean
044dfe21ab5c56af1582b367ce22bc8eacf2f5c9d0ec23f24d3e811e2b32e8ee  objects/AnnularComposite.olean
67972a60a86846e744b55a955478d799985eabfbbb4266aa651c9972a1c9466d  objects/AnnularMajorant.olean
56d48750a54516bc5bd36a12097a6ba4be9352e338db3cc1488e2a7ab0a12672  objects/AuditAnnularMajorant.olean
93387f70cf000613a2b9d5a8c302a897178de3a320083fd860ca519367deee21  objects/ClosedExtension.olean
e83fa031a04d7988bb02b8ab86b6e922a8c8ed00f53a290eb177787a80354c8e  objects/CompactLayers.olean
f2fd854010c99542e9995c44c167d85f18cb2d296efb14f0618029d7fdac9a5b  objects/CountableNullOpen.olean
676efef2e0639060499eb62249fcefb6e62518a9f7be3a82fbbddd5665aa4bbc  objects/DisjointPieces.olean
2cabd5475155eabe342128828de2df8e72e19990b85453ccc5001adfe1436b09  objects/FinitePiecePreservation.olean
60a224b371b45bca0d5201c10a0cc5ca1f9f0a141c7cbcb8cd12e9b813bc475d  objects/FirstChangeCells.olean
d3eb15c2563027a0a4ed1a1576ef4d30af5f61c1f8dffcb6bb6979374553bb32  objects/FirstChangeSupports.olean
b4a2ca7b494ddcd8cb33db42c64412b7b2e334fc16c16c85e6d592fddf1c2991  objects/FirstChangeWords.olean
f1a62b6ac95a0b538d101d969c3bf1a1096ba51bb23c6a19c985b9fb9bf06ad5  objects/IdealAnnularFactors.olean
2f0a0e45f0617615a9eb88921d32b1ead1a02a40e737eacd2da3cb4c82e42ffa  objects/IdealFirstFactorOpen.olean
79c4b9c942f0417f5a298807a3a0e0f4b779ab9309478e1e38cb330a546b5399  objects/IdealNullFactorData.olean
23ed18554e0b6429c4208b90b307e260100d509520f9b209715199e3b205b96f  objects/IdealNullFactorsOpen.olean
6bd08da306690d271d816c3faa1be0b2c59c9dcbc5ede89a33fced455c0f0556  objects/LayerPasting.olean
540c3ec0c4af1ddb475f301b5a5779a49a6c7c86173fa17bf0df42b18a14709b  objects/MajorantComposition.olean
34a7d67fdbdf2a1a5d6e5271ea2cf7d3270758e5b3b2b5e2e5c301f575bfe7de  objects/RestrictionGeometry.olean
249f4f4d46ff83b8f236a360aacd6c787c1a024e6ca26a371fa347f3b6ac36c2  objects/ScalarLayers.olean
2b6b6e715ae6c119a2bac46924095c1e0653c83f9c15ebf85bbb54f2cafd4115  objects/WordCoreApprox.olean
5aa04b1037191fabce8832c7968e98d34fbc0d0de9d0776a430124bbcab0d154  objects/WordPieces.olean
7499565e6d30dc676d09ace93a5345d7d64f848d939c29c6ce60fcce17d787cd  source/AmbientCoreAnnular.lean
faefb8446becd307d5af8d02b337baf19002192271c7a9cbef2fa7505ef6edcf  source/AnnularComposite.lean
a9821c4b0e25ea5c3680f9a9a056ae6ee72b0c2585fa73ecc168c8a524aadf58  source/AnnularMajorant.lean
41308b1ecbb696fc030b1a9bf0836780fc342cc2c5f58bbdc198bb265431c446  source/AuditAnnularMajorant.lean
465396e3406a1714300fd12921c64286ed43d87a61e2fbc298d8066bc1787c84  source/ClosedExtension.lean
8fc987de001b53a0672d28a04b2aad61585e669a02abe8d37d51d12bd3c90fe7  source/CompactLayers.lean
8f709d7e864cc7209dcf297e9b0d6ff6f34fab2f9e433c9a02689fdf15aa4ba8  source/CountableNullOpen.lean
8b63ee64a259b654a52c4c09d8ea766e212ca4da9d7a33da2b4482b116bff371  source/DisjointPieces.lean
76fa7610bfcdb99c69783e060c283bbc9d9c57dc7c2934a36497cfb5725e25b8  source/FinitePiecePreservation.lean
c8fc4c20f3c26a4a4bc5c634782181d386e8e0dd2e090d2dcd446214cf684c05  source/FirstChangeCells.lean
7e3e955eed8d4a236bca886330509b881971a8ddcc0dc4ef1b17d6342d7cece9  source/FirstChangeSupports.lean
ea04cf568bc876c77c9727b7b3fe541d20adff117ec5ddb1db1b4e0b50b9af30  source/FirstChangeWords.lean
62d8364eaa816f7cf0057270ec4bbeda85799de6aa0884285eb718f4faf99273  source/IdealAnnularFactors.lean
8cddd559294a0410567e51db11900b992214ea8e06a291cc883a0aa71374bb8a  source/IdealFirstFactorOpen.lean
4bd5fa3746577a25469a9bcfd7ff57d51a5af7e2d95c5e9656178180e2a77738  source/IdealNullFactorData.lean
c8b87e7accd838a84ec07a01c106efc23717c80a95187a6db3223ea470d51a07  source/IdealNullFactorsOpen.lean
c3b11a8b172a48c5d48935f56c991bcba0f380b00cd148d410db6c96bd6aeace  source/LayerPasting.lean
943cab4db7c239b41269471a9195100cc7b75243aeddd60171b8245bc994a2e1  source/MajorantComposition.lean
918de303035a1f1152486abfec102844cd38a628701cee336f2e035861ba2db9  source/RestrictionGeometry.lean
4ea7d40b210cbb6f0776c4f07c86e464f2609fe9d363f66c7aff652ba47fc728  source/ScalarLayers.lean
5a5dc3bc874b91bb1a9b6b82b22b27981371fab4a8a1ddd122a87fb2794534dd  source/WordCoreApprox.lean
5a401be0fbb1456803827a0770a31b86e9f419cbd25f9acb66a2b6880c1408ef  source/WordPieces.lean
```
