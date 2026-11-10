**LEAD-CX-OB-MAJORANT — PARTIAL — all closed lemmas and conditional reduction officially compiled; partial audit PASSED; ordinary manifold MSP remains the sole open input
**

Original theorem INCOMPLETE. No unconditional frozen-target proof is claimed.

Sole intended open theorem: `Poincare4D.HandleMajorantRestriction.OrdinaryManifoldMSP`, exact definition in `source/MajorantRestrictionPlan.lean`. It is the ordinary non-relative Freedman 7.3 and requires manifold deformation/pasting absent from the supplied compact shrinking stack. Estimate: at least 1,500–3,000 lines after deformation tools; no reliable upper bound including their construction.

Compiled statement chain and proof plan: `PLAN.md`.

Official counts:
```json
{
  "AuditMajorantRestriction": {
    "official_failed": 0,
    "official_passed": 1
  },
  "CompactMajorantBridge": {
    "official_failed": 0,
    "official_passed": 1
  },
  "ComplementExtension": {
    "official_failed": 0,
    "official_passed": 1
  },
  "MajorantRestrictionPlan": {
    "official_failed": 0,
    "official_passed": 1
  },
  "MajorantRestrictionReduction": {
    "official_failed": 0,
    "official_passed": 1
  },
  "RelativeRepair": {
    "official_failed": 0,
    "official_passed": 1
  },
  "RestrictionTopology": {
    "official_failed": 0,
    "official_passed": 1
  }
}
```

Probe exits:
```json
[
  {
    "run": "001-Imp",
    "exit": 0
  },
  {
    "run": "002-RestrictionTopology",
    "exit": 1
  },
  {
    "run": "003-RestrictionTopology",
    "exit": 0
  },
  {
    "run": "004-ComplementExtension",
    "exit": 1
  },
  {
    "run": "005-ComplementExtension",
    "exit": 1
  },
  {
    "run": "006-ComplementExtension",
    "exit": 0
  },
  {
    "run": "007-RelativeRepair",
    "exit": 0
  },
  {
    "run": "008-MajorantRestrictionReduction",
    "exit": 0
  },
  {
    "run": "009-CompactMajorantBridge",
    "exit": 0
  },
  {
    "run": "010-AuditMajorantRestriction",
    "exit": 0
  }
]
```

**Leaf lemmas for a weak prover:** none intentionally left as hypotheses; ordinary MSP is a deep manifold theorem, not a Mathlib-level leaf.

**Hashes of every file:**

`ARTIFACTS.sha256` lists every file except itself and this self-referential handoff. Their final hashes are supplied externally in the final execution log; no finite file can contain its own literal SHA256 digest.

```text
bfa8de55358d386e673116562ec88b883f3d44241fec29d1484bc5b176583ff9  PLAN.md
80016055eebea5e5551943c28e7a3096a28dde731fff5a3f05a061345351bb9c  REPORT.md
d532488393bc113dae78fb3a5da3fbf4b175a3da810e997b21f57578ddd56214  TASK.md
be850fe386b43394e1c3058ed15c1b464c9a1912dc0d74914bbfc254bd22651c  build/AuditMajorantRestriction-001.json
8d4bfc5fd601549ba19db84b7d64c01bf5722be57bc027e94941bb782ccf9b7d  build/AuditMajorantRestriction-001.log
acc19be99ddb32cd9fe1cfaeca2a755720a294ab30b043edc20fd00f034f8d62  build/AuditMajorantRestriction-001.source.lean.txt
4fe14966f80b5407de49208b4d3316ba72de73bdee17262adefe0aade1483d06  build/CompactMajorantBridge-001.json
85fff6896347c441c063f57d068fd9a71d97cea0e625a39f53de40285d224faf  build/CompactMajorantBridge-001.log
9ed3ae94d121879461844c66feefe768af40f6d0908be8d4e84a64bb5b79077d  build/CompactMajorantBridge-001.source.lean.txt
28f630eeb398977b24403abca46aef7f262fbb98dea842cfa3b71a6f1b658f36  build/ComplementExtension-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/ComplementExtension-001.log
1ac5411bb5176458ba3870e08e3e830e89dd66a22dac9b50265db5d1986dacd2  build/ComplementExtension-001.source.lean.txt
0628ff6f7875aca2aee23b42d8a5a50372b5cd56284a147380939c830f436eec  build/MajorantRestrictionPlan-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/MajorantRestrictionPlan-001.log
50d9ca91a7ba58722633b7669f117a071b4647d299bc87cd01fbfec1cec4a7f5  build/MajorantRestrictionPlan-001.source.lean.txt
23cecf27497abab8eb9297f28e0a6c96b5c6e8f8cfb021a75720ebd408b5ee27  build/MajorantRestrictionReduction-001.json
307057dcb927df98a671cf5545dfbc7589ba902cbfa4f5ee63d33b3ec307065e  build/MajorantRestrictionReduction-001.log
b0f3f4ed55ff98b64aded135f1328c97e132fcab6942118e3e1332f669668804  build/MajorantRestrictionReduction-001.source.lean.txt
cb3684550beb1bfdc4fcb62e93dbaf887086dde59f0b4cd5a54b9c7ec09a45c3  build/RelativeRepair-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/RelativeRepair-001.log
7b9cf1de8dbb9bdd8729c791860f5d912bde4d387337f9c4700d15ca63f5b4e2  build/RelativeRepair-001.source.lean.txt
fefb6d2ee69a0532a6074045a4895fbb9f65c3646f9b7113508551abe7ff803d  build/RestrictionTopology-001.json
5a53d11c35b7eec7f6388eb3b4e94ccf9a8f0efb1b34359f3b272c40bd96aeb7  build/RestrictionTopology-001.log
f4c507dbe10ba998f42fa0c119c362b6ecbe0741897cf88bbd46252917991ba9  build/RestrictionTopology-001.source.lean.txt
acc19be99ddb32cd9fe1cfaeca2a755720a294ab30b043edc20fd00f034f8d62  dev/probe/AuditMajorantRestriction.lean
9ed3ae94d121879461844c66feefe768af40f6d0908be8d4e84a64bb5b79077d  dev/probe/CompactMajorantBridge.lean
1ac5411bb5176458ba3870e08e3e830e89dd66a22dac9b50265db5d1986dacd2  dev/probe/ComplementExtension.lean
0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18  dev/probe/Imp.lean
b0f3f4ed55ff98b64aded135f1328c97e132fcab6942118e3e1332f669668804  dev/probe/MajorantRestrictionReduction.lean
7b9cf1de8dbb9bdd8729c791860f5d912bde4d387337f9c4700d15ca63f5b4e2  dev/probe/RelativeRepair.lean
f4c507dbe10ba998f42fa0c119c362b6ecbe0741897cf88bbd46252917991ba9  dev/probe/RestrictionTopology.lean
8ef9d304a18eef0473942fe401cd1320133ef3aa813b94f9d9b789d9299ba186  dev/probe/STATUS.txt
3f14bd6dee7e3addb2f501067cbf46a0e564d49f47ed5272a57ed3fa21107ee1  dev/probe/objs/CompactMajorantBridge.olean
47cb73d01d22ec4633fd4235174c076db958c222f094bfc142e2ee49f28b31db  dev/probe/objs/ComplementExtension.olean
cab4a399351485135ce052a2b2a7a511b4c14bafb0cad9fc792916c0bfb7552e  dev/probe/objs/MajorantRestrictionReduction.olean
854e61335665dc325c1c13bbe384af8efda08848a1b50e75269f12191a4a6700  dev/probe/objs/RelativeRepair.olean
88a90ad6463307fc3bc89aedbc376f73fb55ccbc4a2e05a9eb80a9e68eb7c402  dev/probe/objs/RestrictionTopology.olean
2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5  dev/probe/run.py
0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18  dev/probe/runs/001-Imp/Imp.lean.txt
796b2452f1fe9e5a9b2d8ff0df97d053cac75496dc124c35ae00a3ccf21b3e60  dev/probe/runs/001-Imp/log.txt
fbc95b9c0936159642253be63119d107ac8d27a25965f14a64f2e3c43abf0192  dev/probe/runs/002-RestrictionTopology/RestrictionTopology.lean.txt
4f6ee2bad6d60df796b014dcb0040b33c5cf1763edea9e4e747ca026c0454b03  dev/probe/runs/002-RestrictionTopology/log.txt
f4c507dbe10ba998f42fa0c119c362b6ecbe0741897cf88bbd46252917991ba9  dev/probe/runs/003-RestrictionTopology/RestrictionTopology.lean.txt
00eaa57346d437ab0a6bccf89d59111203e71125d9352bbe09c1b5393633076a  dev/probe/runs/003-RestrictionTopology/log.txt
b03388798641b74d107d1a8026bff11a1cf8fadb5ead7420e3ec38f69a3b7048  dev/probe/runs/004-ComplementExtension/ComplementExtension.lean.txt
38ba7564b2b37ce8db17330c23216f23e60fe6b537ce677ffd32570f6ecf8e4e  dev/probe/runs/004-ComplementExtension/log.txt
976b24714074dc7114ba648d19fa1df6bc34e3270036629503f29028a00db9cc  dev/probe/runs/005-ComplementExtension/ComplementExtension.lean.txt
7e2d664ce13be578a1d97fb33c3ed531980d0de924b649a718575218fff07db0  dev/probe/runs/005-ComplementExtension/log.txt
1ac5411bb5176458ba3870e08e3e830e89dd66a22dac9b50265db5d1986dacd2  dev/probe/runs/006-ComplementExtension/ComplementExtension.lean.txt
43bcfd110744f2cd64e6744b1cfc6dbb8e52acca6920f96027dabd22f039ee47  dev/probe/runs/006-ComplementExtension/log.txt
7b9cf1de8dbb9bdd8729c791860f5d912bde4d387337f9c4700d15ca63f5b4e2  dev/probe/runs/007-RelativeRepair/RelativeRepair.lean.txt
e350ef747e4c895c4c38c0318bc97afcc3be923a31c57b3799beadb3b9c00a94  dev/probe/runs/007-RelativeRepair/log.txt
b0f3f4ed55ff98b64aded135f1328c97e132fcab6942118e3e1332f669668804  dev/probe/runs/008-MajorantRestrictionReduction/MajorantRestrictionReduction.lean.txt
1d1a9e996d83d6c20941089904484366e0a36be1915527eabea9b17583d5bc2d  dev/probe/runs/008-MajorantRestrictionReduction/log.txt
9ed3ae94d121879461844c66feefe768af40f6d0908be8d4e84a64bb5b79077d  dev/probe/runs/009-CompactMajorantBridge/CompactMajorantBridge.lean.txt
95750438b777951f9e5a48c520a3a1482efe5b79fd5a2229d24e9754704bc70b  dev/probe/runs/009-CompactMajorantBridge/log.txt
acc19be99ddb32cd9fe1cfaeca2a755720a294ab30b043edc20fd00f034f8d62  dev/probe/runs/010-AuditMajorantRestriction/AuditMajorantRestriction.lean.txt
284f6fce98227b873747841c53da9c83b58d9efcc1acc85aef2379c4a4d876c8  dev/probe/runs/010-AuditMajorantRestriction/log.txt
c380d487b631edfb5d00d7016dee4a7342a8b70428681936458e26ec5046084f  dev/probe/update_handoff.py
d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434  environment/build.py
bd708153dd62078079eeb0636ad48dc92280b53996b10c9f50f6f8d36b3c3325  environment/environment.json
5da77edf8066fe5b9b3c830cfb44a740eef67ac359826a634b2b9807f9ba1e82  objects/AuditMajorantRestriction.olean
7d2646d987a5100ef24768c4342422ce94a034b5d08ced9be5f2869bbdba4b33  objects/CompactMajorantBridge.olean
47cb73d01d22ec4633fd4235174c076db958c222f094bfc142e2ee49f28b31db  objects/ComplementExtension.olean
146296ca50cc318b603a47fba7abb52ea8d9dbcc13b7098278c8c675757ce95c  objects/MajorantRestrictionPlan.olean
5f570ca84d38898140ddb1dde08ea02e85528755239d8be00886def3f65a8583  objects/MajorantRestrictionReduction.olean
854e61335665dc325c1c13bbe384af8efda08848a1b50e75269f12191a4a6700  objects/RelativeRepair.olean
b80be96382b116020372dc6dcc80997504831223c479fd5546aebfd02e4e5f82  objects/RestrictionTopology.olean
acc19be99ddb32cd9fe1cfaeca2a755720a294ab30b043edc20fd00f034f8d62  source/AuditMajorantRestriction.lean
9ed3ae94d121879461844c66feefe768af40f6d0908be8d4e84a64bb5b79077d  source/CompactMajorantBridge.lean
1ac5411bb5176458ba3870e08e3e830e89dd66a22dac9b50265db5d1986dacd2  source/ComplementExtension.lean
50d9ca91a7ba58722633b7669f117a071b4647d299bc87cd01fbfec1cec4a7f5  source/MajorantRestrictionPlan.lean
b0f3f4ed55ff98b64aded135f1328c97e132fcab6942118e3e1332f669668804  source/MajorantRestrictionReduction.lean
7b9cf1de8dbb9bdd8729c791860f5d912bde4d387337f9c4700d15ca63f5b4e2  source/RelativeRepair.lean
f4c507dbe10ba998f42fa0c119c362b6ecbe0741897cf88bbd46252917991ba9  source/RestrictionTopology.lean
```

**Exactly one open statement (Lean):**

```lean
def OrdinaryManifoldMSP : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] [LocallyCompactSpace X]
    (q : X → Y), IsFourManifold X → IsProperMap q → IsQuotientMap q →
    MajorantNearHomeomorphismRel q ∅ →
    ∀ U : Set X, IsOpen U → q ⁻¹' (q '' U) = U →
      MajorantNearHomeomorphismRel (imageRestriction q U) ∅
```

All other planned interfaces have unconditional proofs. `majorantOpenRestriction_of_ordinaryMSP` is a conditional theorem with exactly that one premise; `ordinaryMSP_iff_frozen` confirms equivalence with the frozen target. Ordinary MSP itself remains unproved, and no `_holds : majorantOpenRestrictionTarget` exists. This is a PARTIAL result, not a discharged target.

**Reason and remaining construction:** Freedman 1982 Theorem 7.3 (printed p.420) and its proof p.421 use Edwards–Kirby Theorem 5.1(1) to make the overlap correction G small and fixed on the band frontier. The supplied compact relative Bing criterion and compact-support localization do not supply this controlled manifold deformation. The residual still includes that deformation plus the alternating-exhaustion fusion proof; it has not been reduced formally to a primitive EK statement. No mathematical counterexample to the frozen target was found.

**Failure diagnosis:** one topology probe failed on dependent subtype rewriting and implicit rewriting direction; two extension probes failed on complement-membership coercions and distance symmetry/nonnegativity. All were corrected before official builds. No strike limit was reached; no official build failed.
