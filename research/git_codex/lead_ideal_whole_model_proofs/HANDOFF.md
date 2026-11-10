# LEAD-CX-H10-PROOFS — final handoff

Status: **COMPLETE — all three exact frozen targets proved and official audit PASS.** The lead's exact-type acceptance gate can now consume these objects. Step 3 remains an explicit hypothesis of items 1 and 3; (M) is still open. The whole standard-handle endpoint remains DESIGN-OPEN and is not part of this result.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs`.

## Delivered endpoint proofs

All names are in `Poincare4D.IdealWholeModel`:

| Order | Proof | Exact frozen type | Official receipt | Exit |
|---|---|---|---|---:|
| 1 | `idealCompactAssembly_holds` | `idealCompactAssemblyTarget` | `build/IdealCompactAssembly-001.json` | 0 |
| 2 | `idealAmbientRelation_holds` | `idealAmbientRelationTarget` | `build/IdealAmbientRelation-001.json` | 0 |
| 3 | `idealAmbientLocalization_holds` | `idealAmbientLocalizationTarget` | `build/IdealAmbientLocalization-001.json` | 0 |
| 4 | audit command gate | exact types, frozen origins/hashes, all owned safe/std3, dependencies | `build/AuditIdealWholeModel-001.json` | 0 |

Each endpoint was officially compiled before proceeding to the next item; this handoff was updated after each endpoint. `REPORT.md` explains the statements, construction and retained scope. There is no Theorem 8.1, standard-handle identification, actual Casson-handle comparison, β theorem or §10 threading result here.

## Audit

`AuditIdealWholeModel` THROWS unless all three proof types are syntactically their respective frozen target constants; each target belongs to its original frozen module; resolution selects the exact frozen scope's object path; and the pinned frozen source and object SHA-256 values match. It checks **63 constants**, including generated declarations, in all seven proof modules: no owned axiom, unsafe/partial declaration, implementedBy replacement, or transitive axiom outside `propext`, `Classical.choice`, `Quot.sound`.

The gate traverses dependencies through every owned auxiliary declaration and requires that item 3 consumes items 1 and 2. It also checks item 1's use of the original assembly and that both conditional targets still mention `idealStepThreeTarget`. Audit output:

```text
OWNED_TOTAL 63
EXACT_FROZEN_TYPES_PATHS_HASHES_ALL_OWNED_SAFE_STD3_CONSUMPTION_PASS
```

## Official build ledger

Every module passed official attempt 001. No official failures or watchdog kills occurred. Some logs contain only style/unused-binding lints. Commands: `python3 environment/build.py <Module>` from this scope, using the supplied unchanged environment and 240-second / 8-GiB caps.

| Module / receipt stem | Exit | Peak RSS KiB | Source SHA-256 |
|---|---:|---:|---|
| `AuditIdealWholeModel-001` | 0 | 4119024 | `834d5178b1c302176c478678470b033ab3f0a0a4448ea69aee1cb607ac2a5d46` |
| `IdealAmbientCore-001` | 0 | 3840928 | `7baa362e33826e47ce991bba73ca1b6fd440ebe14e948808d7dbd8079be02278` |
| `IdealAmbientLocalization-001` | 0 | 3836864 | `981885990865694facf12a9473643c3824b84b5385a98eb60eb5ef2b6b76128a` |
| `IdealAmbientRelation-001` | 0 | 3839776 | `b3171d6a7f27d3dda7b9041d8734fa09af41a977f29b0dc83e39b856268ba3a6` |
| `IdealCompactAssembly-001` | 0 | 3810784 | `c87c09c1f3d954ec6aea46bbd724e4ba628e14a3dd8dfa8ddde4a59d9b9861be` |
| `MajorantLocalization-001` | 0 | 3796704 | `4bbf84e81f0e73193667e5fbf691bae4cc7e21997037a69d6ed1726e13f15697` |
| `QuotientComparison-001` | 0 | 1471936 | `b507456d38fc8eb294a0745306baa15f4031c8709b2e04219d95181c1c57d2cd` |
| `SupportedQuotientTopology-001` | 0 | 1992144 | `e2e4bc01a2a0223241afc23a7690a6fa27a231b9cb163c2d48c2e5451ba3aab2` |

All current official source/snapshot/object/log/environment hashes were recomputed and match their receipts. Auxiliary proof modules are `SupportedQuotientTopology`, `QuotientComparison`, `MajorantLocalization`, and `IdealAmbientCore`; all are included in the audit.

## Development probes and failures

Probe commands: `python3 dev/probe/run.py dev/probe/<Module>.lean <Module>.olean`. These are not official evidence. Prepared run 001 predates this proof run; it is preserved unchanged.

| Probe run | Exit | Watchdog kill |
|---|---:|---|
| `001-Imp` | 0 | None |
| `002-IdealAmbientRelation` | 1 | None |
| `003-IdealAmbientRelation` | 0 | None |
| `004-SupportedQuotientTopology` | 1 | None |
| `005-SupportedQuotientTopology` | 0 | None |
| `006-QuotientComparison` | 1 | None |
| `007-IdealAmbientCore` | 1 | None |
| `008-MajorantLocalization` | 0 | None |
| `009-QuotientComparison` | 0 | None |
| `010-IdealAmbientCore` | 0 | None |
| `011-IdealAmbientLocalization` | 1 | None |
| `012-IdealAmbientLocalization` | 0 | None |
| `013-AuditIdealWholeModel` | 0 | None |

The five failed probes were: relation classical decidability and induction at coerced endpoints (002); quotient-normality preimage coercions (004); quotient-comparison function coercions (006); an unavailable comparison object during an early core import (007); and final-module API/coercion names (011). Each corrected probe passed. Elaboration failures can print synthetic `sorry` diagnostics for error recovery; no source contains an admitted proof, and no failed object is accepted as evidence. Each module had at most one failed probe and zero failed official builds, below all strike limits. There were no timeout/RSS kills.

## Boundaries and remaining work

All writes stayed inside this scope, including runner-created objects, snapshots and logs. No frozen source, previous review file, handle-model file, other author's work, environment, toolchain or Git state was changed. No installation, sub-agent, session control or external message was used. Step 3 is explicit, not proved or replaced by (C′). The other author's missing handle definitions are untouched.

The consumer receives a compact conditional assembly theorem, an unconditional ideal relation/support theorem, and a conditional noncompact Ambient localization theorem. The type III cell, actual attaching collar, marked 4D design bridge, actual `CH/{gaps⁺}` identification, β argument and flat framed return still require their separate work.

## SHA-256 of every payload file

The table below hashes every scope file except this handoff and the checksum manifest. This handoff's SHA-256 is recorded in `SHA256SUMS`; that manifest hashes **every other file including this handoff**, excluding only itself to avoid a circular digest. Thus every payload file has a concrete SHA-256. Verify with `shasum -a 256 -c SHA256SUMS` from this scope.

| File | SHA-256 |
|---|---|
| `REPORT.md` | `ae7856161cb1bdf6e3a3b92b4638921815df567426005657e72a28d6605e3772` |
| `build/AuditIdealWholeModel-001.json` | `ab03c399f5a88335893647dd06463d319a8535a60220ee3ae765c8f75f573826` |
| `build/AuditIdealWholeModel-001.log` | `4cf72942010d4c972d40993360e66f246578752649179d11b2e52fe9b812873f` |
| `build/AuditIdealWholeModel-001.source.lean.txt` | `834d5178b1c302176c478678470b033ab3f0a0a4448ea69aee1cb607ac2a5d46` |
| `build/IdealAmbientCore-001.json` | `e8a0edcd14fbbb92f5ded8833bcf1131d4dd0b6cffd5ada72a1813b2d1582900` |
| `build/IdealAmbientCore-001.log` | `2928661b771af58faf6d74db6922764e6e233da60087b0229b18c01ad19f1990` |
| `build/IdealAmbientCore-001.source.lean.txt` | `7baa362e33826e47ce991bba73ca1b6fd440ebe14e948808d7dbd8079be02278` |
| `build/IdealAmbientLocalization-001.json` | `b497a08dde5b4bef90c8a305ff8ef539e93105fccce57007f06669c9f0ef5187` |
| `build/IdealAmbientLocalization-001.log` | `89467e35fd6f3edd47d6650e0285ff9bf5854c414023a35fb7abf6a122beb7b9` |
| `build/IdealAmbientLocalization-001.source.lean.txt` | `981885990865694facf12a9473643c3824b84b5385a98eb60eb5ef2b6b76128a` |
| `build/IdealAmbientRelation-001.json` | `8bc1e5f6763e311987ba9527417f9bb525bca0411a1f471383a49c5b5676d396` |
| `build/IdealAmbientRelation-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/IdealAmbientRelation-001.source.lean.txt` | `b3171d6a7f27d3dda7b9041d8734fa09af41a977f29b0dc83e39b856268ba3a6` |
| `build/IdealCompactAssembly-001.json` | `55a2974c5cff854af5d78e30e29fd5108b7d88bce8cd57b4b46d6cbf42307421` |
| `build/IdealCompactAssembly-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/IdealCompactAssembly-001.source.lean.txt` | `c87c09c1f3d954ec6aea46bbd724e4ba628e14a3dd8dfa8ddde4a59d9b9861be` |
| `build/MajorantLocalization-001.json` | `fcee48f8f1264a5c35835fd2dc0d02b719283581325e4db30585b3336e815de8` |
| `build/MajorantLocalization-001.log` | `0678743a4d608aea49568c2de8b04a544baa998e332a10d2d95d3c79d29eabb9` |
| `build/MajorantLocalization-001.source.lean.txt` | `4bbf84e81f0e73193667e5fbf691bae4cc7e21997037a69d6ed1726e13f15697` |
| `build/QuotientComparison-001.json` | `0fd76e4bfc80754f50707ed8808c4745abeab869b314bb94b6b61d116a6e8c0d` |
| `build/QuotientComparison-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/QuotientComparison-001.source.lean.txt` | `b507456d38fc8eb294a0745306baa15f4031c8709b2e04219d95181c1c57d2cd` |
| `build/SupportedQuotientTopology-001.json` | `b459b7a61a39182de7cf344b1283c0102eefdef2cdabdff8417d8332b004c8b2` |
| `build/SupportedQuotientTopology-001.log` | `b09201acd0f58f4493ebd14022b76419dab30390c00d28d59f8bc6f6ec8e56f1` |
| `build/SupportedQuotientTopology-001.source.lean.txt` | `e2e4bc01a2a0223241afc23a7690a6fa27a231b9cb163c2d48c2e5451ba3aab2` |
| `dev/probe/AuditIdealWholeModel.lean` | `834d5178b1c302176c478678470b033ab3f0a0a4448ea69aee1cb607ac2a5d46` |
| `dev/probe/IdealAmbientCore.lean` | `7baa362e33826e47ce991bba73ca1b6fd440ebe14e948808d7dbd8079be02278` |
| `dev/probe/IdealAmbientLocalization.lean` | `981885990865694facf12a9473643c3824b84b5385a98eb60eb5ef2b6b76128a` |
| `dev/probe/IdealAmbientRelation.lean` | `b3171d6a7f27d3dda7b9041d8734fa09af41a977f29b0dc83e39b856268ba3a6` |
| `dev/probe/Imp.lean` | `6450e4c814104956bc0dc855dc4a336667ad1d15e0851d6d888265d88f1c9de1` |
| `dev/probe/MajorantLocalization.lean` | `4bbf84e81f0e73193667e5fbf691bae4cc7e21997037a69d6ed1726e13f15697` |
| `dev/probe/QuotientComparison.lean` | `b507456d38fc8eb294a0745306baa15f4031c8709b2e04219d95181c1c57d2cd` |
| `dev/probe/SupportedQuotientTopology.lean` | `e2e4bc01a2a0223241afc23a7690a6fa27a231b9cb163c2d48c2e5451ba3aab2` |
| `dev/probe/objs/AuditIdealWholeModel.olean` | `ff278bd3ee4a4458661856ff546b226e02e0449102a3fa00ff915792ba0c4be6` |
| `dev/probe/objs/IdealAmbientCore.olean` | `c1fc39ab25f713b1618ec119ea8a025a99b1e61440dc37616018ae9527bece96` |
| `dev/probe/objs/IdealAmbientLocalization.olean` | `5ed4d954293909e1ce98c781c6aa9ab99f1ef6365fe5ea43d2e0fd4ed11f01ec` |
| `dev/probe/objs/IdealAmbientRelation.olean` | `b397d214925564948db9b73c9341c9278eddc233391005f28edffa8c12a78cb9` |
| `dev/probe/objs/MajorantLocalization.olean` | `91ee3fbe0f896e0604d506ee2403e22b490e2cfb36ac02c2d6f4b7b4b16136f6` |
| `dev/probe/objs/QuotientComparison.olean` | `8d70911e0193b3f54790d6f66612d9e0d1aae67693e27c4e268892d3817bd627` |
| `dev/probe/objs/SupportedQuotientTopology.olean` | `5b656ed07b4812f6ade478af4841b54cf95f4be03623c2068ced7ffe983235a6` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |
| `dev/probe/runs/001-Imp/Imp.lean.txt` | `6450e4c814104956bc0dc855dc4a336667ad1d15e0851d6d888265d88f1c9de1` |
| `dev/probe/runs/001-Imp/log.txt` | `3261a3b3bd57a93ea6967a0c345343e4e8b6e5ff9e5edb16d144f9bcebbe335e` |
| `dev/probe/runs/002-IdealAmbientRelation/IdealAmbientRelation.lean.txt` | `344171b7d17694daf0bf7140258b0825bb7b32c61af57935c1135833d20c34af` |
| `dev/probe/runs/002-IdealAmbientRelation/log.txt` | `3f2272489e4ddf52818476175854cf8cbbc97e73863365837dd6e9b85b5e1e64` |
| `dev/probe/runs/003-IdealAmbientRelation/IdealAmbientRelation.lean.txt` | `b3171d6a7f27d3dda7b9041d8734fa09af41a977f29b0dc83e39b856268ba3a6` |
| `dev/probe/runs/003-IdealAmbientRelation/log.txt` | `bdfacf65a3b87db9b2ded15759a0a170787d0758495e2d734a0dd8fd91b70dca` |
| `dev/probe/runs/004-SupportedQuotientTopology/SupportedQuotientTopology.lean.txt` | `42f74bef7922cd92e6ddb0125a48fcc1f67f8604c894e1a011c63021fb269522` |
| `dev/probe/runs/004-SupportedQuotientTopology/log.txt` | `b2a57eeafba5986a92bf239d42915ff7dbc0f19473ac3bd2bd7c7815be299110` |
| `dev/probe/runs/005-SupportedQuotientTopology/SupportedQuotientTopology.lean.txt` | `e2e4bc01a2a0223241afc23a7690a6fa27a231b9cb163c2d48c2e5451ba3aab2` |
| `dev/probe/runs/005-SupportedQuotientTopology/log.txt` | `8a6c59e493a53f80a6842404110300ec5f5dabc85f0e9378fa2b5c31ba891e38` |
| `dev/probe/runs/006-QuotientComparison/QuotientComparison.lean.txt` | `469f85bd8e339b0d847416cda9ed9abbfecacffde0929f68eff9c30b67aac864` |
| `dev/probe/runs/006-QuotientComparison/log.txt` | `d592439fee178c1cf97b33a75e8ec30ee82395c39857bd0132473aa38dcb9e10` |
| `dev/probe/runs/007-IdealAmbientCore/IdealAmbientCore.lean.txt` | `7baa362e33826e47ce991bba73ca1b6fd440ebe14e948808d7dbd8079be02278` |
| `dev/probe/runs/007-IdealAmbientCore/log.txt` | `458ccd3c019e0f370194ddbdaef95a99d441cd26794330dc5bd7f44778a75fcf` |
| `dev/probe/runs/008-MajorantLocalization/MajorantLocalization.lean.txt` | `4bbf84e81f0e73193667e5fbf691bae4cc7e21997037a69d6ed1726e13f15697` |
| `dev/probe/runs/008-MajorantLocalization/log.txt` | `517cf3ba1e3ccfd3a23e98e62f6cbb0956017ecb8cacaad878288b80d687d221` |
| `dev/probe/runs/009-QuotientComparison/QuotientComparison.lean.txt` | `b507456d38fc8eb294a0745306baa15f4031c8709b2e04219d95181c1c57d2cd` |
| `dev/probe/runs/009-QuotientComparison/log.txt` | `e2a4baa225fff272845a465dc17a6d436ed9c131cc7ec2fd030e1a82722ed9fc` |
| `dev/probe/runs/010-IdealAmbientCore/IdealAmbientCore.lean.txt` | `7baa362e33826e47ce991bba73ca1b6fd440ebe14e948808d7dbd8079be02278` |
| `dev/probe/runs/010-IdealAmbientCore/log.txt` | `81560cea4d12272b64a4918ff9aee995ffa30f64040bf281875a28fecb8a8378` |
| `dev/probe/runs/011-IdealAmbientLocalization/IdealAmbientLocalization.lean.txt` | `a5f58eca6b6908cf66d26be2026ffaef9f44888c1ed613773d4d1d0029650ede` |
| `dev/probe/runs/011-IdealAmbientLocalization/log.txt` | `14bb5e018a6018f894c5737c6e5c4b9816b0a493a672e4700fb9d0b22ab683cb` |
| `dev/probe/runs/012-IdealAmbientLocalization/IdealAmbientLocalization.lean.txt` | `981885990865694facf12a9473643c3824b84b5385a98eb60eb5ef2b6b76128a` |
| `dev/probe/runs/012-IdealAmbientLocalization/log.txt` | `3f5c32c960d5e677664987b8bfcc8863bcb925f6a5332568131d060623b14398` |
| `dev/probe/runs/013-AuditIdealWholeModel/AuditIdealWholeModel.lean.txt` | `834d5178b1c302176c478678470b033ab3f0a0a4448ea69aee1cb607ac2a5d46` |
| `dev/probe/runs/013-AuditIdealWholeModel/log.txt` | `5c97f3b2c55251e261d3e55aeb859ae7a6cea630ad7562bb1470fe53c2655725` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `environment/environment.json` | `db0bad77562a60c8ce430b9f215f07da5601fbcd14830bca9900540d3d6d2f5f` |
| `objects/AuditIdealWholeModel.olean` | `ff278bd3ee4a4458661856ff546b226e02e0449102a3fa00ff915792ba0c4be6` |
| `objects/IdealAmbientCore.olean` | `3fd2e2bf70c53a76b00fc9e1ba8401a57a3a9acb82388d45ed229062908c9d61` |
| `objects/IdealAmbientLocalization.olean` | `2f43100cf92f267f3114a0e5471353844f22773099acb406db8700a4b4d5a059` |
| `objects/IdealAmbientRelation.olean` | `b397d214925564948db9b73c9341c9278eddc233391005f28edffa8c12a78cb9` |
| `objects/IdealCompactAssembly.olean` | `d28910db8393a9d9188704386b0146570e53757817f0d34dfec610b1a4bb5ae4` |
| `objects/MajorantLocalization.olean` | `8170f2dfcfdd35d9b81c01bf78c281d5f04186f7c8a9039e71eec7e6cbd12645` |
| `objects/QuotientComparison.olean` | `8d70911e0193b3f54790d6f66612d9e0d1aae67693e27c4e268892d3817bd627` |
| `objects/SupportedQuotientTopology.olean` | `d4f88e52b42e56e64577471d4bc3b9711d6c3b46d38d24cc73c60ec8b4451b1c` |
| `source/AuditIdealWholeModel.lean` | `834d5178b1c302176c478678470b033ab3f0a0a4448ea69aee1cb607ac2a5d46` |
| `source/IdealAmbientCore.lean` | `7baa362e33826e47ce991bba73ca1b6fd440ebe14e948808d7dbd8079be02278` |
| `source/IdealAmbientLocalization.lean` | `981885990865694facf12a9473643c3824b84b5385a98eb60eb5ef2b6b76128a` |
| `source/IdealAmbientRelation.lean` | `b3171d6a7f27d3dda7b9041d8734fa09af41a977f29b0dc83e39b856268ba3a6` |
| `source/IdealCompactAssembly.lean` | `c87c09c1f3d954ec6aea46bbd724e4ba628e14a3dd8dfa8ddde4a59d9b9861be` |
| `source/MajorantLocalization.lean` | `4bbf84e81f0e73193667e5fbf691bae4cc7e21997037a69d6ed1726e13f15697` |
| `source/QuotientComparison.lean` | `b507456d38fc8eb294a0745306baa15f4031c8709b2e04219d95181c1c57d2cd` |
| `source/SupportedQuotientTopology.lean` | `e2e4bc01a2a0223241afc23a7690a6fa27a231b9cb163c2d48c2e5451ba3aab2` |
