# LEAD-CX-OB-GLUING — final handoff

Status: **DONE**. Both exact frozen targets are proved and the official all-owned audit passed. The original theorem remains **INCOMPLETE**.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_handle_majorant_gluing`.

## Endpoint proofs and audit

Namespace: `Poincare4D.IdealHandleModel`.

| Delivered proof / gate | Exact target | Official receipt | Exit |
|---|---|---|---:|
| `majorantTransport_holds` | `majorantTransportTarget` | `build/MajorantTransport-001.json` | 0 |
| `annularCollarGluing_holds` | `annularCollarGluingTarget` | `build/AnnularCollarGluing-001.json` | 0 |
| `AuditMajorantGluing` | exact types, origins/hashes, all owned safe/std3 | `build/AuditMajorantGluing-001.json` | 0 |

Transport was officially compiled before development of collar gluing. This handoff was updated after each endpoint's official success. `REPORT.md` gives the construction and scope in detail.

The audit enumerates **17 constants**, including generated declarations, across all four proof modules. It throws on an owned axiom, unsafe/partial declaration, implementedBy replacement, or a transitive axiom outside `propext`, `Classical.choice`, `Quot.sound`. It throws unless each endpoint type is syntactically its frozen `mkConst`, the targets originate in `IdealHandleTargets`, that object resolves in the frozen scope, and frozen source/object SHA-256 values match. Official output includes:

```text
OWNED_TOTAL 17
EXACT_FROZEN_TYPES_ORIGINS_HASHES_ALL_OWNED_SAFE_STD3_PASS
```

## Construction and retained boundary

Transport proves continuity of q from constant-error approximants and uses distance from its graph to a closed bad-pair set to select a continuous positive source tolerance. No uniform continuity of the target coordinate change is assumed.

Gluing selects both source distance-to-frontier and target distance-to-frontier error controls. The pasted map is continuous and closed. Its central fibre is unchanged, and its restriction off that fibre is bijective, hence a homeomorphism by the closed-map criterion. The exact handle cover, annular saturation and collar injectivity give singleton fibres in the exterior. The protected fixed-set and majorant error equations are preserved.

No shrinking construction or source-manifold lemma was required. No unresolved Mathlib-level leaf remains as an intermediate assumption. These results are not Theorem 8.1, the whole ideal handle theorem, Step 3, an actual Casson-handle comparison, a β theorem, or the §10 threading/return contract.

## Official build receipts and failure counts

All official commands: `python3 environment/build.py <Module>` from this scope, under the supplied unchanged environment and caps (240 seconds / 8 GiB). Every official attempt is 001, exit 0. There are **zero failed official builds** and no watchdog kills. A few successful logs contain only style/unused-binding lints.

| Module / receipt stem | Exit | Official failures | Failed probes | Peak RSS KiB | Source SHA-256 |
|---|---:|---:|---:|---:|---|
| `AnnularCollarGluing-001` | 0 | 0 | 1 | 3798064 | `c7e326c590e193d63a3afd7571c5417fa5fd34df55df37ebe2e0a9cab1aa494e` |
| `AuditMajorantGluing-001` | 0 | 0 | 0 | 4092608 | `0c775aab5986a46bfae841a0b5dfb59e2c70d16ddc35db60ef29856147395af5` |
| `ControlledPaste-001` | 0 | 0 | 1 | 3836912 | `fceb3391770250c96154fc76df4bcb91a715e96ecf3a19de3deaebe435f1f100` |
| `MajorantTransport-001` | 0 | 0 | 0 | 3821088 | `468bba871edc5bcce54fcc3ec83416701f2dad80f27f39fde19f27b84c05adbf` |
| `PuncturedGluing-001` | 0 | 0 | 3 | 3803696 | `d85fd0b38715b8f403606d43efc94f09f4c61f6999fff9db393a4bd0d4d168eb` |

All current source, official snapshot, object, log and environment hashes were independently recomputed and agree with their official receipts.

## Probe ledger

Commands: `python3 dev/probe/run.py dev/probe/<Module>.lean [<Module>.olean]`. Scratch and its runner archive are development records, not official evidence.

| Run | Exit | Watchdog kill |
|---|---:|---|
| `001-Imp` | 0 | None |
| `002-MajorantTransport` | 0 | None |
| `003-ControlledPaste` | 1 | None |
| `004-ControlledPaste` | 0 | None |
| `005-PuncturedGluing` | 1 | None |
| `006-PuncturedGluing` | 1 | None |
| `007-PuncturedGluing` | 1 | None |
| `008-AnnularCollarGluing` | 1 | None |
| `009-PuncturedGluing` | 0 | None |
| `010-AnnularCollarGluing` | 0 | None |
| `011-AuditMajorantGluing` | 0 | None |

The five failures were: ControlledPaste 003, restriction API/coercions; PuncturedGluing 005–007, subtype equality and equality transport across a local map definition; AnnularCollarGluing 008, an early import before its helper object existed. Corrected runs 004, 009 and 010 passed. Transport and audit had zero failed probes. Every module is below the three-failed-official / fifteen-failed-probe stop rule. No cap was raised or hit.

## Boundaries

Only this assigned scope was written, including its runner-created objects, logs and receipts. Frozen handle statements and sanity files, the previous Ambient/review scopes, other authors' work, environment/configuration and Git state were not edited. No install, sub-agent, session control or external message was used. The frozen handle source manifest was checked successfully before delivery; the audit also pins the exact target source and object bytes.

## Leaf lemmas for a weak prover

None outstanding. All error-control, continuity, closedness and punctured-extension lemmas used by the endpoints were proved and audited in this scope.

## SHA-256 file ledger

The following table hashes every payload file except `HANDOFF.md` and `SHA256SUMS`. The checksum manifest hashes every other file, **including this handoff**, excluding only itself to avoid a circular digest. This handoff's concrete hash is therefore in `SHA256SUMS`. Verify all payloads with `shasum -a 256 -c SHA256SUMS`.

| File | SHA-256 |
|---|---|
| `REPORT.md` | `78274374a29875d06a81cb572f182084d4b91e4e840249df7e4be0c65419e69d` |
| `TASK.md` | `bff636cd6ad62400af7e2581ae68bed19dc4cc2dfdbeb9ab61f96dd23885ce0a` |
| `build/AnnularCollarGluing-001.json` | `c88785fa9325b13126097e6533ac354b9c2b0c7b201400efc159c338cb701a63` |
| `build/AnnularCollarGluing-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/AnnularCollarGluing-001.source.lean.txt` | `c7e326c590e193d63a3afd7571c5417fa5fd34df55df37ebe2e0a9cab1aa494e` |
| `build/AuditMajorantGluing-001.json` | `0330d42d0c5f16feaaaef2a63b3879889dfa8500779b52bd925da3e751bc0ad1` |
| `build/AuditMajorantGluing-001.log` | `4c5b251a292b282bc7b6a4db8affa51ea9dd1e8bd89eadfcf173386450474815` |
| `build/AuditMajorantGluing-001.source.lean.txt` | `0c775aab5986a46bfae841a0b5dfb59e2c70d16ddc35db60ef29856147395af5` |
| `build/ControlledPaste-001.json` | `544a94df8307d8ddd3cc2f167b8e20c73d18b88f43924429c74af7ffaf2db168` |
| `build/ControlledPaste-001.log` | `22ba48fbb141fe3fc83010c26a21b1989a914f1e8a2a0304be23a67c7eedf18d` |
| `build/ControlledPaste-001.source.lean.txt` | `fceb3391770250c96154fc76df4bcb91a715e96ecf3a19de3deaebe435f1f100` |
| `build/MajorantTransport-001.json` | `58f669e28abfd6dda5f482739100770651a2fb0ad777c23bd557ce704fd663e5` |
| `build/MajorantTransport-001.log` | `1426a4eb2ce66092c2c66831eb998af52e21c2d2c61ba2f61ff8566611cab43a` |
| `build/MajorantTransport-001.source.lean.txt` | `468bba871edc5bcce54fcc3ec83416701f2dad80f27f39fde19f27b84c05adbf` |
| `build/PuncturedGluing-001.json` | `d8cfa46ce8a541f8f3d910349754f6dfb8a6761c8ffa20fd34ce44b90c05be6d` |
| `build/PuncturedGluing-001.log` | `1f064d1fd255a990fa29740ffceccfbb95db7532a57d68fbc4cdf499ab42225f` |
| `build/PuncturedGluing-001.source.lean.txt` | `d85fd0b38715b8f403606d43efc94f09f4c61f6999fff9db393a4bd0d4d168eb` |
| `dev/probe/AnnularCollarGluing.lean` | `c7e326c590e193d63a3afd7571c5417fa5fd34df55df37ebe2e0a9cab1aa494e` |
| `dev/probe/AuditMajorantGluing.lean` | `0c775aab5986a46bfae841a0b5dfb59e2c70d16ddc35db60ef29856147395af5` |
| `dev/probe/ControlledPaste.lean` | `fceb3391770250c96154fc76df4bcb91a715e96ecf3a19de3deaebe435f1f100` |
| `dev/probe/Imp.lean` | `0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18` |
| `dev/probe/MajorantTransport.lean` | `468bba871edc5bcce54fcc3ec83416701f2dad80f27f39fde19f27b84c05adbf` |
| `dev/probe/PuncturedGluing.lean` | `d85fd0b38715b8f403606d43efc94f09f4c61f6999fff9db393a4bd0d4d168eb` |
| `dev/probe/objs/AnnularCollarGluing.olean` | `6d41fd8b727b28f09021bf5f7551da3995166f45b14633cbdf07b6f1847a8ece` |
| `dev/probe/objs/AuditMajorantGluing.olean` | `71bdc1d793f7ad71b27700ec06059f5fef7b4143b1fde367c70783c21da726cc` |
| `dev/probe/objs/ControlledPaste.olean` | `9720cca354c37cdd35771689b1fd06e0f419e90e48b708f0edecfeb50a6ed404` |
| `dev/probe/objs/MajorantTransport.olean` | `7b56b87258133707a651537ad39ee0aeca665ad70843ebec86256490594b3a39` |
| `dev/probe/objs/PuncturedGluing.olean` | `9122b9d08fac0764bc68a9b73e0e9cdb301d3d2aab770dcca04048a297a511dc` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |
| `dev/probe/runs/001-Imp/Imp.lean.txt` | `0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18` |
| `dev/probe/runs/001-Imp/log.txt` | `3a981d29988780c7204919eae17990ebecd807772d0fd60518283173c376e4c2` |
| `dev/probe/runs/002-MajorantTransport/MajorantTransport.lean.txt` | `468bba871edc5bcce54fcc3ec83416701f2dad80f27f39fde19f27b84c05adbf` |
| `dev/probe/runs/002-MajorantTransport/log.txt` | `36fb0d91eb3d46c244d325fe327d92087edaa92ad9fd208c341b024cc1cba554` |
| `dev/probe/runs/003-ControlledPaste/ControlledPaste.lean.txt` | `21457e2f70123bca75c8b5a7d683a9f65f3b7ca06967a7b535bbabdb40b9250b` |
| `dev/probe/runs/003-ControlledPaste/log.txt` | `f9997f5d9a27f5d2edb253d4a4ad7d49d9c9e8411f7e0ec925bf5d33c473f093` |
| `dev/probe/runs/004-ControlledPaste/ControlledPaste.lean.txt` | `fceb3391770250c96154fc76df4bcb91a715e96ecf3a19de3deaebe435f1f100` |
| `dev/probe/runs/004-ControlledPaste/log.txt` | `fa8582a9bc9d32173d705b2436b4935c0a21af20ace93a2a46c75982945ebdf1` |
| `dev/probe/runs/005-PuncturedGluing/PuncturedGluing.lean.txt` | `3638fba3e788fa702187992b19878220dcd27520bd20a6586b021ea28e1d7bb5` |
| `dev/probe/runs/005-PuncturedGluing/log.txt` | `17bf2421e7160b1d92124fbbfa91b9b8f52f3e226e38d83b914b58db82767cff` |
| `dev/probe/runs/006-PuncturedGluing/PuncturedGluing.lean.txt` | `11f7fad9de45fd4f82a27bb7bd13d4ffa1efb30fd1db7b19d16bf36feb703d82` |
| `dev/probe/runs/006-PuncturedGluing/log.txt` | `51bc0f7616f1fb7f55bbad145b6b1dce6d1e4fff525c7707bf37b9a8ec8da041` |
| `dev/probe/runs/007-PuncturedGluing/PuncturedGluing.lean.txt` | `06c2c10be7b0feb33759cd0505d9b35a1f710080067a0b0f24d067e2e1338951` |
| `dev/probe/runs/007-PuncturedGluing/log.txt` | `5b5876ace20f4fec8974f3fbfdfd9ab6df5f531c8a2b730d09f4ffc5243d0b85` |
| `dev/probe/runs/008-AnnularCollarGluing/AnnularCollarGluing.lean.txt` | `c7e326c590e193d63a3afd7571c5417fa5fd34df55df37ebe2e0a9cab1aa494e` |
| `dev/probe/runs/008-AnnularCollarGluing/log.txt` | `4ba3c827b77d834b4556713daa8f541d6e3929fee8dcf684252841e7f63717d6` |
| `dev/probe/runs/009-PuncturedGluing/PuncturedGluing.lean.txt` | `d85fd0b38715b8f403606d43efc94f09f4c61f6999fff9db393a4bd0d4d168eb` |
| `dev/probe/runs/009-PuncturedGluing/log.txt` | `e3625b7819457687408fc59febe67cc6a7ce34c932ae8d8e5938bd8758d11d91` |
| `dev/probe/runs/010-AnnularCollarGluing/AnnularCollarGluing.lean.txt` | `c7e326c590e193d63a3afd7571c5417fa5fd34df55df37ebe2e0a9cab1aa494e` |
| `dev/probe/runs/010-AnnularCollarGluing/log.txt` | `6ea76421f9b55b745888e5ee3965e8f1ca96fa57c88ac6e60b39b3ba68562920` |
| `dev/probe/runs/011-AuditMajorantGluing/AuditMajorantGluing.lean.txt` | `0c775aab5986a46bfae841a0b5dfb59e2c70d16ddc35db60ef29856147395af5` |
| `dev/probe/runs/011-AuditMajorantGluing/log.txt` | `02e9cc046b81eb78b5934fdbf5f26ac7035d5ad4bdbdb8b4cb830d3876f648b1` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `environment/environment.json` | `cffe43db0fdad6e6ad054b856094ed2797a49ff011eef3c8e69bf6c49e912e88` |
| `objects/AnnularCollarGluing.olean` | `6d41fd8b727b28f09021bf5f7551da3995166f45b14633cbdf07b6f1847a8ece` |
| `objects/AuditMajorantGluing.olean` | `71bdc1d793f7ad71b27700ec06059f5fef7b4143b1fde367c70783c21da726cc` |
| `objects/ControlledPaste.olean` | `b81fab38f44b45874c3b03bae5d6c29ac3b8ff7f944c802d393eb8d06d58fdb2` |
| `objects/MajorantTransport.olean` | `85a3facab43d5eb42bfeba99150dfcb09ece106882004d981bd71d87dd6b26df` |
| `objects/PuncturedGluing.olean` | `743b958d75ee14d501f93f4bf4b10e77b0ab4274b71527090d3c5d0a56967e2d` |
| `source/AnnularCollarGluing.lean` | `c7e326c590e193d63a3afd7571c5417fa5fd34df55df37ebe2e0a9cab1aa494e` |
| `source/AuditMajorantGluing.lean` | `0c775aab5986a46bfae841a0b5dfb59e2c70d16ddc35db60ef29856147395af5` |
| `source/ControlledPaste.lean` | `fceb3391770250c96154fc76df4bcb91a715e96ecf3a19de3deaebe435f1f100` |
| `source/MajorantTransport.lean` | `468bba871edc5bcce54fcc3ec83416701f2dad80f27f39fde19f27b84c05adbf` |
| `source/PuncturedGluing.lean` | `d85fd0b38715b8f403606d43efc94f09f4c61f6999fff9db393a4bd0d4d168eb` |
