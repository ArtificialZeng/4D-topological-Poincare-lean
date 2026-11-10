# LEAD-CX-Q1 handoff

Status: DONE

Raw supplier, full literal consumer, throwing audit and evidence binder are complete. Author verification only; independent lead review pending. The original 4D topological Poincaré theorem is INCOMPLETE. No CX-Q2 work, Git mutation, external write, dependency rebuild or environment repair occurred.

The 27 pre-existing files are byte-identical to the initial manifest. Ambient and Transport remain unchanged, uncommitted WIP for the lead to commit alongside this delivery. Their source hashes are:

- `source/OriginalAccumulatedSphereQtMatchedWindowAmbient.lean` — `82cb323d121be88836efde4c6da2d23804b87849f204b4940be70916ec9b0069`
- `source/OriginalAccumulatedSphereQtMatchedWindowTransport.lean` — `c9721c58320b81d595c6ab3df301d1c97d91f11336c8f3e2359468cd6304c4b3`

## Official receipts

| Receipt | Exit | Peak GiB |
|---|---:|---:|
| [OriginalAccumulatedSphereQtMatchedWindowAmbient-001](build/OriginalAccumulatedSphereQtMatchedWindowAmbient-001.json) | 0 | 4.609 |
| [OriginalAccumulatedSphereQtMatchedWindowAudit-001](build/OriginalAccumulatedSphereQtMatchedWindowAudit-001.json) | 0 | 4.576 |
| [OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001](build/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.json) | 0 | 4.631 |
| [OriginalAccumulatedSphereQtMatchedWindowAuditContract-001](build/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.json) | 0 | 4.599 |
| [OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001](build/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.json) | 0 | 5.143 |
| [OriginalAccumulatedSphereQtMatchedWindowCore-001](build/OriginalAccumulatedSphereQtMatchedWindowCore-001.json) | 0 | 4.801 |
| [OriginalAccumulatedSphereQtMatchedWindowLiteral-001](build/OriginalAccumulatedSphereQtMatchedWindowLiteral-001.json) | 0 | 4.644 |
| [OriginalAccumulatedSphereQtMatchedWindowMain-001](build/OriginalAccumulatedSphereQtMatchedWindowMain-001.json) | 0 | 4.648 |
| [OriginalAccumulatedSphereQtMatchedWindowTarget-001](build/OriginalAccumulatedSphereQtMatchedWindowTarget-001.json) | 0 | 4.635 |
| [OriginalAccumulatedSphereQtMatchedWindowTransport-001](build/OriginalAccumulatedSphereQtMatchedWindowTransport-001.json) | 1 | 4.611 |
| [OriginalAccumulatedSphereQtMatchedWindowTransport-002](build/OriginalAccumulatedSphereQtMatchedWindowTransport-002.json) | 0 | 4.610 |

Official failed builds per module, including historical Transport-001: `{"OriginalAccumulatedSphereQtMatchedWindowTarget": 0, "OriginalAccumulatedSphereQtMatchedWindowLiteral": 0, "OriginalAccumulatedSphereQtMatchedWindowAmbient": 0, "OriginalAccumulatedSphereQtMatchedWindowTransport": 1, "OriginalAccumulatedSphereQtMatchedWindowCore": 0, "OriginalAccumulatedSphereQtMatchedWindowMain": 0, "OriginalAccumulatedSphereQtMatchedWindowAuditOwned": 0, "OriginalAccumulatedSphereQtMatchedWindowAuditContract": 0, "OriginalAccumulatedSphereQtMatchedWindowAuditConsumption": 0, "OriginalAccumulatedSphereQtMatchedWindowAudit": 0}`.

Failed probes per module: `{"OriginalAccumulatedSphereQtMatchedWindowAudit": 2, "OriginalAccumulatedSphereQtMatchedWindowCore": 3}`. Every failed attempt and its diagnosis is recorded in REPORT.md and retained evidence. No stop threshold was reached.

Open review points: exact same γ/B/U/A₂ discipline and mathematical scope; independent source semantics and acceptance; lead-owned Git commit/integration. There is no reported mathematical obstruction within this frozen target. This packet is one bridge of stage C, not the original theorem or a finite-iteration theorem.

## All files added in this run (SHA-256)

No initially existing file changed. Probe drafts include the failed snapshots as well as the final passing sources. The following list covers every new file other than this self-referential handoff and its checksum sidecar. `HANDOFF.sha256` records this handoff's final hash.

- `REPORT.md` — `aae3c43070ae5b8fe2bd811e1923587ae153203d5038b02d0d6924378dc14a72`
- `VERIFICATION.json` — `3cb91445f7128a9fc9105c606ef04935a6cc663aace9e5fa8b149ce8a72f796a`
- `build/OriginalAccumulatedSphereQtMatchedWindowAudit-001.json` — `ceb21c8b79c0f0ecda689874407f644c03558a646ff060bd013d9dbaf88368ae`
- `build/OriginalAccumulatedSphereQtMatchedWindowAudit-001.log` — `f4c67e740772c46612075256c929e02f33aadd86a3593575dad5418381e106b8`
- `build/OriginalAccumulatedSphereQtMatchedWindowAudit-001.source.lean.txt` — `c18dc55698b7c01d1bd564e7a6a195f07c0e6e285ee0ac5d375d70b6f4559fb9`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.json` — `8a9df6096bb378efd4f1db135b4f18d8278f0948332019c4ca77a207f3583c95`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.log` — `c10a1603e918946c7d3ec0dadf88cc7e8c3bdbabe798743f054173795ba95ee6`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.source.lean.txt` — `8632faae814e14948429304e2255fa109545f5a91890cf52b142a49ef73b1228`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.json` — `8d6647539150ce0bdc23853678c53aad4ee185dc2c6057d53e4eeec82f0ad002`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.log` — `651f2839aeb37612f62b9483f41f9f360cb10db979f839b2f824d9ac91245d58`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.source.lean.txt` — `9ce42ef75372a87040a1ddec08c034192db4325464a28fce1159a2ec14ce6296`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.json` — `511a8f6d5732ec5416740866d6c5ee4246a44f5d4bfbd790d161e5567fbb231c`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.log` — `f6ba77361fd467e8d80bde5a77aa652bee88a96ff48aff81fe36c0ead0311cb7`
- `build/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.source.lean.txt` — `89fc21d8f3f2bcd1733eed9cbdaccddbc969634a66c88c0c41d4e0e9f975a6de`
- `build/OriginalAccumulatedSphereQtMatchedWindowCore-001.json` — `3d65e09896036626b1c3b3153284cc0fe8690a2d88d19288af3a3c28dd54a6d6`
- `build/OriginalAccumulatedSphereQtMatchedWindowCore-001.log` — `ec8f6d7528a6fb3b264dd7c3117ecc61de532aabc5aa9b490aabc56b4277f29e`
- `build/OriginalAccumulatedSphereQtMatchedWindowCore-001.source.lean.txt` — `ed07d99bfdc110b8fb16935c911ac698e2e72827f3505f5367b226de593ed3df`
- `build/OriginalAccumulatedSphereQtMatchedWindowMain-001.json` — `d43c748cb484f79b36c4718fef073a7d1c6657d7ae57918c0d68fd4ec84040d8`
- `build/OriginalAccumulatedSphereQtMatchedWindowMain-001.log` — `b18ee092f82ccc5cb4299699dabd3e34f8f82ed52e6c42959891d8d1bbeeab84`
- `build/OriginalAccumulatedSphereQtMatchedWindowMain-001.source.lean.txt` — `77f4c0ae12f8b5b9051de8d90beb2b89a2dab4d50b70ff5a0166249817ca540c`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-001.json` — `4f91651147482502734c18285f3733060dfe67ae648fc0ebf97f59893a1e8004`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-001.log` — `358790117f106f20b886a08f340118019f75a1e41d6af26d035edbc34791af1f`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-001.source.lean.txt` — `5688cda94cef95c38419a3954a18b1a0517b5337f4905c57e51ccb07fc127a71`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-002.json` — `e375f6d2843d6bb1b9b73dd77a937e1da94ec6c63690b0b48eb2bb430dca1a99`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-002.log` — `cca749bfd767bd7a83744ceecdd56d5394388b574918564f4bf0692a3038e3b9`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-002.source.lean.txt` — `9129aeedd8d0fe751a5c38fe2028710758168516a59a815631cccf6cd49209cc`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-003.json` — `8922fa1ef6e44443739cae84ef182d87c14c455c4af98a4a312e459ff93ebe3f`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-003.log` — `f4c67e740772c46612075256c929e02f33aadd86a3593575dad5418381e106b8`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-003.olean` — `afed055935aebc902aecca72caa20bf5eafa8afda04945e61e7a7df3e4e81b61`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit-003.source.lean.txt` — `c18dc55698b7c01d1bd564e7a6a195f07c0e6e285ee0ac5d375d70b6f4559fb9`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAudit.lean` — `c18dc55698b7c01d1bd564e7a6a195f07c0e6e285ee0ac5d375d70b6f4559fb9`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.json` — `eaa98dab56f02ded78a2641b1c85f91ab38c3034c734553e54a338903413e70a`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.log` — `c10a1603e918946c7d3ec0dadf88cc7e8c3bdbabe798743f054173795ba95ee6`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.olean` — `2e7b15ed96cc1e9caaf808af0550c01d3416da018c79bee44556433c26a3b9fe`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption-001.source.lean.txt` — `8632faae814e14948429304e2255fa109545f5a91890cf52b142a49ef73b1228`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption.lean` — `8632faae814e14948429304e2255fa109545f5a91890cf52b142a49ef73b1228`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.json` — `b4b4f24f7ede219e586d35087dd2a17de152bb66c9e67683e318dfaf58746f80`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.log` — `651f2839aeb37612f62b9483f41f9f360cb10db979f839b2f824d9ac91245d58`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.olean` — `b24782610ff8d164a9ce0b709448cb9af62b1de1e6112748f5915a440cb0a171`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditContract-001.source.lean.txt` — `9ce42ef75372a87040a1ddec08c034192db4325464a28fce1159a2ec14ce6296`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditContract.lean` — `9ce42ef75372a87040a1ddec08c034192db4325464a28fce1159a2ec14ce6296`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.json` — `a1a7b9b6e1887d38096a95cddca2bc68a95f5d54952ffbc5ff852c0035533790`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.log` — `f6ba77361fd467e8d80bde5a77aa652bee88a96ff48aff81fe36c0ead0311cb7`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.olean` — `3f56b2f326d4901eabb2482dd839fb47db80b32f3954f919793510b41e83f30e`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditOwned-001.source.lean.txt` — `89fc21d8f3f2bcd1733eed9cbdaccddbc969634a66c88c0c41d4e0e9f975a6de`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowAuditOwned.lean` — `89fc21d8f3f2bcd1733eed9cbdaccddbc969634a66c88c0c41d4e0e9f975a6de`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-001.json` — `4a481540775cbf1e06de36f90a0e7a9d5a75eb6318bad28c8ced89b1087a1a9c`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-001.log` — `0497d0e33fdc04efc32ffb73fd611adfecbd9426f82b1340f018aa8e5afa14e5`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-001.source.lean.txt` — `f0329d32d394611ea38fcd9ed49810a189619246636fc9f49b333e9f8540b7f2`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-002.json` — `eaddea72daeeb08a5f35a1328c14af85de76dbfca23cf8e7b0c3ae6bf3351377`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-002.log` — `d046074a912c990e47314bcb861b60c528776989eeb63b37750058cfd7c8a069`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-002.source.lean.txt` — `a5dd7348e16ceca41d6e5dc566620902930931d4a38ceb5702a4ea98dcc1c0b9`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-003.json` — `990ba4e868bda1c5d71e0a9a4f5d73692934bd465962e862af5cc1219da06554`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-003.log` — `1a51fb706e4095c4794e7eb786c6c43a9a5789a47f71cba698b61a90d2184cb8`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-003.source.lean.txt` — `db43ca39d9be0dd50446ee69f33fa51c3fbe1fbb49c070c376ddc64932f2dcd0`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-004.json` — `76eeb9e50a4b20b4dcd1a08b8e2404ab013d1384226bdae6782d9ef8d386f7c8`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-004.log` — `ec8f6d7528a6fb3b264dd7c3117ecc61de532aabc5aa9b490aabc56b4277f29e`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-004.olean` — `53557ed0b3232ecd0b69750b4d9d514e8f15bed0e84d34335bebd7c2072ff750`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore-004.source.lean.txt` — `ed07d99bfdc110b8fb16935c911ac698e2e72827f3505f5367b226de593ed3df`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowCore.lean` — `ed07d99bfdc110b8fb16935c911ac698e2e72827f3505f5367b226de593ed3df`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowMain-001.json` — `d001b7cbf43fa6bb338f6c5881b8fb75efec37ebdaddf257aedffe66a3a7bae5`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowMain-001.log` — `b18ee092f82ccc5cb4299699dabd3e34f8f82ed52e6c42959891d8d1bbeeab84`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowMain-001.olean` — `555105732190f658420a941fe6e4fa8ebb0491ad24e408621aec4642166e4e0e`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowMain-001.source.lean.txt` — `77f4c0ae12f8b5b9051de8d90beb2b89a2dab4d50b70ff5a0166249817ca540c`
- `dev/probe/OriginalAccumulatedSphereQtMatchedWindowMain.lean` — `77f4c0ae12f8b5b9051de8d90beb2b89a2dab4d50b70ff5a0166249817ca540c`
- `dev/probe/binder_draft.py` — `25401e05b459f4f9682efce690cea665952bc595c16c70b795edfc50af82b7d0`
- `dev/probe/initial_manifest.json` — `8da48812740d2d340e2ac9f83aceeb63f319117a2587d60b8bf4d923b2020180`
- `dev/probe/probe.py` — `db0395586d275e5c5e85a9e91a940fdafe5489be1fae8a1452be0933722c2fa3`
- `dev/probe/split_audit.py` — `aa241d4d3e2dfc1311b1164eb250974bc9271a1fb89d2dd44c5db0463ab642a6`
- `dev/probe/write_delivery.py` — `c76b440f0c6c971254ba8db6e77deb1b115cd14e607008ad5412c2452058a18a`
- `objects/OriginalAccumulatedSphereQtMatchedWindowAudit.olean` — `afed055935aebc902aecca72caa20bf5eafa8afda04945e61e7a7df3e4e81b61`
- `objects/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption.olean` — `2e7b15ed96cc1e9caaf808af0550c01d3416da018c79bee44556433c26a3b9fe`
- `objects/OriginalAccumulatedSphereQtMatchedWindowAuditContract.olean` — `b24782610ff8d164a9ce0b709448cb9af62b1de1e6112748f5915a440cb0a171`
- `objects/OriginalAccumulatedSphereQtMatchedWindowAuditOwned.olean` — `3f56b2f326d4901eabb2482dd839fb47db80b32f3954f919793510b41e83f30e`
- `objects/OriginalAccumulatedSphereQtMatchedWindowCore.olean` — `53557ed0b3232ecd0b69750b4d9d514e8f15bed0e84d34335bebd7c2072ff750`
- `objects/OriginalAccumulatedSphereQtMatchedWindowMain.olean` — `555105732190f658420a941fe6e4fa8ebb0491ad24e408621aec4642166e4e0e`
- `source/OriginalAccumulatedSphereQtMatchedWindowAudit.lean` — `c18dc55698b7c01d1bd564e7a6a195f07c0e6e285ee0ac5d375d70b6f4559fb9`
- `source/OriginalAccumulatedSphereQtMatchedWindowAuditConsumption.lean` — `8632faae814e14948429304e2255fa109545f5a91890cf52b142a49ef73b1228`
- `source/OriginalAccumulatedSphereQtMatchedWindowAuditContract.lean` — `9ce42ef75372a87040a1ddec08c034192db4325464a28fce1159a2ec14ce6296`
- `source/OriginalAccumulatedSphereQtMatchedWindowAuditOwned.lean` — `89fc21d8f3f2bcd1733eed9cbdaccddbc969634a66c88c0c41d4e0e9f975a6de`
- `source/OriginalAccumulatedSphereQtMatchedWindowCore.lean` — `ed07d99bfdc110b8fb16935c911ac698e2e72827f3505f5367b226de593ed3df`
- `source/OriginalAccumulatedSphereQtMatchedWindowMain.lean` — `77f4c0ae12f8b5b9051de8d90beb2b89a2dab4d50b70ff5a0166249817ca540c`
- `verification_binder.py` — `25401e05b459f4f9682efce690cea665952bc595c16c70b795edfc50af82b7d0`
