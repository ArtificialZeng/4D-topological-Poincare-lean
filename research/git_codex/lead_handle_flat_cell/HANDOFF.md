# LEAD-CX-OB-FLATCELL

Status: DONE

Proved Poincare4D.IdealHandleModel.typeIIIFlat_holds : typeIIIFlatTarget with EXACTLY the frozen type. FlatCellNeighborhood-001, HandleTypeIIIFlat-001 and AuditHandleTypeIIIFlat-001 all exited 0 on their first official attempts. The official audit passed exact mkConst target typing, IdealHandleTargets provenance, all 19 owned constants safe, and only the three standard transitive axioms. No pending target or leaf lemma remains in this assigned scope. Development failures were corrected: one helper probe and two endpoint probes. No official failure or watchdog kill. Frozen model hash verification passed again after the audit. REPORT.md describes the complete full-ball-to-full-product-cell construction; this does not prove Theorem 8.1.

The original theorem remains INCOMPLETE. No environment/config edits, installs, Git operations or sub-agents were used.

## Official builds

| Receipt | Exit | Source SHA256 |
|---|---|---|
| `build/AuditHandleTypeIIIFlat-001.json` | 0 | `31edf41da150c8709e8ed6087d5725fab90a064c842a91f216671dc59883d77f` |
| `build/FlatCellNeighborhood-001.json` | 0 | `ac9a10e6df9924c2ab3f8aebe0699b4b878c92e8b910368c86603b5d7218c78c` |
| `build/HandleTypeIIIFlat-001.json` | 0 | `381c5e23b6099a3753aa1f1675c6a5153a83fe20577253316d3cf8b7b6b52fe9` |

## Failed-build counts by module

| Module | Failed official | Failed probes |
|---|---|---|
| `AuditHandleTypeIIIFlat` | 0 | 0 |
| `FlatCellNeighborhood` | 0 | 1 |
| `HandleTypeIIIFlat` | 0 | 2 |
| `Imp` | 0 | 0 |

All retained probe runs: `001-Imp`=0, `002-FlatCellNeighborhood`=1, `003-FlatCellNeighborhood`=0, `004-HandleTypeIIIFlat`=1, `005-HandleTypeIIIFlat`=1, `006-HandleTypeIIIFlat`=0, `007-AuditHandleTypeIIIFlat`=0.

## SHA256 file ledger

Every file under this scope except this self-referential handoff and its detached checksum is hashed below. `HANDOFF.sha256` supplies the handoff checksum.

| File | SHA256 |
|---|---|
| `REPORT.md` | `f1fecd878611818563dd1c91fbfcea8ddb4eee6ee4200b22c91ab00c076b1893` |
| `TASK.md` | `3e7ce2553828899d37d8081b71794c0bc179a733db6ef23050f8f8e5a0bc0251` |
| `build/AuditHandleTypeIIIFlat-001.json` | `08988425953d33c61d6d9acb32b36094acba6bbc62f27854a397d2954915870c` |
| `build/AuditHandleTypeIIIFlat-001.log` | `9a4d0c9c30147736b473ea24fee846c7e2dc00ed0c414b6ec884f715a97c3d62` |
| `build/AuditHandleTypeIIIFlat-001.source.lean.txt` | `31edf41da150c8709e8ed6087d5725fab90a064c842a91f216671dc59883d77f` |
| `build/FlatCellNeighborhood-001.json` | `457b7029fde67cb79650e308af20082ab72eeda4260c960010b8400c4d05a427` |
| `build/FlatCellNeighborhood-001.log` | `b923d48686dc2e7ae3e91a485046346b5c93a48ff73ceeaac5910929b7128c95` |
| `build/FlatCellNeighborhood-001.source.lean.txt` | `ac9a10e6df9924c2ab3f8aebe0699b4b878c92e8b910368c86603b5d7218c78c` |
| `build/HandleTypeIIIFlat-001.json` | `64937e252beee3bd0ce6c833b7cfc60a6492d1284da90d5b782d4b7cab8dc2c8` |
| `build/HandleTypeIIIFlat-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/HandleTypeIIIFlat-001.source.lean.txt` | `381c5e23b6099a3753aa1f1675c6a5153a83fe20577253316d3cf8b7b6b52fe9` |
| `dev/probe/AuditHandleTypeIIIFlat.lean` | `31edf41da150c8709e8ed6087d5725fab90a064c842a91f216671dc59883d77f` |
| `dev/probe/FlatCellNeighborhood.lean` | `ac9a10e6df9924c2ab3f8aebe0699b4b878c92e8b910368c86603b5d7218c78c` |
| `dev/probe/HandleTypeIIIFlat.lean` | `381c5e23b6099a3753aa1f1675c6a5153a83fe20577253316d3cf8b7b6b52fe9` |
| `dev/probe/Imp.lean` | `0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |
| `dev/probe/runs/001-Imp/Imp.lean.txt` | `0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18` |
| `dev/probe/runs/001-Imp/log.txt` | `248dd3760139a99f45e7ce788678d73e4840548dd6350e42a7eac221aedd8639` |
| `dev/probe/runs/002-FlatCellNeighborhood/FlatCellNeighborhood.lean.txt` | `efc0069d9ca388a1aac0767f49ce0beec036a7f259e5b42e3af0884804534e59` |
| `dev/probe/runs/002-FlatCellNeighborhood/log.txt` | `09a43cf24e94935798854d911c70dee8d9f027bd7499719789a83d16dcd8baf4` |
| `dev/probe/runs/003-FlatCellNeighborhood/FlatCellNeighborhood.lean.txt` | `ac9a10e6df9924c2ab3f8aebe0699b4b878c92e8b910368c86603b5d7218c78c` |
| `dev/probe/runs/003-FlatCellNeighborhood/log.txt` | `67b407179f076d1b5dd48027bfa04cf562efb7906876b9f521bf88da935cdc8a` |
| `dev/probe/runs/004-HandleTypeIIIFlat/HandleTypeIIIFlat.lean.txt` | `9d30006bb07de6b0f49ef04e1dd6efdb21eb0cb946d1d86a2b83f1fae4154e61` |
| `dev/probe/runs/004-HandleTypeIIIFlat/log.txt` | `777878ce911618cc6bad358a8a65568ef519b72a3aaef9a0eb3ab41280c70afc` |
| `dev/probe/runs/005-HandleTypeIIIFlat/HandleTypeIIIFlat.lean.txt` | `e978e41718dd814e606f5f06f5e4bc6203a7c7427022140c044219ed714f4baa` |
| `dev/probe/runs/005-HandleTypeIIIFlat/log.txt` | `5b05da3c61612c697c83ae6ae62785b8dcf2f83b5a7a6198ac92e2b470d06443` |
| `dev/probe/runs/006-HandleTypeIIIFlat/HandleTypeIIIFlat.lean.txt` | `381c5e23b6099a3753aa1f1675c6a5153a83fe20577253316d3cf8b7b6b52fe9` |
| `dev/probe/runs/006-HandleTypeIIIFlat/log.txt` | `fea5e372eab6d7da9512c787a18cbbad7ddc9f97db3705ab60e722e563ee6e30` |
| `dev/probe/runs/007-AuditHandleTypeIIIFlat/AuditHandleTypeIIIFlat.lean.txt` | `31edf41da150c8709e8ed6087d5725fab90a064c842a91f216671dc59883d77f` |
| `dev/probe/runs/007-AuditHandleTypeIIIFlat/log.txt` | `4f19c7116bfcb82516378714a7a636ee3cd4ec87c44471132e970554a5da3ea1` |
| `dev/probe/update_handoff.py` | `ad66523dd132b11cc2d741867346452ad14141280e88aa93daf3e3cfa4b83044` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `environment/environment.json` | `0846de16326de17b8fa77ef5d89ac6ed3fb89e02551636ffb8efaca5e6325a2e` |
| `objects/AuditHandleTypeIIIFlat.olean` | `971c215bd59e303586b4d7af79a12f71b09c3a0bff880dc0176b3b157da074a3` |
| `objects/FlatCellNeighborhood.olean` | `c39a9f13cd3de1a8ff4cefc813b6d4a4030c9df0a5aea1866c909611683eaff8` |
| `objects/HandleTypeIIIFlat.olean` | `5594635c1170eabe9936ad0b97846799e34c07ce7c04e4775fb7edc6f0f740f4` |
| `source/AuditHandleTypeIIIFlat.lean` | `31edf41da150c8709e8ed6087d5725fab90a064c842a91f216671dc59883d77f` |
| `source/FlatCellNeighborhood.lean` | `ac9a10e6df9924c2ab3f8aebe0699b4b878c92e8b910368c86603b5d7218c78c` |
| `source/HandleTypeIIIFlat.lean` | `381c5e23b6099a3753aa1f1675c6a5153a83fe20577253316d3cf8b7b6b52fe9` |
