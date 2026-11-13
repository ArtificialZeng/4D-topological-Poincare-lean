# LEAD-CX-FINITE-SPINES handoff

Plan DONE. Target freeze DONE. SpineRestrictions DONE. GeneratorPositive DONE for every finite sign family and child count. FiniteSpinesInstances DONE for arbitrary all-node data and every finite stage, with exact accepted blockSpine witnesses, connecting/lowerSpine restriction equations and cylinder endpoint identities. Audit DONE, FINITE_SPINES_EXACT_TYPE_STD3_BLOCKSPINE_PASS, 48 owned declarations, AuditFiniteSpines-001 exit 0. REPORT.md DONE. All five official builds exited 0. Official failed builds 0, failed probes 0. Probe 009 confirms the audit module has zero persistent constants and is safe/std3. Frozen target hash verifies. The topological task is DONE, with no pending leaf in this scope. Revision-3 transport, smooth/rounded realization, compatibleStageTarget, Theorem 5.1 and the original theorem remain open. Hash inventory includes every scoped file except its own detached manifest, which excludes itself to avoid self-reference.

## Official receipts

- `AuditFiniteSpines-001.json` exited 0.
- `FiniteSpinesInstances-001.json` exited 0.
- `FiniteSpinesTarget-001.json` exited 0.
- `GeneratorPositive-001.json` exited 0.
- `SpineRestrictions-001.json` exited 0.

Failed official builds 0.

## Probe counts

| Module | Passed | Failed |
|---|---|---|
| `Imp` | 1 | 0 |
| `Checks` | 2 | 0 |
| `FiniteSpinesTarget` | 1 | 0 |
| `SpineRestrictions` | 1 | 0 |
| `GeneratorPositive` | 1 | 0 |
| `FiniteSpinesInstances` | 1 | 0 |
| `AuditFiniteSpines` | 1 | 0 |
| `InspectAudit` | 1 | 0 |

## File hashes

All scoped regular files are hashed below except this handoff and the detached manifest. FILES.sha256 additionally hashes HANDOFF.md and excludes itself to avoid self-reference. Prepared environment files are included for integrity and remain read-only.

```text
c50dd249d79ba6e4393dbd88a0ff8c91dafeaab05907cf093998ede49e6d0dd4  PLAN.md
8215db6ae500619e9bcbde4eb9f4496c9a44b3cefaca32adbccca1df0d55eb4d  REPORT.md
de7e7a56858468f25c557f112bb8ffdcec28eadb114a98e78de04ca979d4c2b4  TARGET_FREEZE.sha256
170e4eb9e88976befb560edb197ab90d666cafab2546a3ec30c3c5c4a2c93285  build/AuditFiniteSpines-001.json
c823f121e5c7b2185cc9325ad68a46408e92bbe352963d000ca367c482e1f879  build/AuditFiniteSpines-001.log
2361b91f87e7bf9f57a0ac5d5217ec90f826c581f9e3a29f7fcf9cadbeb9e0a7  build/AuditFiniteSpines-001.source.lean.txt
a27804c96b2800be25067e78c6f05581f69fb8fd55d2f82e1e2de73215d7c510  build/FiniteSpinesInstances-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/FiniteSpinesInstances-001.log
2d66200b4eee261fdfd2ff8cc6da453e6fd15fbc0efd7e711c989435654da88e  build/FiniteSpinesInstances-001.source.lean.txt
d2218ee4cc2d1195d0f751c8d44267452ceb1ee6634ba0e8811fadc8be30d086  build/FiniteSpinesTarget-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/FiniteSpinesTarget-001.log
8ee0ddeff545c0f82c01a675a9a1a379700db5ce993fd2162517ca06e82fd258  build/FiniteSpinesTarget-001.source.lean.txt
ef31b5e6b3f6803f3f53e67182fc1bb6d2fc30d6cb5c411fd21f70632d2c0311  build/GeneratorPositive-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/GeneratorPositive-001.log
c554ed880b1453e1f9b8845dd817cd8d3cdc35b956fc1501de6461cccea26502  build/GeneratorPositive-001.source.lean.txt
89514b81f4bb350b55f8c67b39b682730500d6a27946725df12e235b7510dc09  build/SpineRestrictions-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/SpineRestrictions-001.log
274a7a09cca3945fc1bf1ba6889a081cd719e83df0000814c07535c003129a27  build/SpineRestrictions-001.source.lean.txt
2361b91f87e7bf9f57a0ac5d5217ec90f826c581f9e3a29f7fcf9cadbeb9e0a7  dev/probe/AuditFiniteSpines.lean
7e7f397611edace9337e87ea25f47231bbba96d201a8806d870423bb982bf0f6  dev/probe/Checks.lean
2d66200b4eee261fdfd2ff8cc6da453e6fd15fbc0efd7e711c989435654da88e  dev/probe/FiniteSpinesInstances.lean
8ee0ddeff545c0f82c01a675a9a1a379700db5ce993fd2162517ca06e82fd258  dev/probe/FiniteSpinesTarget.lean
c554ed880b1453e1f9b8845dd817cd8d3cdc35b956fc1501de6461cccea26502  dev/probe/GeneratorPositive.lean
f09878cc44ed2318efdd8c63cfb13796b3c9daf14843bca49ae478b21f1d6650  dev/probe/Imp.lean
082dc9055df277a2a27aa46e1d5c40cbbc2ef5d41a772674d5105a399262f60f  dev/probe/InspectAudit.lean
274a7a09cca3945fc1bf1ba6889a081cd719e83df0000814c07535c003129a27  dev/probe/SpineRestrictions.lean
2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5  dev/probe/run.py
f09878cc44ed2318efdd8c63cfb13796b3c9daf14843bca49ae478b21f1d6650  dev/probe/runs/001-Imp/Imp.lean.txt
57a89b6af7f490a7980df4317034991751b97a73801137b2ff606e8b34bc5ae6  dev/probe/runs/001-Imp/log.txt
edfd9bc47111e431b0f74daa49303c975b9b0e86e7012dfb3d796999b7c7bd06  dev/probe/runs/002-Checks/Checks.lean.txt
649787e724651ba2de7d8afa8cb8e0483ad1609dfe2e8964f00e795184ec06b0  dev/probe/runs/002-Checks/log.txt
8ee0ddeff545c0f82c01a675a9a1a379700db5ce993fd2162517ca06e82fd258  dev/probe/runs/003-FiniteSpinesTarget/FiniteSpinesTarget.lean.txt
497a4d591d374fca2706339e79b08a7821d031b25049b5e299da1351d534b057  dev/probe/runs/003-FiniteSpinesTarget/log.txt
7e7f397611edace9337e87ea25f47231bbba96d201a8806d870423bb982bf0f6  dev/probe/runs/004-Checks/Checks.lean.txt
c94105d59d6b614f965a397b3b891e16e15b6a76d9c2232482aea3247e4924a5  dev/probe/runs/004-Checks/log.txt
274a7a09cca3945fc1bf1ba6889a081cd719e83df0000814c07535c003129a27  dev/probe/runs/005-SpineRestrictions/SpineRestrictions.lean.txt
746b2bce24809bd26e70a29d4bba8fb2e3b4f5f31b061fbc34d954e78babbcca  dev/probe/runs/005-SpineRestrictions/log.txt
c554ed880b1453e1f9b8845dd817cd8d3cdc35b956fc1501de6461cccea26502  dev/probe/runs/006-GeneratorPositive/GeneratorPositive.lean.txt
0db45bd5d3851f32a5742350add7df936ea496a98a584272fb0df21391260571  dev/probe/runs/006-GeneratorPositive/log.txt
2d66200b4eee261fdfd2ff8cc6da453e6fd15fbc0efd7e711c989435654da88e  dev/probe/runs/007-FiniteSpinesInstances/FiniteSpinesInstances.lean.txt
1c2599e0a0382708b84e63efdc0cb45daefd0ee8dc14b16237d27afb3788c4dc  dev/probe/runs/007-FiniteSpinesInstances/log.txt
2361b91f87e7bf9f57a0ac5d5217ec90f826c581f9e3a29f7fcf9cadbeb9e0a7  dev/probe/runs/008-AuditFiniteSpines/AuditFiniteSpines.lean.txt
ebdfa2dc3609bddff929c0513188a202e8a53d1c51cd16a7084888d8cfd10f6c  dev/probe/runs/008-AuditFiniteSpines/log.txt
082dc9055df277a2a27aa46e1d5c40cbbc2ef5d41a772674d5105a399262f60f  dev/probe/runs/009-InspectAudit/InspectAudit.lean.txt
33507d3dfa74d094f66a414de3fa5716cd8575d0ff0bf249a16c9d3efb4b864a  dev/probe/runs/009-InspectAudit/log.txt
ab8840486fa99b580e4c7b2ae61817586f892b66f6e1031714b046470da97985  dev/update_handoff.py
d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434  environment/build.py
1ee99697f3de2108cbdddf77c11dbe8a7479702788d3ade0db4bbc010fcf57f2  environment/environment.json
ccd31918c347f533d852b8ad53fc7723b8b8fa76b428cc3bcf9146e2676d43a0  objects/AuditFiniteSpines.olean
182bd9acacb79521883ee801cbb90411b86ec0a7e5b3c43667934e342fdc080d  objects/FiniteSpinesInstances.olean
dd5d0f1787c730acb9a238662a61dce1638074e1106c11db9a0270b0f739b3db  objects/FiniteSpinesTarget.olean
c20570a75899def078104814d1423d86c02aaf941d1ce817b74594e70cd17b1d  objects/GeneratorPositive.olean
bcac3e8594de44787d7ed657786fc070985de22c705614314d06f918a7bd261f  objects/SpineRestrictions.olean
2361b91f87e7bf9f57a0ac5d5217ec90f826c581f9e3a29f7fcf9cadbeb9e0a7  source/AuditFiniteSpines.lean
2d66200b4eee261fdfd2ff8cc6da453e6fd15fbc0efd7e711c989435654da88e  source/FiniteSpinesInstances.lean
8ee0ddeff545c0f82c01a675a9a1a379700db5ce993fd2162517ca06e82fd258  source/FiniteSpinesTarget.lean
c554ed880b1453e1f9b8845dd817cd8d3cdc35b956fc1501de6461cccea26502  source/GeneratorPositive.lean
274a7a09cca3945fc1bf1ba6889a081cd719e83df0000814c07535c003129a27  source/SpineRestrictions.lean
```
