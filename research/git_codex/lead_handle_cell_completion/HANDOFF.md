# LEAD-CX-OB-COMPLETION — HANDOFF

**Status: DONE.** Author-compiled and audited proof of the exact frozen target:

```lean
Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds :
  Poincare4D.IdealHandleModel.singleFlatCellCompletionTarget
```

Endpoint source: `source/SingleFlatCellCompletion.lean`.
Audit source: `source/AuditSingleFlatCellCompletion.lean`.
Original four-dimensional topological Poincare theorem: **INCOMPLETE**.
This packet is one generic obligation of the ideal reduction, not Theorem 8.1.
Independent semantic acceptance remains with the lead.

## Receipts and failure counters

| Module | Official receipt | Exit | Failed official | Failed probes |
|---|---|---:|---:|---:|
| `CompletionEndControl` | [CompletionEndControl-001.json](build/CompletionEndControl-001.json) | 0 | 0 | 2 |
| `CompletionProper` | [CompletionProper-001.json](build/CompletionProper-001.json) | 0 | 0 | 0 |
| `CompletionCompactChart` | [CompletionCompactChart-001.json](build/CompletionCompactChart-001.json) | 0 | 0 | 1 |
| `CompletionLocalShrinking` | [CompletionLocalShrinking-001.json](build/CompletionLocalShrinking-001.json) | 0 | 0 | 1 |
| `SingleFlatCellCompletion` | [SingleFlatCellCompletion-001.json](build/SingleFlatCellCompletion-001.json) | 0 | 0 | 0 |
| `AuditSingleFlatCellCompletion` | [AuditSingleFlatCellCompletion-001.json](build/AuditSingleFlatCellCompletion-001.json) | 0 | 0 | 0 |

All six official exit codes are 0. Total failed official builds: 0.
Total failed probe compiles: 4. Thresholds (3 official / 15 probe failures per
module) were never reached. Import probe, endpoint probe, audit probe and final
inventory probe all exited 0. There were no watchdog kills. No caps were raised.
The four development failures and their diagnoses are recorded in REPORT.md and
preserved under `dev/probe/runs/`. There is no last unresolved error.

The formal audit covers all 27 owned mathematical constants, including generated
ones; the audit module adds zero constants. Exact frozen type, target module
provenance, declaration safety and standard-three transitive axiom checks PASS.
Source/snapshot/object/log/environment binding and unchanged read-only input
hashes PASS; see `VALIDATION.json`.

## Remaining work / next consumer

No remaining proof obligation for this assigned target. Import
`SingleFlatCellCompletion` into the ideal reduction and consume
`singleFlatCellCompletion_holds`. Other frozen targets and all actual Casson,
Theorem 8.1 and original Poincare obligations retain their independent statuses.
No old queue, goal, heartbeat, Git state, environment or other author's source
was changed. No sub-agents or external messages were used.

## Leaf lemmas for a weak prover

None outstanding. No unproved leaf has been assumed by the endpoint or its
intermediate lemmas.

## SHA-256 inventory

The table below binds every other delivered file except `MANIFEST.sha256`.
`MANIFEST.sha256` separately binds every delivered file including this HANDOFF,
and excludes only its own digest to avoid an impossible self-reference.
All paths are relative to this scope. External inputs have their own exact
source/object digest ledger in `PROVENANCE.json`.

| File | SHA-256 |
|---|---|
| `PROVENANCE.json` | `9b9bb3c1f9373e8f625c2f27fa892ac1696f10214c01003a20a062a35aa56cda` |
| `REPORT.md` | `4d4c20a4d629e155d4f94e12e2559a64b82852a41e57885af6a09a5ba5d3df00` |
| `TASK.md` | `521b4847858ff4e274a837dbc783d00e1f41a7efcf9ec0025fa598a63a168a5e` |
| `VALIDATION.json` | `5faa0f629844f3d5ca81fc9e833d9da851445b50911b30112d58d38130d94e81` |
| `build/AuditSingleFlatCellCompletion-001.json` | `fa9bd9be14e13c04b42abf9985be33af422c50a914ec9af08050c2205d56aa77` |
| `build/AuditSingleFlatCellCompletion-001.log` | `bade31d0ac5f42cd7beb9de7578283b99720700886c6f17f09302a48053c374e` |
| `build/AuditSingleFlatCellCompletion-001.source.lean.txt` | `04803e800707dab507f2bfeafa05c16ec5885e6c287ce1bf39144a8189a60f8d` |
| `build/CompletionCompactChart-001.json` | `0f8d67d71891861e1c4a0cf68e4647e8f0b849c0882f990fb9e0bee2308ceaf1` |
| `build/CompletionCompactChart-001.log` | `371581984ed17a11a32f59f1f6d977399da04467269a5febb2199d914d4106f3` |
| `build/CompletionCompactChart-001.source.lean.txt` | `8b3dd111b2fe0e50da35c931a68d2026e5930c5f5705c021dde209e51755a455` |
| `build/CompletionEndControl-001.json` | `724f429610ad72ed61f943f893ae7d0d106b16bf56ba7d1dd9b54dab676b134f` |
| `build/CompletionEndControl-001.log` | `b4120af846561b953db2ed9706f96ead4c900373b29b3273180318838f422bcc` |
| `build/CompletionEndControl-001.source.lean.txt` | `a09059e83d4632627e7f383581d0398c5d1e55b34854725c755dd1c138100fdc` |
| `build/CompletionLocalShrinking-001.json` | `f1adb0997766ed0fa0057b937b31bec6c569db661d5d878304498e6cb90c21b1` |
| `build/CompletionLocalShrinking-001.log` | `4f1353aab53aae7f5ba4af8798f6787cca18541465a6bb60a089027879feda76` |
| `build/CompletionLocalShrinking-001.source.lean.txt` | `36357ed49179f9cbbffa82c84aa82cb1e24b6b763a1432afae6a398244947fbe` |
| `build/CompletionProper-001.json` | `01474758cbd80305719d0104ef169b93313bf356ec92220a266d54359968d95f` |
| `build/CompletionProper-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/CompletionProper-001.source.lean.txt` | `d00074147cf83229a07166034a1a9a01e58fe3dfea442ee37096da8c2efbb9ab` |
| `build/SingleFlatCellCompletion-001.json` | `d4a43c2430dca7cf89d3fa0cba2c34652284f02fcf14064d19fb6be9448e580e` |
| `build/SingleFlatCellCompletion-001.log` | `5d33319eb35b6ffb767ab842189539f23ed7261d62c4d59c373e0e92fd7d1032` |
| `build/SingleFlatCellCompletion-001.source.lean.txt` | `3a29d0c58b50b0f17646ea8d92450d486b8ba27d997ef029f09e1fc04f54a418` |
| `dev/finalize.py` | `31a8fae7fdfd57e888b5e6e46ab089943b13691fe233279127784f1ed7ca1b95` |
| `dev/probe/AuditSingleFlatCellCompletion.lean` | `04803e800707dab507f2bfeafa05c16ec5885e6c287ce1bf39144a8189a60f8d` |
| `dev/probe/CompletionCompactChart.lean` | `8b3dd111b2fe0e50da35c931a68d2026e5930c5f5705c021dde209e51755a455` |
| `dev/probe/CompletionEndControl.lean` | `a09059e83d4632627e7f383581d0398c5d1e55b34854725c755dd1c138100fdc` |
| `dev/probe/CompletionLocalShrinking.lean` | `36357ed49179f9cbbffa82c84aa82cb1e24b6b763a1432afae6a398244947fbe` |
| `dev/probe/CompletionProper.lean` | `d00074147cf83229a07166034a1a9a01e58fe3dfea442ee37096da8c2efbb9ab` |
| `dev/probe/FinalInventory.lean` | `a0176f982845664adf996f1f15bcc293a4429b2492b2008550fca9eb0d1585de` |
| `dev/probe/Imp.lean` | `0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18` |
| `dev/probe/SingleFlatCellCompletion.lean` | `3a29d0c58b50b0f17646ea8d92450d486b8ba27d997ef029f09e1fc04f54a418` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |
| `dev/probe/runs/001-Imp/Imp.lean.txt` | `0f22db6ccb6101c5b0a629970aa4bf524c74dfe29cfbb943dc5ed906d799ba18` |
| `dev/probe/runs/001-Imp/log.txt` | `20cb48f3b86ac872ad7dde27e69bc7ffe6fb7fd4b50ce6180c1d0899d9244495` |
| `dev/probe/runs/002-CompletionEndControl/CompletionEndControl.lean.txt` | `30a11fd6e54528aea159eed50460906bc3ab6c3faa00b82247978cdbb3199189` |
| `dev/probe/runs/002-CompletionEndControl/log.txt` | `94a66fadc932f579717c7e3e43bc0c43473cb639380a05fc96ab264874289185` |
| `dev/probe/runs/003-CompletionEndControl/CompletionEndControl.lean.txt` | `c8383ef273453cf8df23ec518181b647ecef26c0ecb6a29911d82d9ccfc3f7c2` |
| `dev/probe/runs/003-CompletionEndControl/log.txt` | `07b0169c7403bb1c5ef4aa944ecd7294bf9551e89c60365672a1d6e47a8b4c75` |
| `dev/probe/runs/004-CompletionEndControl/CompletionEndControl.lean.txt` | `a09059e83d4632627e7f383581d0398c5d1e55b34854725c755dd1c138100fdc` |
| `dev/probe/runs/004-CompletionEndControl/log.txt` | `64e93791387f5f8b1a835696f42be02828a06e8de6e2751bcdab67beffe91776` |
| `dev/probe/runs/005-CompletionProper/CompletionProper.lean.txt` | `d00074147cf83229a07166034a1a9a01e58fe3dfea442ee37096da8c2efbb9ab` |
| `dev/probe/runs/005-CompletionProper/log.txt` | `fc059923636a0c061a4be2eace3f4b0eafa9bcf88454927db18e712a24799563` |
| `dev/probe/runs/006-CompletionCompactChart/CompletionCompactChart.lean.txt` | `c2f2130d5efc66241963c441c26e18d8473405d8ee6408c8b8b3ba31a8943b82` |
| `dev/probe/runs/006-CompletionCompactChart/log.txt` | `b13b4f5346ee01e6ac23cf5c1421519ba747bace7d882dadddc8fbd08782effb` |
| `dev/probe/runs/007-CompletionCompactChart/CompletionCompactChart.lean.txt` | `8b3dd111b2fe0e50da35c931a68d2026e5930c5f5705c021dde209e51755a455` |
| `dev/probe/runs/007-CompletionCompactChart/log.txt` | `e16695697eeaf0e3d46b425e4a8773ea70fe520932320138256bbb939fc95605` |
| `dev/probe/runs/008-CompletionLocalShrinking/CompletionLocalShrinking.lean.txt` | `7888d3c90886fb456969ffcc3cceb0dbfb3510408f96e6f2615d0ea44dedb1fa` |
| `dev/probe/runs/008-CompletionLocalShrinking/log.txt` | `360400ee75f6b5af9e65929f5a919baa649c7c30a1ec80f23b7c3d50a3281e82` |
| `dev/probe/runs/009-CompletionLocalShrinking/CompletionLocalShrinking.lean.txt` | `36357ed49179f9cbbffa82c84aa82cb1e24b6b763a1432afae6a398244947fbe` |
| `dev/probe/runs/009-CompletionLocalShrinking/log.txt` | `64f565f6bec0a7719fd565b5824c0a983b06e5edd30fb8c3195c7e4f2193dd28` |
| `dev/probe/runs/010-SingleFlatCellCompletion/SingleFlatCellCompletion.lean.txt` | `3a29d0c58b50b0f17646ea8d92450d486b8ba27d997ef029f09e1fc04f54a418` |
| `dev/probe/runs/010-SingleFlatCellCompletion/log.txt` | `a4b39fa4a0924368d5d068f266c671a8c231cf1a7d0f848dafdd006eed33033c` |
| `dev/probe/runs/011-AuditSingleFlatCellCompletion/AuditSingleFlatCellCompletion.lean.txt` | `04803e800707dab507f2bfeafa05c16ec5885e6c287ce1bf39144a8189a60f8d` |
| `dev/probe/runs/011-AuditSingleFlatCellCompletion/log.txt` | `63c8cb2e67969f4b76045792c2609ab9b7149e8b0932ae8972ea0d6521f1a0c4` |
| `dev/probe/runs/012-FinalInventory/FinalInventory.lean.txt` | `a0176f982845664adf996f1f15bcc293a4429b2492b2008550fca9eb0d1585de` |
| `dev/probe/runs/012-FinalInventory/log.txt` | `49179e1c210f3ee0ce229d0a0fdecd9e0254e86dc24d3d14a7305d571cf00423` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `environment/environment.json` | `5afe0c58e48f6e07b4939977806eceda85020cbd0b5240bd6a04c5c0f57cdd6c` |
| `objects/AuditSingleFlatCellCompletion.olean` | `c19e96cfb36b261a5fa8f2dc3ed0b0078accd55e0346f1719c323bd5767a0d97` |
| `objects/CompletionCompactChart.olean` | `8302a92bdbff9832c29bdbd7e7e2c1b45de12c51a0013d41bcc3bbb6f921769a` |
| `objects/CompletionEndControl.olean` | `22087f2f8d2c5a0c415c317da874e71dd77a1c3da769207808a027017b5b48c0` |
| `objects/CompletionLocalShrinking.olean` | `0e020f6886f1df5f5e2c094f64c5b979c1f7e472cf72c057c6df76cfd5d72470` |
| `objects/CompletionProper.olean` | `587bf23887acd3fd05769bdfc38f1783849c3a5e397d388e6d319278c79ba529` |
| `objects/SingleFlatCellCompletion.olean` | `210954f4cef04c082d4bfec1a0159a02497073fa41a415510538131486b445c3` |
| `source/AuditSingleFlatCellCompletion.lean` | `04803e800707dab507f2bfeafa05c16ec5885e6c287ce1bf39144a8189a60f8d` |
| `source/CompletionCompactChart.lean` | `8b3dd111b2fe0e50da35c931a68d2026e5930c5f5705c021dde209e51755a455` |
| `source/CompletionEndControl.lean` | `a09059e83d4632627e7f383581d0398c5d1e55b34854725c755dd1c138100fdc` |
| `source/CompletionLocalShrinking.lean` | `36357ed49179f9cbbffa82c84aa82cb1e24b6b763a1432afae6a398244947fbe` |
| `source/CompletionProper.lean` | `d00074147cf83229a07166034a1a9a01e58fe3dfea442ee37096da8c2efbb9ab` |
| `source/SingleFlatCellCompletion.lean` | `3a29d0c58b50b0f17646ea8d92450d486b8ba27d997ef029f09e1fc04f54a418` |
