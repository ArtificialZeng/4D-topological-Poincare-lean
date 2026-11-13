# HANDOFF — LEAD-CL-THM51-R34

2026-11-13. Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34`. Nothing outside it was written.

**Status: DESIGN DELIVERED, AUTHOR-VERIFIED ONLY, NOT REVIEWED.** Rows 3 and 4 are NOT proved. Theorem 5.1 and the original
theorem remain INCOMPLETE. I was not blocked; I stopped after deliverable 5.

## Official results

`python3 environment/build.py <Module>`, Lean 4.35.0. Nine builds, all exit 0. Final receipts:

| Module | Final receipt | Exit |
|---|---|---:|
| `R34Carrier` | `build/R34Carrier-001.json` | 0 |
| `R34Row3` | `build/R34Row3-001.json` | 0 |
| `R34Row4` | `build/R34Row4-001.json` | 0 |
| `R34Instances` | `build/R34Instances-002.json` (001 also exit 0, superseded) | 0 |
| `R34Transfer` | `build/R34Transfer-002.json` (001 also exit 0, superseded) | 0 |
| `R34Audit` | `build/R34Audit-002.json` (001 also exit 0, superseded) | 0 |

Audit output: `R34_OWNED 396; THEOREMS 218; CLOSURE 82880; AXIOMS #[propext, Quot.sound, Classical.choice]`.

## Deliverables

1. `SPEC.md` — rows 3 and 4 sentence by sentence; each datum mapped or marked MISSING; both interfaces (§4).
2. Frozen modules `source/R34Carrier.lean`, `source/R34Row3.lean`, `source/R34Row4.lean`; `TARGET_FREEZE.sha256`.
   Ten UNPROVED targets: `secondMeridianNullTarget`, `lowSpinePi1Target`, `torusOffTarget`, `torusMeetsOnceTarget`,
   `row3OutputTarget`, `theorem41Target`, `theorem42Target`, `theorem43Target`, `theorem44Target`, `cleanCollarTarget`.
3. Instances `source/R34Instances.lean`, `source/R34Transfer.lean` (table in `REPORT.md`).
4. `PROOF_DAG.md`.
5. `source/R34Audit.lean`, `REPORT.md`, this file.

## What the lead must decide

- SPEC §0.1: row-3 targets are pinned to the accepted cylinders (`carriedSpines`), row-4 targets take an arbitrary
  `G.spines`. As frozen, row 3 does not feed row 4 for a general `GeometricTower`. I recommend pinning the spines upstream.
- `carriedSpines` is a local copy of the row-2 wrapper; swap it for the official one.
- The earlier `π₁` theorem is not importable from this scope's path (SPEC §3 lists what the transfer needs).

## Three points for an independent reviewer

1. **Is `Row3Output` satisfiable?** Its field `torus_eq` forces the second-stage distinguished tori off `C₁₋₂`
   (`torusOffTarget`). I argued this, I did not prove it. Check it on the one-kink tower before anything is built on the record.
   Check also that `distinguishedTorus` (R34Row3 l. 72–106) is the torus Freedman means and the one the earlier
   `TorusCommutator` work used.
2. **Are the degenerate instances acceptable as "honest"?** `zeroRow3Output` and `zeroCleanCollar` are terms only because
   the zero tower has no second stage and no port. The nondegenerate ones are `zeroInternal`, `zeroCompression`,
   `zeroDiskFilling`, `linearFilling`, `linearFillingSix`; `constantMove` is the trivial move. No instance of `Negligible`,
   `Nullity`, `NoLinking` or `IsSmooth` exists.
3. **Do the frozen statements say what Freedman says?** Three places where I chose: `Negligible` adds path-connectedness
   of `T⁰ − T¹`; `InternalTower.root_eq` is pointwise with equal root kink counts; `NoLinking` is a free-homotopy form.
   And one place to re-derive: `spine_pullback` / `connecting_track` (R34Transfer l. 62–103), on which the claim "the
   earlier carrier and spine are the corrected ones" rests.

## Not done

- No proof of any of the ten targets (the transfer proves the meridian clause only under `NoTerminalVertices`).
- No representation of: dual 3-manifolds and free bases, the algebraic-dual statement, Lemma 3.1, the regular-neighbourhood
  step producing a new tower, the chain of `w` reembeddings, the Norman trick and framing formula, the Addendum to Theorem 3.2.
- No audit of supplier scopes beyond the closure walk.

## sha256 of every file (this file excluded)

    cb4c94f5af1c5baba641ddf3ed8875162765c1277fbefc484459d248e92bbc81  ./build/R34Audit-001.json
    bb6a5b9d0bd611ddaebd8b09d1889a372bc7fe6cf93d52036189fc4f04fde783  ./build/R34Audit-001.log
    c3ba7687b538a7c9b66e1816ee806e83269488c7433f556f2f9033a6f5929ad9  ./build/R34Audit-001.source.lean.txt
    62767dd63d0e2607b7d7dbbc7d79b26d3052dbfeedad53a4886ef51c7b00d6e4  ./build/R34Audit-002.json
    b76905cf00e56a55ff1763324e2199a2a3d99cf7cb28dff92958ca5cfc0e2d99  ./build/R34Audit-002.log
    fa3b0d916575fa9a808248a79f5ded6ab003e488014123b08a651b1c312cb72f  ./build/R34Audit-002.source.lean.txt
    c0e9643e9c85697b11ca7d27d318c6d0f3a89c4dd7574d8b971a4da1e971566e  ./build/R34Carrier-001.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Carrier-001.log
    47ea669a586f3600a44b506c2dfb1adb4ed5588b5762289072f1b17995387245  ./build/R34Carrier-001.source.lean.txt
    51f01e362b25851ac9d4de1c3f1fb4cf91efda7ca7745a48118b13d0f6efc17d  ./build/R34Instances-001.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Instances-001.log
    2688fbcb25ab1db6ad5a8cd307ae4e13a3aaf7acafcfb07e87849879cd32cb9d  ./build/R34Instances-001.source.lean.txt
    499b9b2a7e581dd198e5cd0de3beedf2a9eeb88eba502f9ea9ebebcda396fb6f  ./build/R34Instances-002.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Instances-002.log
    866286ecb748f73db292a8667052ce78486f3920283846a01a00254281fa7ba9  ./build/R34Instances-002.source.lean.txt
    39470ef62497df76240d068b0dddff273c4d54bad84c4bbcc56a706181b86fd4  ./build/R34Row3-001.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Row3-001.log
    67f8fa1016cff5916b55f1059c3b16648825b600ec6d9299d8a0a07ca4eaf586  ./build/R34Row3-001.source.lean.txt
    c31e16f85e5bf8c2da644b7f2037f60589ba73f3418d9d57a6fe46238a0a255c  ./build/R34Row4-001.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Row4-001.log
    0f62da1471bb9243b5a8318e08e112d119f539f52467847817fe8c5ab5c24538  ./build/R34Row4-001.source.lean.txt
    d9d6f37bc3476c3e2f70539a0a3ea36d112a7c848b2bbd8e4d78bb58820e1ec5  ./build/R34Transfer-001.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Transfer-001.log
    0239695da8edf34984156ea9231f71894f59557cc48e058b57fcab9f55746980  ./build/R34Transfer-001.source.lean.txt
    d281084337004e335146769085cd2414f1483352b9a004f3f79cd2acf1cbf04e  ./build/R34Transfer-002.json
    e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  ./build/R34Transfer-002.log
    0239695da8edf34984156ea9231f71894f59557cc48e058b57fcab9f55746980  ./build/R34Transfer-002.source.lean.txt
    cdd4454cd82d27ae128d0f471751e72e9ff269d00f3cc38d828da66f189445f7  ./dev/probe/AuditNeg.lean
    ba6b6a18ce025700f12e91b1bd5e40be65c44f733fbd5ff5c739d8418664949b  ./dev/probe/Imp.lean
    c3ba7687b538a7c9b66e1816ee806e83269488c7433f556f2f9033a6f5929ad9  ./dev/probe/R34Audit.lean
    47ea669a586f3600a44b506c2dfb1adb4ed5588b5762289072f1b17995387245  ./dev/probe/R34Carrier.lean
    866286ecb748f73db292a8667052ce78486f3920283846a01a00254281fa7ba9  ./dev/probe/R34Instances.lean
    67f8fa1016cff5916b55f1059c3b16648825b600ec6d9299d8a0a07ca4eaf586  ./dev/probe/R34Row3.lean
    0f62da1471bb9243b5a8318e08e112d119f539f52467847817fe8c5ab5c24538  ./dev/probe/R34Row4.lean
    45a6b264081a83f11a6689c1e64c07d1551a120a19dab59cdc058f338fbec79f  ./dev/probe/R34Transfer.lean
    2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5  ./dev/probe/run.py
    ba6b6a18ce025700f12e91b1bd5e40be65c44f733fbd5ff5c739d8418664949b  ./dev/probe/runs/001-Imp/Imp.lean.txt
    191eb1a670806775d7aca76cee54600a46f3ae45d2b60179098335b5fc8ead93  ./dev/probe/runs/001-Imp/log.txt
    cb908f51f735d9557d5808d0a06288ca6b847c2207fa97d493318f5e4bb72599  ./dev/probe/runs/002-R34Carrier/log.txt
    9557909a960c63b8e95bc4146e4842782076a56b26f424eb1a7dcfc901ec34eb  ./dev/probe/runs/002-R34Carrier/R34Carrier.lean.txt
    bf048967574b93f633ffef44994a3a0fa271f39f84068ee2b58d62d0f4a2fb3a  ./dev/probe/runs/003-R34Carrier/log.txt
    47ea669a586f3600a44b506c2dfb1adb4ed5588b5762289072f1b17995387245  ./dev/probe/runs/003-R34Carrier/R34Carrier.lean.txt
    c6c270e15fb66851dd3731230ad68b4883d282f1f54b78a6270b19b698e00bac  ./dev/probe/runs/004-Scratch1/log.txt
    a11bb9502c35daeb585d5d1210c6bfcecb6b08c94f30145f363bdee403162126  ./dev/probe/runs/004-Scratch1/Scratch1.lean.txt
    62c75ea29eac2e04b9bda783c5876edbf06de068266e3a41e1f7e6ef2af37553  ./dev/probe/runs/005-R34Row3/log.txt
    4053279b356255bb2bf9fbebed5dd5d595b08a9fa614adaa69ff2ae920a2a364  ./dev/probe/runs/005-R34Row3/R34Row3.lean.txt
    cfe6ea891420631de0388ab8031548445f5a516ca21d54763ebdba0a5233fc9e  ./dev/probe/runs/006-R34Row3/log.txt
    67f8fa1016cff5916b55f1059c3b16648825b600ec6d9299d8a0a07ca4eaf586  ./dev/probe/runs/006-R34Row3/R34Row3.lean.txt
    e0aeb6e59747f74b5b8a93fca065a000c1091c280462432368e9b41ecfb88c13  ./dev/probe/runs/007-R34Row4/log.txt
    0f62da1471bb9243b5a8318e08e112d119f539f52467847817fe8c5ab5c24538  ./dev/probe/runs/007-R34Row4/R34Row4.lean.txt
    228269ebbdf83770d4763a255801b7477bc72704a50b871c31f7b8cdebad6e62  ./dev/probe/runs/008-R34Instances/log.txt
    f749ef4e304816844df500c69d9d62a78499c163b1fb0e9251f0f6eb2aad3fac  ./dev/probe/runs/008-R34Instances/R34Instances.lean.txt
    f2e05f45a03dc7ca0786378237a3577a70eb9d2cca00623b5468ed629b564198  ./dev/probe/runs/009-Bis1/Bis1.lean.txt
    fe0b85489333a7a44870ecf246feb5a6285816687890fdf9087ac76f2ff82759  ./dev/probe/runs/009-Bis1/log.txt
    56f5a15cf918b5f8c2ae1504f2e35fefeadbeb5b49d0b5d829c99953f06cda11  ./dev/probe/runs/010-Bis3/Bis3.lean.txt
    8845ad7fe3c492c56a37edb4c51a1858cff7afc740afbeb28cc63b81f85dfef4  ./dev/probe/runs/010-Bis3/log.txt
    cbbe3b0ebbc58d868fd0ac66597406df0f7b50d0dad76dfae0ef903c5e10bf16  ./dev/probe/runs/011-Bis3/Bis3.lean.txt
    074b47a04828ac1bff1fef632954d9f9c4c95ca7e7198b6decd8ec11eeab0777  ./dev/probe/runs/011-Bis3/log.txt
    7e06a0b127001a9392d9f41771973a676b52a9b01dae6e22ec6057b143c21845  ./dev/probe/runs/012-R34Instances/log.txt
    2688fbcb25ab1db6ad5a8cd307ae4e13a3aaf7acafcfb07e87849879cd32cb9d  ./dev/probe/runs/012-R34Instances/R34Instances.lean.txt
    411ab29ddda0ced91c9284a516607f8d4c2b2cdff280f70040a3930e577f6c26  ./dev/probe/runs/013-R34Transfer/log.txt
    0e331a2bc4f5ba2d0dce6dff1b5e987acd8c8f2b2877b091d94827ab24b91303  ./dev/probe/runs/013-R34Transfer/R34Transfer.lean.txt
    10defc9c510d5856fc543a066b7b0fc643c845ce0bd29f58bbb7e4c3ab368e67  ./dev/probe/runs/014-R34Transfer/log.txt
    45a6b264081a83f11a6689c1e64c07d1551a120a19dab59cdc058f338fbec79f  ./dev/probe/runs/014-R34Transfer/R34Transfer.lean.txt
    31d73eab94a2b5cc5794db6413a4524785574e42ff09e5d0930927e6829ded40  ./dev/probe/runs/015-R34Audit/log.txt
    47a7f04932ae16d65c2680b94e54899feb0e78d16699ef5f5be57414f510c5bd  ./dev/probe/runs/015-R34Audit/R34Audit.lean.txt
    08d9f2ac397ee923c9b39a4949bb1eade89f77bd427bb9c2e2ebc4f64f8867cf  ./dev/probe/runs/016-R34Audit/log.txt
    c3ba7687b538a7c9b66e1816ee806e83269488c7433f556f2f9033a6f5929ad9  ./dev/probe/runs/016-R34Audit/R34Audit.lean.txt
    cdd4454cd82d27ae128d0f471751e72e9ff269d00f3cc38d828da66f189445f7  ./dev/probe/runs/017-AuditNeg/AuditNeg.lean.txt
    2e374f2586abd49eda18f8ac57fa74d7197dcc79496e25a0ed3ee873d329c7d3  ./dev/probe/runs/017-AuditNeg/log.txt
    d58004e97f03c4b732a52596a5e63687c32977870d4419fc1fb8e66bb83e05d0  ./dev/probe/runs/018-R34Instances/log.txt
    866286ecb748f73db292a8667052ce78486f3920283846a01a00254281fa7ba9  ./dev/probe/runs/018-R34Instances/R34Instances.lean.txt
    d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434  ./environment/build.py
    375fd000bd99e01894c8dbf96fb77b89e950d97400144620ee4025c0c97bc2b8  ./environment/environment.json
    c34f954e7b2a68af2684af706c628195b70b62074109b3b439ed3c4e2d576f91  ./PROOF_DAG.md
    7cdd5809e3b60dbc04a3f2a7672431b15b2ae4f27e59d59ce01997bbc3a72aa0  ./REPORT.md
    fa3b0d916575fa9a808248a79f5ded6ab003e488014123b08a651b1c312cb72f  ./source/R34Audit.lean
    47ea669a586f3600a44b506c2dfb1adb4ed5588b5762289072f1b17995387245  ./source/R34Carrier.lean
    866286ecb748f73db292a8667052ce78486f3920283846a01a00254281fa7ba9  ./source/R34Instances.lean
    67f8fa1016cff5916b55f1059c3b16648825b600ec6d9299d8a0a07ca4eaf586  ./source/R34Row3.lean
    0f62da1471bb9243b5a8318e08e112d119f539f52467847817fe8c5ab5c24538  ./source/R34Row4.lean
    0239695da8edf34984156ea9231f71894f59557cc48e058b57fcab9f55746980  ./source/R34Transfer.lean
    bc39991757c5ab4516fa796d9e6a0808bdf610ba765891b6492747d1fc4c7a87  ./SPEC.md
    820986c3e03bf67767a48f5137f95e24b13bf2e42d7372bdaf16f2bf25615e55  ./TARGET_FREEZE.sha256

Compiled objects (`objects/`, `dev/probe/objs/`):

    f3e9d68872a710860f098b79e316d19bf272ac0fc144ee25eb3da6065beda404  ./dev/probe/objs/R34Carrier.olean
    9c303d59218bc11f8a6b3f53e9b3ec5e70dbfcad214c43b68272f03a82817856  ./dev/probe/objs/R34Instances.olean
    126a810859e1b83528bef822513aef51d50ac005060f7251aea1fe25274c38cd  ./dev/probe/objs/R34Row3.olean
    ca418e6dde6fcb9be39226c4d235332a57c60690cfe458e205d13defa283e08d  ./dev/probe/objs/R34Row4.olean
    17f7abe709f43170469a88b9787bc96c9218be9f4b3f7762529663174a356f63  ./objects/R34Audit.olean
    f3e9d68872a710860f098b79e316d19bf272ac0fc144ee25eb3da6065beda404  ./objects/R34Carrier.olean
    9c303d59218bc11f8a6b3f53e9b3ec5e70dbfcad214c43b68272f03a82817856  ./objects/R34Instances.olean
    126a810859e1b83528bef822513aef51d50ac005060f7251aea1fe25274c38cd  ./objects/R34Row3.olean
    ca418e6dde6fcb9be39226c4d235332a57c60690cfe458e205d13defa283e08d  ./objects/R34Row4.olean
    9f2e5e621e629ced53a77652b3b543e19bcc088eff24792c5f7a5713f9fb15d8  ./objects/R34Transfer.olean
