# Desktop regression ledger — every delivered module recompiled against the current banks

Round-3 re-verification: each scope below was rebuilt with **its own** prepared `compile.py` /
`environment.json` (`python3 compile.py <abs source> <Module>`).  Every one returned `exit_code 0` and
the **same source SHA256 as at delivery**, so no shared-dependency drift has invalidated a Desktop
deliverable.

| Task | Module | compile exit | source SHA256 |
|---|---|---|---|
| DS048 | `OriginalSpanDisk` | 0 | `23570ef427bb29c468eb291e09e82eff34fa4a8a1c988bfafb5cc916ef9b7f13` |
| DS049 | `HigherHalfCover` | 0 | `5160f582dbc93305bca1b7c9caf46eb1c09d2cfa6c53015caf650fb2eac0939c` |
| DS050 | `ThreeEquatorCover` | 0 | `09eb0eb999f8b8ac6c573037d775e9d5f9334ccf49502304b660149d0cca900f` |
| DS051 | `RegularTargetHomeomorph` | 0 | `577aeabec612acb435fd9c8108835d6f6af267ac62519889ff5ffc5e9c23a6f7` |
| DS052 | `FiniteParameterGermDescent` | 0 | `d61b06acb378eeff731b370d1bc44310ece00a98b94709b076c9111cd81ff845` |
| DS053 | `OrderedCellTrace` | 0 | `249ec3b07f992a572a78ddfd8336c33518c1aab3a81bf49098e008e6a2fc6652` |
| DS054 | `LowIndexCut` | 0 | `85f9a1feea2fed6e5ae8a4afb5a8621fc017852e13532a54b35c335c5e5284cb` |
| DS055 | `BufferedManifoldSelection` | 0 | `b8ef807ce3306c76478b818bfe4ee03692cb7b53d03010155420866bda62c999` |
| DS056 | `OriginalTopcellHoleFamily` | 0 | `341429967c269136a8e76bfa86a6aecc96a82da80ab0262b9f3a217c023a6426` |
| DS058 | `OriginalAnnularBuffer` | 0 | `ffb927f9d30018188a9db0c065aa3bc408631372205cb92ef1670bf91027e5e7` |
| DS059 | `CrossBatchHoles` | 0 | `574c785030f1b683cdc0f5cf0e7ebfac1005435f1fc314bdd0ca92039cee117f` |
| DS060 | `GroupedAnnularHoles` | 0 | `d95e70277c87bd865be99b5384f82690d09e096d65e718dd7aa0d8962e4ee559` |
| DS061 (Desktop part) | `FiniteRunGrouping` | 0 | `886349f80f49658c2580cf2db403f81b7aab77cc22c41532e5193779c4959e6d` |

All terminals of these modules were audited at delivery to the standard three axioms
(`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, `admit` or custom axiom exists in any of them.
DS057 (Desktop part) is the preserved partial module `OriginalPerforatedCarrier` with three of the seven
conclusions and is frozen; its remainder was completed by Codex at `3b3e7a80` and consumed at `866bb0fb`.

## Cross-worktree state at this verification

* integration HEAD `531efa87`; no new `deepseek-*` Desktop dispatch exists.
* DS-062 (`deepseek-actual-product-endpoint`) is CLI work: its scope now contains
  `ActualProductEndpoint.lean`, `HANDOFF.md` and `evidence/` on top of the prepared environment, while
  the CLI branch head is still `b586fa58` — source and receipt are left for host commit as the BRIEF
  instructs.  No Desktop probe, build or edit was made there.
* Codex froze the original puncture smoothing milestone (`fd4c2189`, `fd5eefd4`); DS-061 prefix is
  `CX-FINITE-RUN-PREFIX: AUTHOR_COMPILED`.

The Desktop queue is therefore clear; work resumes when a new dispatch addressed to this worktree lands.
