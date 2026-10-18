# Official Lean 4.35.0 stable toolchain

Installed and verified on 2026-10-16; no existing formal435 or reference source was edited by the installer. Existing rc3 toolchain and evidence were retained. No source migration or project compilation was performed by this installation step.

Official latest release was independently checked at both the official browser redirect and the official GitHub API. Both resolve to the non-draft, non-prerelease `v4.35.0`:

- [Official release](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
- [Official latest API](https://api.github.com/repos/leanprover/lean4/releases/latest)
- [Official tagged release API](https://api.github.com/repos/leanprover/lean4/releases/tags/v4.35.0)

Official asset: `lean-4.35.0-darwin_aarch64.tar.zst`, asset id 634574458, exactly 570422530 bytes. The SHA-256 digest supplied by the official GitHub release-asset metadata and independently computed from the complete downloaded archive agree:

`c0c6f34f35ba1dcc5c4a5fd106fefab9eb5e8469712624dd2c868d51b63177c2`

The archive was extracted only after this comparison succeeded and its paths were checked. Installation path:

`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64`

Actual executable output:

```
Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)
```

This verifies the installed official toolchain version. It does not assert that the project's source has already compiled under this toolchain; that requires the separate isolated stable migration/build gate.

Evidence:

- `official-release.json` / `release-metadata.json`: original official release response, asset digest, URL, size and response metadata.
- `official-latest.json` / `latest-verification.json`: independent latest-stable resolution.
- `expected-sha256.txt`: expected digest transcribed from the official asset metadata.
- `installation.json`: downloaded size and SHA-256, archive-path checks, extraction result, actual executable versions and binary hashes.
- `download.log`, `archive-list.log`, `extraction.log`, `lean-version.log`, `lake-version.log`, `binary-file.log`.
- `install_stable.py`: reproducible installer/checker used in this step.
