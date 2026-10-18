# Geometry foundations source release — round-trip PASS

Archive: `geometry-foundations-20261018.zip` (99,355 bytes; 55 files).
SHA-256: `326f8a01339b283f5326ae54b5265e64758b4470ac94f283333a9e1ace6acc4b`.

The exact final ZIP was CRC-tested and extracted into `roundtrip-extracted/`. Its immutable payload manifest was checked, then its portable verifier freshly compiled all13 complete source files with official Lean4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every source had zero diagnostics. The native compiled public census agrees with all33 declarations; all33 transitive axiom queries use only `propext`, `Quot.sound`, and `Classical.choice`. Evidence: `roundtrip-evidence/verification.json`; exact command: `roundtrip-command.json`.

The existing Mathlib/package dependency caches were reused read-only. This is not a full Mathlib rebuild or a newly claimed transitive dependency audit. No bundle target objects could fall back to those dependencies. The final ZIP contains exactly13 Lean sources, Apache2.0 license, portable pinned Lake configuration/verifier, scope and declaration lists, historical dual-version author evidence, and independent-review index/reports. It contains no compiled objects, caches, chat logs or unfinished geometric sources. All13 original foundation sources remain byte-identical.

Historical4.36.0-rc1 records are explicitly pinned to `fbc1661a327737928fe9d69b74f7deaa09eecfbc`, not current master. Both historical aggregate records have exactly the same13 source hashes. Large old per-header dictionaries are omitted only in clearly labelled independent-review excerpts, bound to their full-original SHA-256; the historical full author results and axiom logs are included.

One initial environment attempt rejected a nonexistent unused Cli path before compiling any source. The failure log and command are retained. The actual successful round-trip uses only existing read-only dependency directories; no Lean source or archive payload was changed for that adjustment.

The original Poincare/Casson project remains incomplete. These are classical foundational formalizations and reusable API candidates. No upstream approval/merge is promised; the first PR is separate. README also records the two upcoming same-name upstream declarations: this frozen real-scalar4.35 bundle must remove those duplicates before coexistence with a future branch containing them.

Release packaging is complete. No new theorem, PR action, or extra validation is pending in this task.
