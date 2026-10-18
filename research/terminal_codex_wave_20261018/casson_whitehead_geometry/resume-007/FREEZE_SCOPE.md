# Authored freeze scope

artifact-sha256.json freezes all three new mathematical sources, the native auditor source, build.py and verify007.py, environment.json, frozen-before.json, source-sha256.json, verification.json, final progress.json, SPEC.md, HANDOFF.md, this scope note, all evidence/ files, and all own objects/ and objects-final/ files.

The manifest itself is excluded to avoid self-reference. Root/orchestrator-controlled RESUME.md, STEERING.md, process.json, previous-process.json, events.jsonl, stderr.log, any exit.json/FINAL.txt, and later root review/acceptance files are excluded because they may be appended or supplied externally. The root steering and acceptance receipt observed during verification are separately hashed in evidence/final/hashes-before.json and hashes-after.json. This exclusion does not permit the author to rewrite prior frozen directories.

No source, object or final evidence will be changed after this freeze. Root owns subsequent independent review and integration.
