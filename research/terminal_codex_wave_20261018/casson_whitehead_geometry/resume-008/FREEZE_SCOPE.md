# Authored freeze scope

artifact-sha256.json freezes all three new mathematical sources and Audit008,
build.py, verify008.py, environment.json, frozen-before.json, source-sha256.json,
verification.json, final progress.json, SPEC.md, SIGNATURE_AND_PRODUCERS.md,
HANDOFF.md, this note, all evidence/ files and all objects/ and objects-final/
files. Whole-source final objects are the authoritative audited objects.
Development logs remain as honest failed/successful attempt history.

The manifest itself is excluded to avoid self-reference. Root/orchestrator
controlled RESUME.md, STEERING.md, process.json, previous-process.json,
events.jsonl, stderr.log, any exit.json/FINAL.txt and later root review/acceptance
files are excluded because they may be appended or supplied externally.
Observed steering and prerequisite acceptance receipts are separately hashed
in the final before/after evidence. This exclusion does not permit author
writes to earlier frozen directories.

No authored source/object/final evidence will be changed after this freeze.
Root owns independent review, acceptance and canonical integration. The freeze
is an artifact hash commitment, not a claim the full relative recognition
problem or original Poincare formalization is complete.
