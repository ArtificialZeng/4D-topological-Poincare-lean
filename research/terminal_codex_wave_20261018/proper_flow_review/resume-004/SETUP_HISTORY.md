Two pre-compilation mechanical setup stops are preserved.

setup-001: the old author005 artifact manifest contains a stale events.jsonl
hash. Examination also identified the old author006 event-stream mismatch.
The final gate excludes only those two historical orchestrator event streams
and records both expected/observed hashes; every other locked entry is strict.

setup-002: the reviewer gate compared the full recursive closure to the author's
four-source direct-header manifest. The corrected gate compares all recursive
headers against the full frozen native cache set and checks the four direct
source-header entries separately. This is a reviewer infrastructure correction.

Neither attempt invoked Lean or produced a mathematical object. Final native
builds, loader runs and owned audit all passed. Author proofs/evidence were not
patched. An unsuccessful read-only ps query was denied by the sandbox; no
permissions, security settings or configuration was changed.
A Python py_compile syntax check also attempted its default external bytecode
cache and was denied. Subsequent syntax checking used ast.parse with python3 -B,
and finalization runs with -B. No external cache write succeeded.
