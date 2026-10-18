Freeze all review-authored files, all seven fresh objects and all evidence.
Exclude only self-referential FINAL_REVIEW_FREEZE.json and artifact-sha256.json,
and externally controlled RESUME.md, STEERING.md, process.json,
previous-process.json, events.jsonl, stderr.log, exit.json, FINAL.txt and
root-acceptance.json. An optional finalize.log is runtime progress; the actual
native logs and final checks under evidence/ are frozen. Root acceptance remains
separate. This reviewer writes no imported/older source, evidence, object,
canonical/reference file, toolchain, configuration or receipt.
