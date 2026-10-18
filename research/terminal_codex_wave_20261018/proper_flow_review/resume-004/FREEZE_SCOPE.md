This NONAUTHOR review freezes all review-authored files, evidence,
four fresh object files and preserved mechanical setup-attempt history.
The self-referential manifests FINAL_REVIEW_FREEZE.json and artifact-sha256.json
are excluded from their own file map. Externally controlled RESUME.md,
STEERING.md, process.json, previous-process.json, events.jsonl, stderr.log,
exit.json, FINAL.txt and root-acceptance.json are excluded. They are not
reviewer mathematical outputs and may be supplied by the root/orchestrator.
Any finalize.log is excluded runtime progress; the final results and full
native logs are separately frozen under evidence/.
No acceptance receipt is written by this reviewer. Imported sources, objects,
earlier reviews and canonical/reference/tool/config files remain read-only.
Exact imported file hashes are recorded before, after and at finalization.
