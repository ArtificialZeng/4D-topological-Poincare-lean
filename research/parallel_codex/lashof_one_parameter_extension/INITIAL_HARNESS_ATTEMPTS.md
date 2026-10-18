# Preserved initial audit attempts

The first formal fresh1 run compiled the unchanged mathematical source with
exit0/zero diagnostics and verified exact accepted prerequisite source/object
matches. A Python loop variable named `loader` then shadowed the Lean reader
text, raising TypeError while generating AllDeclarations.lean, before any axiom
reader ran. `evidence-initial-loader-name-shadow/` retains that entire attempt
and its original runner. Only the Python variable name was repaired, and a new
initially empty final evidence/objects directory is used for the rerun. The
frozen mathematical source SHA is unchanged.

An initial inline receipt checker also resolved every freeze path relative to
the peer directory; TimeCover's freeze includes project-relative source paths.
It stopped before saving a receipt check. `check_receipts.py` now follows the
recorded two path conventions and requires the expected hash at the actual
path; UPSTREAM_RECEIPT_CHECK.json records every matched physical path.
Neither issue is a Lean proof/source failure, and no old artifact was edited.
