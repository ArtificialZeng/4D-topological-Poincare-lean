# Retained finalization bookkeeping correction

The source/native/kernel gate passed on its first independent run (session
55456 exit 0). A separate post-gate finalizer (session23666) failed before
writing a final manifest: the supplemental fresh-link record had lexical paths
relative to the repository, whereas the finalizer ran from the peer directory.
The failed assertion was `q.is_symlink()` in finalize.py:26, not a proof,
source/cache drift or compiler failure. The first supplemental record and
finalizer bytes are retained. The link record now uses absolute lexical link
paths; all actual links, targets and hashes were unchanged. Only peer metadata
was corrected. The finalizer is rerun after this correction.
