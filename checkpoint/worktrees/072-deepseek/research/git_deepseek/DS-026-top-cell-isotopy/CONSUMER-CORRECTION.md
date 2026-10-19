# Correction to the DS-025 `ShellConsumer` description

The theorem in `research/git_deepseek/DS-025-top-cell-shell/ShellConsumer.lean` (commit `99ce9398`)
is valid as stated and is retained.  Its handoff description was **wrong** in one point:

* Wrong: "the regular-family notion is the standard one (`LashofHandleContract.RegularFamily`'s
  `regular` field is `IsLocalHomeomorph` of the evaluation map), so the lemma is stated at the Mathlib
  level".
* Correct: `LashofHandleContract.lean:24–27` requires
  `IsLocalHomeomorph (fun z => (z.1, f z))` — i.e. the **parameter-preserving total map**, not the
  evaluation map alone.

Consequently the consumer must be instantiated on the parameter-preserving total map
`fun z => (z.1, f z)` (whose `IsLocalHomeomorph` is the project's actual regular-family hypothesis),
not by adding a local-homeomorphism hypothesis on the evaluation map `f`.  `ShellConsumer`'s
`IsLocalHomeomorph f` (evaluation map) is a **different, stronger** statement; it must not be read as
the project's regular-family assumption, and the handoff's claim to that effect is withdrawn here.
No file is modified: `ShellConsumer.lean` stays as the Mathlib-level lemma it is; only this
description is corrected.
