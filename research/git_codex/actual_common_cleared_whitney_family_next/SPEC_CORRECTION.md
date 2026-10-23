# Cross-disk iff scope correction

The intended output always concerned two parameters IN the closed unit disks.
The first compiled statement in spec commit 7209f0f23 wrote the final clause as
`∀ w, w ∈ closedBall 0 1 → δV i z = δV j w ↔ δ i z = δ j w`.
Lean parsed the last body as `(w ∈ closedBall 0 1 → δV i z = δV j w) ↔ ...`.
This was exposed by Core001: introducing the membership hypothesis failed.
Target001 was statement-checking only; no proof of that erroneous type is claimed.

The corrected Target002 explicitly writes
`∀ w, w ∈ closedBall 0 1 → (δV i z = δV j w ↔ δ i z = δ j w)`.
The before/after source snapshots and Core001 failure are retained. The change
restores the original documented mathematical meaning and adds no hypothesis.
Root was notified immediately before rebuilding the target or continuing proof.
Only the corrected target may be used by the final proof/raw/gate.
