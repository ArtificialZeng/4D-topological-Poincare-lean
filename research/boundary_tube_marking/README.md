# Protected actual attaching mark

`BoundaryTubeMarking.lean` actually composes the child's full outer solid-torus coordinates with the parent's actual protected boundary tube and the actual closed boundary inclusion. The resulting `attachMap` is a closed embedding into the actual parent space. Its central marking is pointwise the proved actual generator. The entire attaching image avoids the old complete compact outer collar, and hence the retained outer mark. No tube, local-inverse or generator premise is supplied.

Frozen SHA-256: `5a58d0f0740f7ca22d06defdc9de602b686954825674bf5106ac3bcce8815771`. Lean 4.35.0-rc3 build: 3463 jobs, zero warnings; all 10 public axiom queries use only the standard three axioms. Independent review: `research/boundary-tube-marking-semantic-audit.md`.

The map uses the actual protected tube. No identification with a required zero framing, handle cancellation or four-manifold recognition follows from this parameter map alone.
