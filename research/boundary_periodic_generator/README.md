# Generator carried by the actual periodic core

`BoundaryPeriodicGenerator.lean` evaluates the already proved whole-plumbing circle coordinate on the actual periodic zero section. The local branch is constant and the outside branch is the actual reparametrized once-traversed circle; reversing that outside branch gives a map homotopic to negation. The resulting homotopy equivalence has exactly the actual core inclusion into the whole plumbing as its forward map. Nullity after composition therefore controls maps from the whole plumbing.

Frozen SHA-256: `c43b3a3b5acdcd383f9b0513febb34ce53242c0e9db5f2f4d8c895928a78c4a2`. Actual build: 3443 jobs, zero warnings; 12/12 public axiom queries use only the standard three axioms. Fresh independent review: `research/boundary-periodic-generator-semantic-audit.md`.

No generator field is supplied. The target of the homotopy equivalence is the whole plumbing space, not its boundary. This does not establish a framing or a four-dimensional handle cancellation.
