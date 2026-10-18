# Independent actual two-end Morse review

PASS for `exists_actual_both_end_morse_approximations`. The complete frozen
`ActualEndMorse.lean` source was read, freshly compiled into a new independent
directory with official Lean 4.35.0, and checked by compiled module ownership
census. There is exactly one public declaration and no private helpers or
additional generated public declarations. Its axiom query uses only
`propext`, `Classical.choice`, and `Quot.sound`. Source compilation has no
diagnostics. The driver session 16927 finished with exit 0.

The theorem calls the existing strong controlled-end producer exactly once.
Its output retains that same U, capped W, actual cap and chart witnesses,
contractibility, simple connectivity, simple connectivity at infinity, both
end inclusions, retractions a/b, proper end-fixed homotopies R/S, and the same
exhaustion K with all five StepControl clauses. No separate existential cap
choice is identified with the first one.

The compatible smooth atlas c on the unchanged puncture topology and its
smooth-manifold property hc remain explicit inputs. The open U receives its
actual restricted atlas and smooth groupoid instance. The actual W uses its
previously proved product/half-space charted structure, with its genuine
boundary. No Boundaryless instance is imposed on W.

The seed f on this W is constructed by the accepted nonnegative smooth proper
exhaustion theorem. Its restrictions along bottom:P and top:U are smooth by
the actual open-subspace/product inclusion formulas, and proper by the
already proved properness of each complete end inclusion. The independently
accepted global approximation theorem is then applied separately to these
two actual restriction functions. It produces two globally smooth proper
Morse functions f0 and f1, each uniformly within distance one of its
corresponding restriction of the SAME seed f. The conclusion concerns every
point of both complete ends, not compact subsets or merely selected tails.

The source SHA-256 is
`522eb5abb8de8c988781655cf68163ce6c5ea09904f348f41c96f96949f38e85`.
All 6,240 actual import-header sources including implicit Init, selected
cached objects and loader artifacts, and recorded controls remained fixed
across the independent check: 55,767 tracked hashes. All 52 selected research
objects have independent proof evidence, including the generic global Morse
producer. The author ActualEndMorse object is excluded. This independently
rebuilds the one new source, while reusing the identified prior dependencies.
The reused driver's initial progress label says `fresh1/all2`; the actual
compiled census, axiom log and final verification correctly record all ONE
public declaration.

Evidence: `evidence/verification.json`, `compiled-declarations.json`,
`generated-public-census.json`, exact source/cache manifests and commands.

This does not yet extend f0/f1 to a boundary-compatible function on W, make
the whole W interior Morse, prove compatible smoothing exists, supply handle
calculus or prove the original Poincare theorem. Those are separate consumers.
