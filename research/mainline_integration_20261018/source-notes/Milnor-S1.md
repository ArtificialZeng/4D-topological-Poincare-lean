# Direct published route for the first smoothing input

Root visually checked the original scanned pages, independently of the worker's reading.

Source: John Milnor, *Microbundles, Part I*, Topology 3 Supplement 1 (1964), https://webhomes.maths.ed.ac.uk/~v1ranick/papers/micro001.pdf . Printed p.58 contains Theorem 3.1 (homotopic pullbacks over a paracompact domain are isomorphic) and Corollary 3.2 (a microbundle over a paracompact contractible base is trivial). Section 6, printed pp.65–69, supplies the direct germ proof. These are PDF pages 6 and 13–17.

The current `Microbundle.GermEquiv` expresses an actual section-preserving, projection-preserving open partial homeomorphism. Milnor's germ language must be converted to chosen representatives on a common open section neighborhood. Needed Lean work includes pullbacks, restriction, constant/identity pullback comparisons, the parameterized openness result of Lemma 6.4, locally finite germ pasting (6.6), finite interval subdivision (6.8), and locally finite lifted composition (6.9).

Decision: prioritize this direct known theorem for S1. The newly ported ordinary-bundle covering-homotopy theorem remains useful infrastructure but does not prove its microbundle analogue. A full Kister–Mazur ordinary-bundle representation theorem need not precede this route. Neither this source check nor a named target discharges S1. The noncompact rank-four smoothing input remains separate.
