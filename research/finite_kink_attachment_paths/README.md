# Actual block and finite-family attachment paths

Root-authored single-source batch. No existing canonical or frozen proof was modified.

`blockPathConnected` uses the already proved homotopy equivalence of the actual finite-kink block to its actual pinched interval. The interval quotient is path connected because the entire source interval is; both trajectories of the actual inverse-composite homotopy are retained when transporting the path back. This works for zero kinks.

`markingPoint` is an actual point of every outer solid torus, obtained from the circle coordinate at zero and the zero normal vector. For an arbitrary path-connected parent and any indexed family of the actual child blocks, `joined_parent_to_child` concatenates a path in the actual parent to its attaching point with the mapped actual child path. The joining equality is the actual adjunction coherence, not a path or connectivity assumption on the quotient. `joined_parent_to_point` exhausts genuine quotient representatives. `familyPathConnected` follows by concatenating paths through one actual parent point; the family index may be empty and need not be finite. The disjoint union of multiple children is never assumed path connected.

The terminal `nextPathConnected` specializes this result to the concrete `FiniteKinkActualChildren.Next parentSign count childSign`. Parent and each child have independent arbitrary finite kink counts, including zero; no connectivity assumption is added to this terminal theorem. The original quotient topology is retained.

There are six public declarations including three named instances. The author gate freshly recompiles the complete source and queries every declaration, records the complete actual imported source/configuration hashes, and rejects placeholders, nonstandard axioms and unresolved imports. See the actual `evidence/verification.json` for its result. Independent review is separate.

This is path connectivity, not simple connectivity, target contractibility, a new fundamental-group computation, a manifold atlas, preferred framing or Casson standardness.
