# Preliminary semantic read — not final certification

The initial four-declaration candidate has been read in full. No author files were edited and no peer compilation has been started. The author is revising the finite-fibre route to use ordinary differentiability; the final SHA and statements must be reread before any final result.

The initial topological proof is sound: continuity on compact K and the T1 target make the selected fibre compact (the written proof uses T2 X to view K as closed); local injectivity isolates each fibre point, and an actually compact discrete subspace is finite. Merely being a discrete subset of a compact space would not suffice without compactness of the fibre itself; the proof does establish that missing condition.

The strict derivative proof is separately useful. Finite-dimensional source over a complete nontrivially normed field converts the injective derivative into an anti-Lipschitz linear map. Strict differentiability supplies a whole-neighborhood Lipschitz error smaller than the inverse anti-Lipschitz constant; the sum remains anti-Lipschitz and hence injective. No target completeness, target finite dimension, surjectivity, or equal dimension is used. The zero-dimensional source is covered by the native linear anti-Lipschitz theorem's subsingleton branch.

For finiteness alone, strict differentiability and C1 are excessive. Native HasFDerivAt.eventually_ne in Analysis/Calculus/FDeriv/Equiv.lean only needs ordinary differentiability and an anti-Lipschitz derivative, and gives isolation of the selected fibre at its centre. Its HasFDerivWithinAt analogue can even limit differentiability to the compact K. Such isolation is weaker than local injectivity, so the eventual final report must not conflate these two conclusions.

Native ingredients actually read: HasFDerivAt.eventually_ne and HasFDerivWithinAt.eventually_ne (FDeriv/Equiv.lean), HasStrictFDerivAt.approximates_deriv_on_nhds (InverseFunctionTheorem/FDeriv.lean), LinearMap.injective_iff_antilipschitz (Normed/Module/FiniteDimension.lean), IsCompact.finite (Compactness/Compact.lean), and the discrete-subspace criteria (DiscreteSubset.lean).
