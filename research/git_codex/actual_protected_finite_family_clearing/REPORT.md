# Actual protected finite-family clearing

The frozen `protectedFiniteRegularClearingTarget` is proved by `protectedFiniteRegularClearingTarget_holds`. It strengthens the existing actual noncompact finite-family clearing with an arbitrary closed ambient obstacle Q. All prior family/relative-homotopy/boundary-germ/regular-step outputs remain. Additional output `ProtectedAgreement f g Q` states complete pointwise fibers over every Q value and equality of original source germs at f-preimages of Q.

## Actual geometry and induction

The geometric hypotheses are explicit: each disk has finitely many interior parameters meeting Q, its actual current interior intersections with the stationary surface avoid Q, and its chosen boundary exit avoids Q. Alongside the old pairwise disk/no-triple/regular-position assumptions these feed the existing constructed unit-disk move; no clearing map or successful avoiding trace is assumed.

In each step the protected ambient obstacle is `otherDisks δ i ∪ Q`; the movable source region is `f ⁻¹' (boundaries δ ∪ Q)ᶜ`. This gives the actual whole moving trace in Q-complement, not just endpoint avoidance. Existing complete disk deletion proves strictly decreasing total finite hits, preservation of every remaining Position, and boundary agreement. Any fiber over Q lies outside the moving source patch; the pointwise fixedness and supplied source germs yield ProtectedAgreement. In the finite induction the Q-fiber equivalence transports the initial hit-avoidance condition to the next actual surface; no new avoidance is assumed at later stages. Regular steps concatenate using the already proved smooth regular concatenation theorem. The empty family is handled by explicit initial smoothness/immersion/properness, without a Nonempty index premise.

## Actual consumers

`exists_clearing_preserving_moving_range` retains every target output and proves, for every point y of any given moving map whose whole image lies in Q, `moving y ∈ range g ↔ moving y ∈ range f`. `ProtectedAgreement.moving_ledger` therefore transports an existing complete intersection ledger through the stationary clearing. It does not itself construct that original ledger or source patches.

`ProtectedAgreement.postcompose` transports the exact fiber/germ statement from the actual working region using the preimage obstacle. In particular the original moving sphere need not be entirely inside that work region: use Q_V=e⁻¹Q and return by e. The other existing family pushforward preserves the regular-step and disk conclusions. This postcomposition fact is proved without requiring injectivity of e; the other geometric conclusions still use their original injectivity/local-diffeomorphism assumptions.

## Verification

Official Lean4.35.0. Six final modules: Target002/Core002/Main002/Raw001/Consumer003/Audit002, all exit0, zero warnings. ALL11/private0/generated0; only propext/Classical.choice/Quot.sound; no owned axioms/unsafe/partial/implementedBy. Raw is textually the entire frozen quantified statement, and its elaborated type matches Main. Sources and objects are bound to successful receipts in VERIFICATION.json. All intermediate failures and style warnings retained. Audit001 used the earlier successful Consumer001 object during a subsequent failing source edit, so it is explicitly excluded from final acceptance; Audit002 audited the successful Consumer003 including postcompose.

## Remaining scope

This is a conditional geometric producer with explicit original position and avoidance data. It does not automatically supply original finite cross-disk geometry, endpoint choices, two-dimensional disjoint source arcs, or the initial hlast ledger. Native original-X construction using the common finite work region is the next consumer. It is not embedded Whitney disks, prescribed-framing completion, the full DET, infinite Casson standardness, actual handle cancellation, or the Poincare theorem. A bounded independent semantic review is pending. No supplier files were modified or rebuilt.
