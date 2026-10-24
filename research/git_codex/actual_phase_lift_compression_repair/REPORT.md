# Two-lift compression sphere: model defect and verified construction repair

Task CX-ACTUAL-PHASE-LIFT-COMPRESSION-REPAIR. Codex desktop, agent/codex-desk. Original target frozen at b1f95f50a before the proof. Mathematical source: Freedman (1982), Lemma 4.2, printed p.388, research/sources/freedman1982.txt lines1313–1321. This packet proves a corrected construction prerequisite, NOT all of Lemma4.2.

## What was wrong in our model

Historical roundedCompressionMap factors through R x C via p ↦ (theta(height p), ell(height p) • sxy p). The actual globally continuous jointCap therefore supplies an explicit contraction to d(0). Both single_phase_rounded_nullhomotopic and original_single_phase_producer_is_nullhomotopic were kernel-checked in diagnostic398996d62. Historical smoothness, native rank, cap signs and incidence theorems remain valid for that formula, but do not certify the intended algebraic-dual class. This is a formalization/model defect, not a counterexample to Freedman's theorem. Prior sources and history are retained.

## Actual repair and theorem

Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds constructs from the original tree/no-terminal/incoming-chart/generator data, arbitrary 0<delta<pi and arbitrary positive requested collar bound:

- ONE actual immersed filling d, obtained once from the original producer, with a smaller positive collar width;
- the original phase and radial profiles with all endpoint, derivative and margin controls;
- an actual smooth immersed source sphere, using theta on its lower side and theta-2*pi on its upper side;
- the lower cap marked pointwise by J(delta,z), the upper cap by J(-delta,z), and the original central cylinder by the original angular sweep.

The two local real lifts agree only where the actual radial profile is in the plateau. Phase periodicity supplies overlap equality there; local equality transfers native smoothness and derivative injectivity. No global equality of the two cap transitions is asserted. Both branch rank premises of the local transfer lemma are proved internally from the original native cap and cylinder producers; they are not additional inputs to the final target.

## Scope and remaining obligations

This removes the specific single-real-lift formula from the candidate construction. It does NOT prove that every corrected sphere is non-nullhomotopic, nor yet prove the required torus-surgery homotopy/homology class or its full algebraic-dual property. Those require the actual opposing surface and intersection/Whitney-loop argument.

The old whole-image/signed-incidence theorems concern the old sphere. They must be transported to this SAME corrected witness before downstream use; different existential witnesses must not be silently equated. Further gaps are the distinguished torus/surface intersection, relative transverse perturbation, group-labelled intersections and Whitney-loop nullity, prescribed framing, embedded disks/DET, infinite Casson standardness/shrinking and actual handle cancellation/product/smoothing.

## Verification

Six final official Lean4.35 receipts: Target001, Germs002, Smooth002, Markings002, Core002, Audit001; exit0, zero warnings, matching current source/object/log. Strict all-owned gate includes the two historical-null diagnostics: ALL22/private0/generated5, transitive closure89026, only propext/Classical.choice/Quot.sound; no owned axioms/unsafe/partial/implementedBy, exact raw consumer and actual supplier checks PASS. Failed diagnostic builds are retained and are not accepted results. Unchanged dependencies were not recompiled. Independent semantic review pending. Full original theorem remains incomplete.
