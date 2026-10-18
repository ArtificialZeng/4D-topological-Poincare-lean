# Compact ordinary position — final author PASS

2026-10-17. CompactOrdinaryPosition.lean is frozen at
4d2d7792de26b841899b65083592451bfa270d11bc1c1bf7ab40582d069f4aa0.

All four public theorems concern arbitrary compact S, with globally smooth disk and external proper self-transverse immersed planes. The old OrdinaryDiskPosition/TwoSidedOrdinaryPosition proofs are reused in this separate source, replacing closed-ball self-separation by the new actual ambient-buffer compact-S theorem. Original sources were not edited.

The fourth theorem exists_relative_two_sided_ordinary_position_of_protected_curves genuinely removes the mixed protected-triple input. It takes differentiable countably indexed curves that contain the actual external hits of fixed source branches. A real relative curve-avoidance perturbation first avoids all these curves on K while quantitative C0/C1 stability preserves self/external transversality. The original protected-triple condition is then derived from fixed source germs and consumed by the two-sided producer. The same final g retains every output: immersion on S, self-transversality and finite exceptional source set, finite K external hits with whole external source, transverse coincidences, ordinary fibres on both sides, arbitrary value/derivative accuracy and a compact support inside W.

The theorem does not assume whole-disk uniqueness of the original boundary values or final ordinarity. It still needs initial self/external transversality (supplied by the separate compact simultaneous producer), the actual protected-hit curve cover, and K inside the allowed region. It does not assert that every open-half-disk intersection lies in K; that requires the actual stable interior-capture step. The external source in this module is Complex, not an arbitrary manifold.

Official Lean 4.35 direct final compile session15048: exit0, empty log. Fresh author session67726 rebuilt CompactWhitneySelfPosition and RelativeCurveAvoidance from source, then this entire own source, followed by all FOUR public axiom queries. All three source logs are empty; all four public declarations use only the standard three axioms. Explicit immediate source/object/environment/checker hashes were unchanged. Older family/reference/Mathlib prerequisite caches were reused; this is not a transitive rebuild or independent peer review.

Evidence: compact-ordinary-evidence/verification.json and logs.
Freeze: CompactOrdinaryPosition-source-freeze.json.
Reproduction: verify_compact_ordinary.py (requires an empty new object directory).
The same-directory olean is available for actual consumers.
