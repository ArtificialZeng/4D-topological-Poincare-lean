# Connectivity of the actual sequential open-embedding limit

`formal435/Poincare4D/TowerLimitConnectivity.lean` proves seven declarations for the reference's actual `DifferentialGeometry.SeqSystem A` and its quotient direct limit `S.Lim`. It imports only `Topology.DirectLimit.Basic` and Mathlib's simply connected space API. Neither a manifold structure nor a CW/Whitehead theorem is used.

The main sufficient criterion, in namespace `Poincare4D.TowerLimitConnectivity`, is:

```lean
simplyConnectedSpace_lim_of_eventually_nullhomotopic
  (S : DifferentialGeometry.SeqSystem A)
  [∀ k, PathConnectedSpace (A k)]
  (hkill : ∀ k (a : A k) (p : Path a a),
    ∃ m : ℕ, ∃ h : k ≤ m,
      Path.Homotopic (p.map (S.isOpenEmb h).continuous)
        (Path.refl (S.map h a))) : SimplyConnectedSpace S.Lim
```

`Path.Homotopic` is nonemptiness of an actual endpoint-fixed path homotopy. The criterion allows the later stage to depend on the particular stage loop; no single common killing stage is assumed. A successor version, `simplyConnectedSpace_lim_of_successor_nullhomotopic`, applies when each actual successor bonding inclusion kills all loops.

## Actual compact lifting and the forward argument

`exists_continuousMap_stage_factor` factors **every continuous map from any compact space** through an actual stage. The reference's compact-stage representation places its compact image in one inclusion range. Pointwise preimages define the factor. Because the actual limit inclusion is an embedding, continuity of its composite implies continuity of that factor. No separation or nonempty-domain hypothesis is needed. In particular, compact finite graph maps are covered by this general factorization statement.

`pathConnectedSpace_lim` moves two actual representatives to the maximum of their stages, joins them there, maps the path into the limit, and casts its endpoints using the proved inclusion compatibility. Its nonempty witness comes from stage zero.

`loop_nullhomotopic_of_eventually_nullhomotopic` applies compact factorization to the actual interval-domain loop. Injectivity of the stage inclusion makes the two lifted endpoints equal, so the lift is a genuine based stage loop. It obtains an actual later-stage nullhomotopy from `hkill`, maps that homotopy into the limit, and casts the endpoints back to the original basepoint. The mapped loop is proved equal to the original loop pointwise; the mapped constant loop is proved equal to the original constant loop. Thus the conclusion supplies an actual nullhomotopy of the original loop, not merely a claim about an unspecified homotopy type.

The simply connected space conclusion then follows from Mathlib's proved path-connectedness plus loop-nullhomotopy criterion.

## Exact reverse criterion

`exists_stage_homotopy_of_incl_homotopic` proves that if two same-endpoint stage paths become homotopic in the limit, they are already homotopic after an actual later-stage inclusion. It continuously factors the compact square-domain homotopy through some stage, moves this factor and the original paths to their common maximum stage, and uses injectivity of the limit inclusion to verify both time boundaries and the fixed endpoint equations.

Consequently `simplyConnectedSpace_lim_iff_eventually_nullhomotopic` proves the exact equivalence between actual limit simple connectedness and the displayed eventual stage-loop filling criterion, under path connectedness of the stages. It does not merely offer a stronger unverified sufficient hypothesis.

## Remaining geometric obligations

This module is a generic direct-limit result. It does not assert that any Casson tower supplies a particular `SeqSystem`, that its finite stages are path connected, or that its child handles give the required actual loop fillings. Those remain geometric inputs to be constructed and checked in the tower application. The module assumes neither simple connectedness nor a Euclidean homeomorphism of the limit as a field. It adds no general sphere-nullity premise to a Poincare endpoint, and it does not complete Casson-handle or four-dimensional Poincare formalization by itself.

## Verification

Lean 4.35.0-rc3 built the frozen module successfully with 1699 jobs, no warnings and no errors. The seven-declaration axiom audit exited 0 and found only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or extra axiom. The source hash is `8efaa8a1bfce89b9a94c6ccc73346162287adb0d9be25607aab80526338f361a`.

`build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log` preserve the commands, results, and hashes of the frozen module, the reference `SeqSystem.Basic` source, and the Mathlib simply-connected criterion. These sources remained unchanged throughout verification. No reference source, earlier module, or main aggregate was edited.
