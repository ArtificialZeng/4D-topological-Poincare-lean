# Literal closed-tube exterior pi1 — author compiled

The actual inclusion of the complement of the whole closed radius-s tube into its ambient X induces a bijection on fundamental groups at every original exterior basepoint. Exterior path connectedness is produced internally. If the actual ambient X is simply connected, this same literal exterior is simply connected.

## Exact input and output

Namespace `Poincare4D.ClosedTubeExteriorPi1`. Inputs are `{X : Type} [TopologicalSpace X] [T2Space X]`, `hs0 : 0 ≤ s`, `hsr : s < r`, an actual `O : Opens X`, and the SAME actual full tube `T : (Ball3 r × Circle) ≃ₜ O`.

The principal theorem is:

```lean
closedTubeExterior_inclusion_bijective
  (hs0 : 0 ≤ s) (hsr : s < r) (O : Opens X)
  (T : (Ball3 r × Circle) ≃ₜ O)
  [PathConnectedSpace X] (x : closedTubeExterior hsr O T) :
  Function.Bijective (FundamentalGroup.map
    (subsetToAmbient (closedTubeExterior hsr O T : Set X)) x)
```

`closedTubeExterior_pathConnected` has the same true tube/radius inputs and `[PathConnectedSpace X]`, and returns `PathConnectedSpace (closedTubeExterior hsr O T)`. `closedTubeExterior_simplyConnected` instead takes `[SimplyConnectedSpace X]` and returns `SimplyConnectedSpace (closedTubeExterior hsr O T)`. Exact checked elaborated headers, including the literal overlap square and every basepoint, are in `build/Audit-001.log`.

No exterior path-connectedness, desired fundamental-group certificate, given nullhomotopy, changed tube, or trajectory condition is a final input. `s = 0` is permitted as well as the intended positive cutoff. The removed set includes the radius-s face: it is precisely the existing `closedTubeSet hsr O T`, the range of the SAME T on `closedBall 0 s × Circle`, with the original identity normal-ball inclusion.

## Substantive proof

`intersection_square` consumes the compiled geometry theorem `annulusTube_inclusion`: the actual exterior/tube intersection inclusion after `annulusTubeHomeomorph` is exactly the given T after DS110's literal `tubeInclusion s r`. The SAME normal vector and unchanged Circle parameter occur on both sides. The codomain is the full literal intersection, not a local replacement or chosen smaller overlap.

`intersection_inclusion_bijective` uses DS110's proved model result at the actual annulus preimage basepoint. It transports along actual homeomorphism maps and the genuine ContinuousMap composition identity. As in the root zero-core proof, a congrArg of the whole bijectivity property transports the map equality without an invalid nondependent rewrite. Both injectivity and surjectivity are derived.

`tube_pathConnected` obtains actual ball simple connectivity from DS109 with `0 < r` derived from `hs0.trans_lt hsr`, then uses the unchanged Circle product. `intersection_pathConnected` uses DS110's actual three-annulus simple connectivity and the geometry homeomorphism. Thus both path connectedness and genuine nonemptiness of the literal overlap are supplied.

The existing `open_cover_pi1_replacement` reverse-PC producer derives actual exterior path connectedness from PC(X), the true open cover and overlap. Its full actual inclusion-map theorem supplies both pi1 directions at the arbitrary original x. Its SC corollary proves the final SC result with the actual X hypothesis. No Van Kampen framework or normal-radius theorem is duplicated.

## Provenance and verification

- Geometry input: `actual_closed_tube_complement_coordinates/ClosedTubeComplementCoordinates.lean`, exact source SHA256 `8158e96eb1e4fe3e039c0e63ff8bcac61f0a101d98b470bfdc7917fb27a6c03d`, matching successful author receipt 003. Existing objects reused.
- DS110 input: `DS-110-three-annulus-pi1/ThreeAnnulusPi1.lean`, source SHA256 `7fd135bac44e72c98aa08f7ffaac1fe01c99a58e901e68b6a84ff44c01c25fc9`, parent-supplied host commit `b2a80fa85b75d1ca43c736e07a7d8fa6db8e10ca`. Existing model objects reused.
- The own environment prepends own objects, geometry objects and DS110 objects to the root `native_environment.json` bank. Exact selected object/source hashes and original bank hash are in `source-manifest.json`. No unchanged dependency was rebuilt.
- Official Lean 4.35.0 actual changed-source compile: `build/ClosedTubeExteriorPi1-002.json` / `.log`, exit 0, zero warnings.
- First all-owned gate: `build/Audit-001.json` / `.log`, exit 0, all 7 owned declarations, transitive axioms only `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial or implementedBy declaration. Principal terminal `#print axioms` separately gives the same standard three.
- Current own source/log/environment hashes were matched to the successful receipts. Receipts record real process start/completion UTC, exact command/cwd, before/after source hashes, environment and log hashes, and elapsed time. The earlier first-pass elaboration diagnostic is preserved and is not counted as successful verification.

Status: author-compiled and all-owned audited, frozen for parent consumption. No Git/index/state operations or old/frozen/source-reference edits were performed.

## Remaining frontier

The native incoming/outgoing bridge and the actual canonical level complement at its prescribed cutoff are root/DS111-owned successors. This generic result retains the actual ambient level's PC or SC hypothesis; it does not infer SC(level) from SC(W). It proves neither a critical crossing map nor global working-middle simple connectivity, dual spheres, Whitney/DET, cancellation or a proper product. The original theorem remains unproved.
