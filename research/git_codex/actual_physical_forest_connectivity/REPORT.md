# Actual original-R physical finite-forest connectivity

Task: CX-ACTUAL-PHYSICAL-FOREST-CONNECTIVITY. Author: Codex proof engineer. Status: author compiled; independent mathematical milestone acceptance remains separate. No Git/Engine or old source modifications.

## Exact new consumer

For the SAME `R : OriginalRealization U`, original stage indices `m ≤ n`, physical trace `Sᵉₐ := e ⁻¹' retainedSet R a`, and `K := ConnectedComponents Sᵉₙ`, define the natural maps

* `q : K → ConnectedComponents (retainedSet R n)` by the actual physical inclusion into W;
* `b : K → ConnectedComponents Sᵉₘ` by the actual original-stage inclusion.

`retainedStarEdges R e hmn` is EXACTLY DS123 `starEdges q`, filtered by `b(edge.1) ≠ b(edge.2)`. It does not use or assert the invalid implication `b i = b j → q i = q j`. The actual bottom/top edge Finsets discharge K-finiteness internally from the fixed predecessor. Each selected edge is non-loop, has equal q-values and different b-values.

`original_bottom_forest_connectivity` and `original_top_forest_connectivity` then prove:

Given T containing Sᵉₘ, endpoints p_edge/q_edge in Sᵉₙ representing the two prescribed deep physical components, and a JoinedIn T for EACH selected finite edge, ALL actual x,y in Sᵉₙ with equal q-values are JoinedIn T. The bottom ambient is P, the top ambient is U throughout.

These terminal statements have NO extra finite-components, local-path-connectedness, component-path, original-stage-inclusion or desired final all-points connectivity hypotheses. The selected-edge endpoints and JoinedIn paths are explicit still-undischarged GEOMETRY inputs, intentionally provided for DS147 + actual halfhandle-family realization. Endpoint distinctness is not needed for this consumer and is not claimed here.

## Proof and reuse

`original_retained_stage_antitone` is derived from the already-proved literal identity `retainedSet R a = (interior (filledHull (R.exhaustion a)))ᶜ`, actual exhaustion inclusion and existing filledHull_mono. No selected j/k or alternate original R is introduced.

`componentMap` is a small quotient adapter for a genuine continuous map, using Mathlib connected-image containment; both maps evaluate exactly on mk. DS123 starRoot/starEdges and `eqvGen_starEdges_iff` are consumed verbatim, not re-proved. The relation lift uses existing actual deep physical LPC to join points in a common deep component; if b-values are equal, actual middle LPC produces a path already contained in T. Otherwise it concatenates the supplied finite edge path with the two actual deep-component paths. EqvGen transport yields the all-points conclusion.

## Mathematical source and limitations

Freedman, *The topology of four-dimensional manifolds* (1982), §10, printed pp. 440–441, local `research/sources/freedman1982.txt` lines 3474–3497 (second improvement). This packet formalizes the finite component-merger CONNECTIVITY consumer underlying that improvement.

It does not construct new embedded arcs/halfhandles, realize edge paths, round corners, prove a relative (5,4) exchange, construct cofinal back-and-forth neighborhoods, establish reverse/global π₀ injectivity or surjectivity, prove DET or a product structure, or complete the original Poincaré theorem. True halfhandle geometry and later cofinal exchange remain separate obligations.

## Validation and frozen handoff

Official Lean 4.35.0: ActualRetainedComponentMaps-002, PhysicalForestConnectivity-001 and ActualBottomTopForestConnectivity-001 all exit 0 with empty logs. ONE Audit-001 covers ALL32 owned declarations (including generated auxiliaries): modules 19/7/6. Every transitive axiom set is contained in propext/Classical.choice/Quot.sound; owned axioms, unsafe/partial/implementedBy are rejected. Seven precise critical declarations additionally have actual #print axioms output.

The actual physical finite/LPC supplier is fixed at `96aa87da06eb83186cdef54f89971a91fc80c6ba`. Infinite-point supplier `d8986edf19666a64c7fbe26c807d08a9a2a2579f` is for DS147 and NOT required/imported here. Existing DS123 source hash is recorded as provenance without mutating its files or rebuilding it; root will pin its existing Git candidate if needed.

Root owns Git commit and formal handoff; exact selected files are in host-files.txt.
