# Finite simultaneous attachment relative retract

The frozen general target has an actual Lean proof. This is a general topological assembly lemma with explicit geometric premises, not an unconditional theorem about the original Casson Stage.

## Existing quotient and exact statement

`FamilySpace i f` is definitionally the existing `DifferentialGeometry.Topology.AdjunctionSpace (totalInclusion i) (totalAttaching f)`. `totalInclusion` maps `(j,a)` to `(j,i_j a)`; `totalAttaching` maps it to `f_j a`. Its points and relations are the same finite topological coproduct attachment used by existing DG multi-attachment constructions (e.g. CoreBandGluing and PuncturedCapping), not a newly invented relation.

For finite κ (including empty), compact A_j, Hausdorff B_j and X, continuous injective component maps, disjoint parent attaching ranges, closed K_j, child strong deformation retracts onto K_j ∪ range i_j and a parent strong deformation retract onto P, the only cross-geometric condition is `i_j(a) ∈ K_j → f_j(a) ∈ P`. The conclusion is a strong deformation retract of the actual simultaneous quotient onto `familyLower '' P ∪ ⋃ j, familyCell j '' K_j`.

An equivalent directly usable producer `exists_family_relative_retract_of_total_injective` consumes aggregate `Injective (totalAttaching f)` instead of separately proving component injections plus disjoint ranges. This is the form intended for root's actual Stage successor attaching map. Pairwise parent range disjointness is a sufficient condition for aggregate injectivity, not asserted as logically necessary for all quotient deformation retracts. No separation between a child core and its own attaching set, or between P and the attaching sets, is required.

## Actual new proof

`FiniteAttachmentCoproduct` proves aggregate injections, exact component range membership and coproduct core closedness. It constructs a continuous componentwise child homotopy on the actual Σ B. Joint continuity uses the real `prodComm` and `sigmaProdDistrib` homeomorphisms and the coproduct continuity theorem. The index is retained at every time, and every original attaching point and every core point is fixed. The coproduct endpoint belongs to the exact union of all child cores and the complete aggregate attaching range.

`FiniteAttachmentMain` then uses the already proved genuine two-phase `AdjunctionRelativeAssembly.exists_adjunction_relative_retract` once. This reuses the whole-seam first phase and the actual closed-cover second phase, instead of recopying their proofs. The final set is proved equal to the indexed parent-plus-cores set with all original maps unchanged. No successful quotient retract, final homotopy, future compatibility or new geometric data is assumed.

The proof includes an empty-family resident and a nonvacuous two-interval attachment: each interval is actually contracted to its zero endpoint, with two distinct parent points. A separate theorem proves the final spine is proper, by showing the first interval's point 1 lies outside it. This tests a real contraction rather than only a reflexive univ example.

## Formal evidence

All 7 final modules exited 0 with zero warnings. The complete owned gate checked ALL 49 / PRIVATE 0 / GENERATED 17. Source, archived source, log, object and environment snapshot bindings all match. See `TARGET_FREEZE.json`, source-bound receipts and `VERIFICATION.json`. The expanded raw theorem has precisely the frozen original contract. Full owned declaration audit includes generated and private declarations, transitive standard-three-axiom checks, and rejects unsafe/partial/implementedBy declarations. Failed ordinary elaboration attempts remain recorded. No supplier rebuild or foreign mathematical edits occurred.

## Scope and remaining consumers

The child SDRs, parent SDR, closed cores, original attaching injectivity and core-overlap condition remain explicit inputs. Actual Stage successor identification is root's separate task. This package does not prove a full Stage SDR or supply manifold/boundary geometry.

Root's direct source audit clarified that whole-Stage SDR is not itself the missing hypothesis in Freedman 4.4. Section 4.3/4.4 requires stronger mapping-cylinder boundary layers and annular/shadow geometry. This general SDR therefore does not count as eliminating that geometric input. No new full-Stage SDR task is started by this handoff. Infinite Casson standardness/shrinking, embedded framed Whitney disks/DET, handle cancellation, same-W product and the original topological Poincaré theorem are still unproved here.
