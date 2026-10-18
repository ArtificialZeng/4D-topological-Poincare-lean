# DS-012 — statement-fidelity audit against the contract

Contract: integration `4ba190dbbb76cfb56f942c28c62778bd961bc7a5`,
`coord/tasks/DS-012-AMBIENT-RADIALIZATION.md`.  Deliverable: `AmbientRadial.lean`
(proof commit `2cd5fd4f7a49f366ee77107ece1c771d0648afc0`, receipt
`DS-012-API/20261018T175329Z`, 96 owned declarations, standard three axioms).

| contract clause | Lean declaration | verdict |
|---|---|---|
| `E4 = EuclideanSpace ℝ (Fin 4)` | `abbrev E4` | exact |
| `P0 = ({0}ᶜ : Set E4)` | `abbrev P0` | exact |
| arbitrary `ι` with `Countable ι` | `variable {ι} [Countable ι]` on every theorem | exact; no nonemptiness or finiteness assumed |
| original `q : ι → P0`, `Function.Injective q` | `(hinj : Function.Injective q)` | exact |
| `LocallyFinite (fun i => ({q i} : Set P0))` | `(hLF : LocallyFinite …)` | exact |
| `∀ i, norm(q i) < 5/16` | `(hbound : ∀ i, (q i) ∈ boundSet)` with `boundSet = {x \| ‖x‖ < 5/16}` | exact definitionally |
| construct an actual `H : P0 ≃ₜ P0` | `H : P0 ≃ₜ P0` in `AmbientRadialization` / `exists_ambient_radialization_core` | exact |
| `∀ x, 5/16 ≤ norm x → H x = x` | `fixed : ∀ x, bound ≤ ‖(x:E4)‖ → H x = x` | exact |
| `∀ i, norm(H (q i)) < 5/16` | `inside` | exact |
| whole positive rays through distinct images are disjoint in `E4` | `rays : Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))` with `posRay x = {y \| ∃ t : ℝ, 0 < t ∧ y = t • x}` | exact ("whole" = the `t > 0` scalars, no bounded truncation) |
| `∀ ε > 0, {i \| ε ≤ norm(H (q i))}.Finite` | `finite` | exact |
| arbitrary positive bound `R` preferred | `exists_ambient_radialization_gen (R : ℝ) (hR : 0 < R)` with the same four conclusions | delivered (scaling reduction) |
| exact `5/16` specialization | `exists_ambient_radialization_core` | delivered |
| no global compact-support requirement added | none in any statement | satisfied |
| empty/finite/infinite indices valid | `Nonempty`/`Finite` not required anywhere; `[Countable ι]` only | satisfied |
| calibration: collinear `q_n = e0/(16(n+1))`, singleton family locally finite in `P0`, centers in the bound, run the producer, output genuinely radially separated, `H` cannot be the identity on all centers | `qInf`, `qInf_locallyFinite`, `qInf_bound`, `calibration_infinite` (`¬ (∀ n, H (qInf n) = qInf n)`) | delivered |
| a simpler real `Fin 2` collinear calibration may precede | `calibration_fin2` (`¬ (H (q2 0) = q2 0 ∧ H (q2 1) = q2 1)`) | delivered |
| reuse the listed producers | DS003 corridors, CountableRadialSelection (via the `e : ι ↪ ℕ` device), BoundedFinitePointMove, LF pasting machinery | used as prescribed; no reproving of the point-move library |

## Notes / honest deviations

* The LF-pasting interface of the contract (`CL-001`, `Homeomorph.ofLocallyFiniteClosedCover`)
  expects a **closed** cover; my pasting is over the pairwise disjoint **closed supports**
  `closure (U i)` plus their **open** complement, so I proved the choice-based pasted map directly
  (`exists_paste`, with the support invariance `image_eq_of_fixes_compl`, the
  `mem_nhds_compl_iUnion` neighbourhood input, and the pointwise continuity via
  `ContinuousWithinAt.congr_of_eventuallyEq`). This is a proof-engineering deviation, not a
  statement change.
* The general-`R` theorem is proved independently by scaling reduction rather than by making the
  core polymorphic in `R`; both statements are available, and the `5/16` core is *not* derived from
  the general one (no circularity).
* No integration acceptance and no peer review: the receipts are author-side
  `AUTHOR_KERNEL_PASS_PENDING_PEER`.  The original Freedman/Poincaré theorem remains unproved.
