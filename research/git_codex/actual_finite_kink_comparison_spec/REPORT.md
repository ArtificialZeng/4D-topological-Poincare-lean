# Actual quotient → finite kinky model: first missing geometric bridge

2026-10-22. Bounded source specification, **not a new proved/compiled theorem**. No author source edits, compiler runs, model calls, or changes to mathematical completion accounting. C4 owns triangular isotopy; Claude owns the standard block atlas. Neither is duplicated here.

## Verdict and immediate nonduplicate task

The first safe independent consumer is **an actual finite cut-and-paste presentation of the SAME original prescribed quotient**: one outside source-disk bundle with the actual finite holes, plus one actual sheared local quotient per original representative, glued along their literal original solid-torus ports. Derive all port equations from the source points, not as assumptions. This can run while C4's isotopy is pending.

Do **not** yet state a universal `PrescribedPlumbingQuotient G r ≃ₜ FiniteKinkPlumbing.Space sign` from generic G alone. Two real specifications remain:

1. C1's generic S is merely compact; the earlier producer additionally asks ContractibleSpace S, not disk topology. With no self-pairs, even an interval S and the flat immersion d(z)=(z,0) satisfy these kinds of generic hypotheses. S×normalDisk is then not the 4D standard handle. The actual original consumer has the genuine lens/disk comparison and must be used for the full model bridge.
2. C4's endpoint is `(reflection left w, reflection right u)`, with independent actual signs of `left.B` and `right.B`. Existing `KinkyPlumbing.signedSwap negative` applies the **same** `planeTwist negative` to both factors. No equality of these two determinant signs is a field of generic G/P. The generic X has no orientability or fundamental-group premise. This is a precise missing orientation compatibility lemma for the real application, **not a counterexample to the actual simply connected application**. The C4 path correctly retains both signs and must not be silently weakened.

## Existing source contracts (small read set)

1. C1 `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_plumbing_collision_classification/source/PlumbingCollisionQuotientTarget.lean`: namespace `Poincare4D.ActualPlumbingCollisionClassification`.
   - `CompactParameters S r := S ×ˢ closedBall (0:ℂ) (r/2)`.
   - `prescribedPlumbingSetoid G r := Relation.EqvGen.setoid (fun p q => originalPlumbingStep G p.val q.val)`.
   - `PrescribedPlumbingQuotient G r := Quotient (prescribedPlumbingSetoid G r)`.
   - `actualPlumbingQuotientTarget_holds`: actual kernel equality and `IsClosedEmbedding e` into the same X, with `[p] ↦ G.H p`, original zero section unchanged. Collision target also supplies one true open neighborhood.
2. Same scope `PlumbingCollisionBoundary.lean`:
   - `step_source_interior` and `prescribed_eq_or_interior`.
   - `original_boundary_quotient_eq_iff G r p q hp`: for original frontier source p, `[p]=[q] ↔ p=q`.
   - `HANDOFF_FINAL.json`: author candidate **ALL43 / 12 proof modules / 11 generated / 0 private**, std3/safety, exact raw collision and quotient consumers; author sealing, host commit was not asserted in that handoff. This specification reuses those receipts, without rerunning them.
3. C1 `actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean`:
   - `CompatiblePlumbingData`, same positive delta/rho, `jets.rooms`, original centers, original Lambda changes and exact branch matching.
   - `plumbingTransition l r = r.Lambda.symm ∘ swap ∘ l.Lambda`.
4. CD `actual_finite_plumbing_rooms/source/FinitePlumbingRoomsTarget.lean`:
   - `FinitePlumbingRooms.source_disjoint/source_pairwise`, one common radius; G.delta ≤ that radius.
   - Original source closed disks lie in interior S via G.source_interior. Finite labels/centers come from P, not a new arbitrary placement.
5. C4 `actual_triangular_plumbing_isotopy/source/TriangularIsotopyTarget.lean` (ACTIVE, read only): `normalDet`, `reflection`, `triangularNormalizationTarget`, `signedPlumbingTransitionTarget`.
6. CD `stable435/formal/Poincare4D/{KinkyPlumbing,GlobalSelfPlumbing,FiniteKinkPorts,FiniteKinkQuotient,FiniteKinkMarkedAttachment}.lean`.
7. Claude `actual_three_stage_smooth_atlas/source/SmoothAtlasTarget.lean` and `KinkCharts.lean` (ACTIVE, read only): actual standard `diskChart`, `portMap`, `plumbSwap`, `kinkPlumbingTarget`. These are on the already existing standard block; they do not identify C1's arbitrary original quotient with that block.

## Exact proposed new original-coordinate definitions

All names below prefixed `ActualPlumbingCutPresentation` would be NEW; this is a specification, not compiled source. Existing G/P/H remain unchanged. Let `I := P.representatives`, `Label := I × Bool`, `c(i,false)=i.val.val.1`, `c(i,true)=i.val.val.2`. Retain I itself, with finite enumeration postponed.

For a>0 and r>0 set N=`closedBall (0:ℂ) (r/2)`, and D=`CompactParameters S r`.

- `OutsideBase G a := {z : S | ∀ l : Label, a ≤ dist z.val (c l)}`; `Outside G a r := OutsideBase G a × N`.
- `LocalDomain G i a r := {p : D | dist p.val.1 (c(i,false)) ≤ a ∨ dist p.val.1 (c(i,true)) ≤ a}`.
- Define `stepAt G i p q` by the **i-specific literal** originalPlumbingStep equations: left and right base displacements in ball G.delta and right displacement pair equal to `plumbingTransition (G.jets.left i).change (G.jets.right i).change` applied to the left pair. No H equality enters the definition.
- `LocalPiece G i a r` is the Quotient of LocalDomain by the equivalence closure of `stepAt G i`; equality is not defined to be its desired ambient image.
- `Trace G a r := Σ l : Label, sphere (0:ℂ) a × N`.
- `outsidePort ⟨l,u,w⟩ := (c l+u,w)`, with membership proved from actual finite source separation.
- `localPort ⟨(i,b),u,w⟩ := ⟨i, [(c(i,b)+u,w)]⟩`; its range is in the corresponding actual local quotient.
- `ActualCutAdjunction G a r := AdjunctionSpace (localPort G a r) (outsidePort G a r)` using the existing ordinary adjunction topology.

The source point `(c l+u,w)` is identical on both ports. Their equality in the global quotient is therefore derived by reflexivity, not supplied as a desired gluing compatibility premise.

## One exact raw task and output equations

Freeze a new `actualOriginalCutPresentationTarget : Prop` with the exact native X classes used by G, then the following binders/conclusion (the above definitions fix every new symbol):

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
  (P : IsolatedDoublePointPacket d S)
  (G : CompatiblePlumbingData d S P)
  (rmax : ℝ) (hrmax : 0 < rmax),
  ∃ a r : ℝ, 0 < a ∧ a < G.delta ∧ 0 < r ∧
    r < min rmax G.rho ∧
    -- genuine deep-interior confinement of every original step
    (∀ i (p q : CompactParameters S r), stepAt G i p.val q.val →
      dist p.val.1 i.val.val.1 < a/2 ∧
      dist q.val.1 i.val.val.2 < a/2) ∧
    -- actual quotient topology and exact pointwise source maps
    ∃ h : ActualCutAdjunction G a r ≃ₜ PrescribedPlumbingQuotient G r,
      (∀ p : Outside G a r,
        h (adjunctionLower _ _ p) = Quotient.mk _ (outsideParameter p)) ∧
      (∀ i (p : LocalDomain G i a r),
        h (adjunctionCell _ _ ⟨i, Quotient.mk _ p⟩) =
          Quotient.mk _ p.val) ∧
      (∀ p : CompactParameters S r, p.val.1 ∈ frontier S →
        h (adjunctionLower _ _ (originalBoundaryOutside p)) =
          Quotient.mk _ p)
```

`outsideParameter` and `originalBoundaryOutside` are literal subtype inclusions with unchanged `(z,w)`, membership proved from G.source_interior. The contract must additionally export the two actual port maps as closed embeddings and their finite disjointness, rather than install these as input assumptions. Original source-boundary parameters are fixed pointwise; no new E, theta or twist reparametrizes them.

**Nonvacuity:** this task permits arbitrary finite nonempty I and all actual left/right changes, without beta injection, P empty, standard signs, desired homeomorphism or desired port equations as input. It also handles I empty and S empty. It is intentionally valid for generic S; full disk recognition is not yet asserted.

## The genuine small geometric leaf and why it is bounded

For each actual transition write its exact equations with p=(xL+u,w), q=(xR+v,t):

From `right.Lambda(v,t) = swap(left.Lambda(u,w))` one gets

- `v + A_right t = B_left w`, hence `‖v‖ ≤ ‖B_left‖ ‖w‖ + ‖A_right‖ ‖t‖`;
- `B_right t = u + A_left w`, hence `‖u‖ ≤ ‖B_right‖ ‖t‖ + ‖A_left‖ ‖w‖`.

These are exact real-linear equations, no isotopy or determinant choice. Finiteness of I gives one operator-norm bound; taking r small confines both bases inside a/2. Choose a<G.delta once from the already proved actual disjoint closed source disks. Thus all quotient identifications occur strictly inside exactly one actual local domain. Outside and every port are untouched; different local pieces cannot acquire a hidden shared equivalence class. This strengthens `step_source_interior` by a quantitative uniform confinement and is the first genuinely missing geometric lemma.

The remaining presentation proof is substantive original quotient bookkeeping: finite closed cover D by Outside and the actual LocalDomains; all overlaps are the actual source solid tori; equivalence classes never cross distinct local pieces; descend maps both ways and prove their values on every generator; obtain homeomorphism with actual quotient topologies. It concretely produces the same outside/local decomposition consumed by FiniteKinkPlumbing, rather than another abstract existence wrapper. Existing adjunction separation/descent APIs should be reused; do not reprove the already accepted H collision/kernel theorem.

## Where C4 is and is not needed

- **No C4 path:** step confinement, finite source-hole disjointness, actual original cut presentation, exact outer marking and literal same-point port coherence. Explicit triangular equations suffice.
- **Explicit coordinate changes suffice locally:** rewrite the two original chart expressions in Lambda coordinates; prove affine/CLE derivative/transition identities and genuine chart-target containment. These alone do not respect the unchanged whole outside attaching maps.
- **C4 path then further geometry:** replace the local sheared plumbing diagrams by standardized signed diagrams while extending the change over the actual outside collar, fixing the original outer attaching solid torus. The currently frozen C4 target supplies an everywhere real-linear time path and inverse, fixing `(u,0)`; it does **not** supply compact spatial support or identity on the solid-torus port `(u,w)` for nonzero w. A spatial cutoff of a time-dependent linear map is not automatically a diffeomorphism. The relative support/port-straightening construction is therefore another actual producer, not a formal invocation of the endpoint path.
- **Signs:** prove the orientation compatibility of actual left/right normal determinants from the genuine original working-space geometry before selecting one Bool per kink. Do not assume this pairwise desired sign equality as raw success to a purported original-data producer. If the application only gives simply-connectedness, the route from it to the needed actual orientation must be explicit.
- **Source disk and markings:** use the original lens/disk E and source plane comparison, not arbitrary contractible S. A planar move of the actual finite source holes to the standard FiniteKinkPorts centers must include its exact full outer-boundary and port parametrizations. Arbitrary prescribed outer E can reverse orientation, so do not demand orientation-preserving affine inner ports together with an incompatible fixed outer map without checking E.

## Final existing model consumer, still not discharged

`FiniteKinkPlumbing.Space sign` is `AdjunctionSpace (localPorts sign) FiniteKinkPorts.outsidePort`; it has `port_coherence`, actual compact/T2 instances, original inclusion embeddings and `outerMark`. `FiniteKinkMarkedAttachment` consumes exactly that whole standard outer marking. Claude's actual `diskChart`/`plumbSwap` atlas uses this same block and signedSwap. The final new bridge must construct an equivalence from the actual cut presentation to this existing block, with commutative local/outer port diagrams and **pointwise whole original attaching-region comparison**, not merely an unmarked homeomorphism or agreement on the core circle.

No inspected supplier currently performs that original-to-standard comparison. The proposed independent task above stops exactly before the relative sign/port/source standardization gap, while retaining all data it needs.

## Mathematical locator and faithful scope

Freedman, *The topology of four-dimensional manifolds*, JDG 17 (1982), **§2 Example 1, printed pp.375–376**, defines a kinky handle as a PAIR from finitely many self-plumbings away from the attaching region; p.376 states the signed-pair classification as an exercise. Printed **pp.376–377** then identifies the attaching solid torus and its parallel-circle/linking convention. Local text read: CD `research/sources/freedman1982.txt`, lines820–868. The exact sign formula has OCR overbars and should be checked against the scan when connecting orientation conventions; no OCR-derived altered signed map is introduced here. Printed p.394 footnote8 / existing CandidateTargets retain the later Kirby-zero/model test, which is **not** supplied by any of the above.

This report certifies a bounded source-level specification, not proof of any new target, semantic acceptance of the whole original theorem, or prescribed zero framing. Source hashes are recorded separately in SOURCE_PINS.json.
