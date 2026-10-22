# Actual global source normalization: immediate finite-assembly contract

Status: source-level specification only; no Lean changes or compilation in this audit. Existing local producers are author-compiled according to their receipts/root report, not independently revalidated here. The new global theorem below remains to be proved. It is a genuine consumer of the same original d/S/P/G.

## Decision

Proceed with CLI4 on ONE global supported source isotopy, built by finite composition of the already supplied translated `SourceNormalization.Psi`. This is mathematically valid because all original branch source rooms are disjoint and each local diffeomorphism AND inverse preserves its own room. No ambient-X isotopy is asserted. No preservation of a prescribed normal closed ball is asserted.

Do not yet ask CLI4 to reconstruct `CompatiblePlumbingData`. Its native free frame and center jets are a separate producer, described at the end for CLI1.

## Frozen original data and already available suppliers

Keep exactly the existing native four-manifold X (halfspace chart model JFour), original d : ℂ → X, S : Set ℂ, original packet P : IsolatedDoublePointPacket d S, and G : CompatiblePlumbingData d S P. For the common signed endpoint retain `[ContractibleSpace S]` and the actual input `oX : DifferentialGeometry.ManifoldOrientation JFour X 4`, as in the newly compiled oriented target. Do not silently replace X with P or infer orientation from S alone.

Write `Ambient := ℂ × ℂ`, `J := P.representatives × Bool`, with false = original left branch and true = original right branch. Reuse `ActualGlobalPlumbingPasting.BranchLabel`, `branchCenter`, and `actual_branch_rooms_pairwise` from PlumbingPastingBumps.lean:24–51. Finiteness comes from `P.representatives_finite.fintype` exactly as ActualGSupported.lean:16.

For k=(i,b), let c_k be this original center and C_k be `(G.jets.left i).change` or `(G.jets.right i).change`. Set

```
R := Metric.ball (0 : ℂ) G.delta ×ˢ Metric.ball (0 : ℂ) G.rho
D := G.Omega ×ˢ Metric.ball (0 : ℂ) G.rho
τ_k (u,w) := (c_k + u,w)
R_k := τ_k '' R
```

`actualOrientedSupportedTarget_holds` supplies one ε>0 and local `N_k : SourceNormalization C_k R ε`, with actual endpoint formulas under the SAME original G.H and P.normal_form i. If the author uses the more direct finite family from `finite_source_rooms`, consume `actual_endpoint_signedSwap` / `actual_reflection_eq` from the newly sealed oriented proof. Do not recreate the local isotopy or sign proof.

The exact local witness fields already exist in SupportedPlumbingTarget.lean:29–47:

- `Psi : ℝ → (Ambient ≃ₘ[ℝ] Ambient)`;
- joint `smooth`, `smooth_inv` for ALL real time;
- `initial_eq` at zero;
- `axis` fixes `(u,0)` for every real t, forward and inverse;
- `Q`, `compact_Q`, `Q_sub : Q ⊆ R`;
- `outside`: forward and inverse equal id on Qᶜ for all real t;
- `preserves`: forward and inverse map R into R for all real t;
- `core_sub : closedPolydisk ε ⊆ V`, `V_sub : V ⊆ R`;
- `matching` on V for t∈[0,1].

`SourceNormalization.outside_room` already derives identity off R (FiniteRooms.lean:51). `SourceRoom.mapsTo_of_fixed_compl` (line10) is the small preservation supplier if needed. Both support and preservation are actual fields, not desired-input placeholders added by this task.

## Immediate exact first task: global K

Proposed namespace/module is owned by CLI4; freeze a raw target and author-compile it before the proof. Return ONE family `K : ℝ → (Ambient ≃ₘ[ℝ] Ambient)` and the same local N_k witnesses. Require all of the following, not only existential diffeomorphisms:

1. `ContDiff ℝ ∞ (fun q : ℝ × Ambient => K q.1 q.2)` and the same for `(K q.1).symm q.2`.
2. `K 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞`.
3. Exact same-room forward AND inverse laws for all real t and all p∈R:

```
K t (τ_k p) = τ_k (N_k.Psi t p)
(K t).symm (τ_k p) = τ_k ((N_k.Psi t).symm p)
```

4. A compact `Qglobal := ⋃ k, τ_k '' N_k.Q` (or an extensionally equal finite union) with

```
Qglobal ⊆ D ∩ (interior S ×ˢ (Set.univ : Set ℂ))
∀ t, EqOn (K t) id Qglobalᶜ ∧ EqOn (K t).symm id Qglobalᶜ
```

5. Whole ORIGINAL zero section and frontier parameter preservation, with no restriction on w:

```
∀ t z, K t (z,0) = (z,0) ∧ (K t).symm (z,0) = (z,0)
∀ t z ∈ frontier S, ∀ w : ℂ,
  K t (z,w) = (z,w) ∧ (K t).symm (z,w) = (z,w)
```

6. Preserve the actual ORIGINAL open smooth/full-rank room, in both directions:

```
∀ t, MapsTo (K t) D D ∧ MapsTo (K t).symm D D
```

7. On the same supplied positive common core, retain both actual time-dependent original formulas (t∈[0,1]) and endpoint formulas below. This is the real consumer, rather than a disconnected finite-diffeomorphism lemma.

The empty family is supported: use the identity K and empty support, with any previously supplied positive ε. Do not assume a double point exists.

### Constructive proof route and why exact restrictions hold

Define the translated global diffeomorphism `F_k(t) := τ_k ∘ N_k.Psi(t) ∘ τ_k⁻¹`. Translation is the explicit affine map `(z,w)↦(c_k+z,w)`, with smooth inverse `(z,w)↦(-c_k+z,w)`. Package directly as a Diffeomorph if no imported named translation constructor is convenient. `Diffeomorph.trans` is already available at Mathlib/Geometry/Manifold/Diffeomorph.lean:190; its function order is h₂∘h₁ (line204).

Choose any duplicate-free finite enumeration of J and compose all F_k(t), using refl for the empty list. Do not assume a commutative-product structure. Finite induction gives the joint smooth forward and inverse families; inverse uses the reversed composition order.

Each R_k is contained in the cylinder whose first coordinate lies in `sourceClosedBall c_k G.jets.rooms.radius`: use G.delta_room. Hence `actual_branch_rooms_pairwise G.jets` gives pairwise disjoint R_k, including left/right of the SAME double point. Each F_k and inverse fixes the complement of R_k and maps R_k into itself. Therefore on R_k every other factor is identity both before and after F_k; this proves the exact forward/inverse laws above. There is no support-crossing loophole.

Every R_k lies in D by G.left_source_room/right_source_room. It also lies in `interior S ×ˢ univ` by G.source_interior and openBall⊆closedBall. Therefore Qglobal is compact, is inside D, and is away from the entire frontier×ℂ. Identity off Qglobal plus injectivity gives D preservation; room-by-room preservation also proves it directly. Global axis fixing follows factorwise from N_k.axis.

Avoid reusing `finite_paste_smooth` unchanged: PlumbingPastingFinite.lean:81 specializes its target to a JFour halfspace-manifold, whereas K has a Euclidean Ambient target. Its finite piece restriction lemma (line48) is conceptually reusable, but finite composition already provides bijectivity/inverse/smoothness together and is the shorter route.

## Direct actual H consumer owned by CLI4

Set, by an explicit equation, `H_t p := G.H (K t p)`, and `H' := H_1`. For every real t, prove actual native smoothness and full rank on D using K(D)⊆D, native composition, and the invertible derivative of K t. Retain:

```
ContMDiffOn (IPlane.prod IPlane) JFour ∞ H_t D
∀ p∈D, Function.Injective (mfderiv (IPlane.prod IPlane) JFour H_t p)
∀ z∈G.Omega, H_t (z,0) = d z
∀ z∈frontier S, ∀ w, H_t (z,w) = G.H (z,w)
```

For original branch k, p∈N_k.V, and t∈[0,1], the exact restriction plus the existing ActualGSupported proof supplies

```
H_t (c_k+p.1,p.2) = branchMap_k (triangularPath C_k t p)
```

where branchMap is exactly H0 or H1 of P.normal_form i. At t=1, for all p∈closedPolydisk ε and
`σ_i := decide (normalDet (G.jets.left i).change < 0)`, prove BOTH original formulas:

```
H' (i.val.val.1+p.1,p.2) = H0 (P.normal_form i) (p.1, KinkyPlumbing.planeTwist σ_i p.2)
H' (i.val.val.2+p.1,p.2) = H1 (P.normal_form i) (p.1, KinkyPlumbing.planeTwist σ_i p.2)
```

The same σ on both sides is the already proved actual orientation/sign result, not a new unproved compatibility assumption. Keep the pointwise parameter equalities. A setwise image assertion is insufficient.

For native derivative bookkeeping use a separately named small adapter between 𝓘(ℝ,Ambient) and `(IPlane.prod IPlane)`, as existing authors already do. Do not replace native mfderiv by unqualified coordinate fderiv. The target's equality H_t(z,0)=d z may require tangentSpaceCast in derivative lemmas because the dependent basepoints differ.

This closes the finite supported source normalization consumer. It does NOT close a standard finite disk pair or arbitrary Casson handle.

## Follow-up reserved for CLI1: new G', not old fixed thickening

Do not claim K preserves S×closedBall r; the two coordinates can mix and normal length can change. Instead define a NEW `CompatiblePlumbingData G'` with the same d/S/P, original centers, and the same room/chart packet. It is permissible and necessary to choose fresh positive radii. Require the global map equation `G'.H = H'`, actual zero section, whole frontier equality with G.H, and canonical left/right changes `A=0`, `B=planeTwist σ_i` (as continuous linear equivalence), `Lambda(u,w)=(u,planeTwist σ_i w)`.

A sound concrete plan is Ω'=G.Omega∩G.jets.free.Omega and fresh rho',delta' bounded by G.rho, G.delta, ε/2. The branch source balls remain inside S by G.source_interior and hence inside Ω'. The new H' is smooth/full rank there by the global K consumer. Exact matching follows from the closedPolydisk ε endpoint law. New actual_transition follows algebraically from the canonical changes and the existing H0/H1 swapped-chart definition.

The important missing leaf is not merely setting record fields: `G'.jets.free` must genuinely reconstruct the smooth normal sections and the full native derivative/basis witness for H'. `GlobalPlumbingTarget.lean:36–57` requires them, and each BranchJet's `native_full_jet` at lines72–76 must refer to this SAME new free map. Retaining old G.jets.free or old branch jets without proving the new derivative equality is invalid.

Smallest honest independent producer: given H' smooth/full-rank on an open product, H'(z,0)=d z there, and the original d's rank/interiority on Ω', reconstruct FreeImmersion with H equal to H'. At each z define the two normal columns as the actual derivative of H' at (z,0) applied to `(0, Complex.basisOneI i)`, transported to the tangent space at d z. Full rank in equal real dimension gives a continuous linear equivalence; differentiate the local zero-section equality for the horizontal block. Swap vertical/horizontal factors and reuse the existing literal quotient-basis algebra to obtain the normal quotient basis. Smoothness of these columns must be in the TOTAL tangent bundle (Mathlib `ContMDiffAt.contMDiffAt_tangentMap`, ContMDiffMFDeriv.lean:307), not bare continuity of model vectors. `ChartDerivativeFrame.lean:98–102` already supplies the basepoint transport equality; its lines127–138 demonstrate transport into the literal DiskNormalQuotient. `NativeProductJet.lean:17` gives the full block argument but assumes a global zero identity: use the open-domain germ here instead of pretending the identity holds globally.

After this leaf, derive each new BranchJet from the positive-core endpoint equality as a genuine equality on a neighborhood of 0 (then mfderiv germ equality with translation and explicit tangentSpaceCast). This avoids recomputing the triangular normalization derivative.

## Exact downstream original consumer and remaining limits

Call `Poincare4D.ActualPlumbingCutPresentation.actualOriginalCutPresentationTarget_holds` with the NEW G' (OriginalCutHomeomorphism.lean:77), retaining original d/S/P and compact S. This theorem accepts a supplied compatible G; its raw-data convenience wrapper chooses a fresh arbitrary G and must not be used if that loses the canonical normalized changes.

The output gives new a,r, actual disjoint ports, and `ActualCutAdjunction G' r ha ≃ₜ PrescribedPlumbingQuotient G' r`, with both generator laws and whole original frontier law. Its quotient-to-actual-image consumer must also use G'. These describe a freshly chosen neighborhood of the original d, not an equality with the old fixed G(S×closedBall r).

Still open after global K: (1) new native free frame and G' reconstruction; (2) same-original canonical plumbing presentation combined with actual image; (3) moving arbitrary original source disks/centers to the standard finite disk model with full boundary marking, when source disk geometry is actually supplied; (4) full Casson/DET and original Freedman theorem. None is discharged by this specification.
