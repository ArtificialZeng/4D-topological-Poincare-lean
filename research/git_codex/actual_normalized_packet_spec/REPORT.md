# Same-original normalized packet: exact next producer

Static specification, not a proof or compilation receipt. Scope: reconstruct genuine `CompatiblePlumbingData` for the **same d, S, P and chart/room packet**, after the forthcoming global source normalization. CLI4 owns global K and must not be duplicated. CLI1 can immediately implement Leaf F below without waiting for K. No actual standard disk-pair or Casson conclusion is asserted.

## Why a new frame/jet producer is necessary

`CompatiblePlumbingData.H` and `CompatiblePlumbingData.jets.free.H` are separate maps (`GlobalPlumbingTarget.lean:36–57,79–118`). Their values and derivatives are not equated on the entire zero section by the record. `BranchJet.native_full_jet` references the **free** map, while `left_matches/right_matches` reference the final map. Therefore updating final H and replacing the old changes with canonical changes while retaining the old free map/jets is invalid in general.

The safe construction sets BOTH `G'.H` and `G'.jets.free.H` to the actual new `F := G.H ∘ K 1`. Its actual vertical derivative supplies new normal columns. This is derivative-block replacement, not preservation of the old frame. The original map d, source set S, native atlases, double-point representatives, centers, and original P charts remain unchanged.

There is no new bundle trivialization theorem to prove: a given full-rank thickening on a product already supplies a global normal frame along its zero section. Contractibility is unnecessary for this extraction leaf; it was used upstream to create the first thickening.

## Leaf F: independent raw native frame extraction

Under the same X instances and namespace opens as `GlobalPlumbingTarget.lean`, freeze this proposed signature (the author must compile the target; this audit did not):

```lean
-- NEW proposed theorem, not an existing declaration.
theorem freeImmersion_of_native_thickening
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S Ω : Set ℂ) (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω)
    (ρ : ℝ) (hρ : 0 < ρ) (F : (ℂ × ℂ) → X)
    (hFd : ContMDiffOn (IPlane.prod IPlane) JFour ∞ F
      (Ω ×ˢ Metric.ball (0 : ℂ) ρ))
    (hF0 : ∀ z ∈ Ω, F (z,0) = d z)
    (hFr : ∀ p ∈ Ω ×ˢ Metric.ball (0 : ℂ) ρ,
      Function.Injective (mfderiv (IPlane.prod IPlane) JFour F p))
    (hdr : ∀ z ∈ Ω, Function.Injective (mfderiv IPlane JFour d z))
    (hdi : ∀ z ∈ Ω, JFour.IsInteriorPoint (d z)) :
    ∃ E : FreeImmersion d S,
      E.H = F ∧ E.Omega = Ω ∧ E.rho = ρ ∧
      ∀ (i : Fin 2) (z : ℂ) (hz : z ∈ Ω),
        E.v i z =
          ActualImmersionSelfPairs.tangentTransport (hF0 z hz)
            (mfderiv (IPlane.prod IPlane) JFour F (z,0)
              (0, Complex.basisOneI i))
```

The explicit `hdr` is available from the old free data after intersection and can be removed later by horizontal differentiation if convenient. It is an ordinary original immersion hypothesis, not a hidden successful frame. No `FreeImmersion`, desired basis, chosen complement, invertible full jet, or desired frame is accepted as an input. `hd`, `hFd`, `hF0`, `hFr`, `hdr`, `hdi` are all actual map/derivative hypotheses.

All required FreeImmersion fields, including its total tangent-bundle smoothness and actual `jets`, must be discharged. Returning only an abstract frame or only nonempty vector spaces is insufficient. Exact map/domain/radius equations make this a usable producer for the new packet.

### F1: actual horizontal derivative on an open zero-section germ

For z∈Ω, prove for all a:

```
tangentTransport (hF0 z hz)
  (mfderiv (IPlane.prod IPlane) JFour F (z,0) (a,0))
  = mfderiv IPlane JFour d z a
```

The zero equation is known on Ω, not globally. Use openness to get equality of `(fun y => F(y,0))` and d in a neighborhood of z, then native chain rule and eventual-equality derivative congruence. `NativeProductJet.native_product_jet_equiv` is a useful proof pattern (`NativeProductJet.lean:17–56`), but its global `hzero` hypothesis cannot be applied unchanged. Do not extend a local identity falsely to all source points.

### F2: full jet and literal quotient basis

The actual native derivative has real source dimension 4 and target tangent dimension 4. Turn THIS injective continuous linear map into a continuous linear equivalence, transporting its target via hF0. Existing APIs:

- `LinearEquiv.ofInjectiveOfFinrankEq` (Mathlib LinearAlgebra/FiniteDimensional/Basic.lean:440), with `.toContinuousLinearEquiv` (Topology/Algebra/Module/FiniteDimension.lean:368); its underlying-map equality is explicit at Basic.lean:447.
- Alternatively copy the local existing use of `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` and `ContinuousLinearEquiv.ofBijective` in `DoublePointDerivative.lean:116–119`.
- `KinkyPlumbing.finrank_ambient` (`stable435/formal/Poincare4D/KinkyPlumbing.lean:35`) gives the source finrank, or simplify using `Complex.finrank_real_complex` and `Module.finrank_prod`.

Let L be this actual transported derivative and A := `(ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans L`. The original quotient algebra is generic in E,T,V and can be instantiated with E=T=ℂ:

- `ActualMorseSphereNormalFraming.tangentPart`, `normalPart`, `normalProjection` at NormalQuotientAlgebra.lean:16,20,24;
- `normalQuotientEquiv A : (V ⧸ (tangentPart A).range) ≃ₗ[ℝ] ℂ` at line61;
- `normalQuotientEquiv_normalPart` at line70.

F1 identifies tangentPart A with the actual `mfderiv d z`. Use `Submodule.quotEquivOfEq` for this range equality. Then map **Complex.basisOneI** through `(normalQuotientEquiv A).symm` and the quotient equality. This gives precisely `b i = Quotient.mk (L (0, Complex.basisOneI i))`. This route avoids an arbitrary identification of EuclideanSpace ℝ (Fin 2) with ℂ.

That distinction matters: existing `normalComplexEquiv` is selected by `ContinuousLinearEquiv.ofFinrankEq` (ImmersionFrameTarget.lean:14), and is **not** certified to send its Euclidean basis to Complex.basisOneI. `frameColumn` explicitly uses Complex.basisOneI (ImmersedNormalThickeningTarget.lean:12–13). Do not silently identify those bases. The generic quotient equivalence above removes the mismatch.

With v_i=L(0,e_i), the vertical identity for every w follows by linearity and `Complex.basisOneI.constr`; reuse `frameColumn_apply_basis` and/or `frameColumn_eq_sum` from `NormalBlockEquivalence.lean:9–15`. F1 supplies the horizontal identity. These are the actual `FreeImmersion.jets` fields, not dimension-only witnesses.

### F3: smooth total tangent sections

Define v on Ω by equality transport of the actual derivative applied to fixed vertical columns; extend by zero off Ω to satisfy the global section type. Only smoothness ON Ω is required. For each z∈Ω the extension equals the formula on a neighborhood, so its irrelevant exterior definition does not enter the proof.

Use the smooth source section `z ↦ ⟨(z,0),(0,Complex.basisOneI i)⟩` into the actual source tangent bundle, then compose with `tangentMap (IPlane.prod IPlane) JFour F`. The local supplier `ContMDiffAt.contMDiffAt_tangentMap` (Mathlib ContMDiffMFDeriv.lean:307–309) works from smoothness at the source point; Ω×ball ρ is open and contains (z,0). For C∞, the m+1≤n obligation is discharged at ∞.

The total tangent pair after composition is `⟨F(z,0),dF_(z,0)(0,e_i)⟩`. Equality transport via hF0 turns it into `⟨d z,v_i z⟩`; reuse `ActualImmersionNormalFrame.tangent_bundle_transport` (ChartDerivativeFrame.lean:98–102). Prove this in the total tangent bundle, not by identifying tangent fibers at unrelated basepoints. Mathlib itself warns that `tangentSpaceCast` only has mathematical meaning at equal points (IsManifold/Basic.lean:1066–1072); hF0 is precisely that justification.

### F4: assemble the unchanged native FreeImmersion record

Keep Ω,ρ,F EXACTLY as inputs. Use hΩ,hSΩ,hdr,hdi,hFd,hF0,hFr directly; fill frame_smooth and jets from F1–F3. This entire subtree is independent of K, finite branch normalization, orientability and Casson theory. It should be the immediate CLI1 task.

## Leaf B: canonical branch jets from exact local equality

This can also be proved independently of K once F4 is available. Define the following explicit triangular change using an arbitrary supplied sign σ : Bool:

```
canonicalChange σ : TriangularChange
A := 0
B := KinkyPlumbing.planeTwist σ
Lambda := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
            (KinkyPlumbing.planeTwist σ)
```

Its formula is `(u,w) ↦ (u,planeTwist σ w)`. Existing planeTwist is already a genuine real continuous linear equivalence (KinkyPlumbing.lean:39), and its involution and norm preservation are proved at lines42 and46.

Proposed reusable branch constructor, under the native instances:

```lean
-- NEW proposed theorem. E is a producer output from F, not a final success input.
theorem branchJet_of_exact_original_room
    (E : FreeImmersion d S) (x : ℂ) (δ ρ : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρE : ρ ≤ E.rho)
    (hx : (fun u : ℂ => x+u) '' Metric.ball 0 δ ⊆ E.Omega)
    (localMap : (ℂ × ℂ) → X) (C : TriangularChange)
    (heq : ∀ u ∈ Metric.ball (0 : ℂ) δ,
      ∀ w ∈ Metric.ball (0 : ℂ) ρ,
        E.H (x+u,w) = localMap (C.Lambda (u,w))) :
    ∃ B : BranchJet E.H d x localMap,
      B.change = C ∧ B.source_radius = δ ∧ B.normal_radius = ρ
```

For `local_smooth`, transfer smoothness of the actual translated E.H across the pointwise equality on the OPEN product. The translation sends that product into E's actual domain by hx/hρE. `original_axis` follows from `E.zero` and heq at w=0. `center_eq` follows from heq at u=w=0. For `native_full_jet`, differentiate the equality on a neighborhood of 0, use the translation derivative = identity, and retain the record's explicit target tangentSpaceCast. The source model bridge between ICoord and `(IPlane.prod IPlane)` must be proved or reused, not dropped silently.

This branch theorem does NOT compute a new arbitrary shear via `actual_branch_jet`; that theorem returns some compatible triangular change, whereas the present consumer needs the **prescribed canonical change**. `GlobalPlumbingBranch.lean:90–117` supplies a native chain-rule/transport pattern; `GlobalPlumbingChartJets.lean:22–63` supplies a useful check of the exact output jet.

## Leaf G: exact new CompatiblePlumbingData producer

Input only the same original d/S/P/G, `hd`, ε>0, σ : P.representatives → Bool, and an actual F with:

- native smoothness and full rank on `D := G.Omega ×ˢ ball 0 G.rho`;
- `F(z,0)=d z` on G.Omega;
- both pointwise canonical branch laws on closedPolydisk ε, using the SAME σ_i in each branch;
- optional whole-frontier equality with G.H, used for the final marked consumer, not for constructing an abstract compatible record.

These are precisely CLI4's forthcoming F=G.H∘K1 outputs. They are conditional intermediate inputs, to be visibly eliminated by that producer; they must not be renamed as completed normalization.

Use fixed formulas, not an unspecified new source atlas:

```
Ω' := G.Omega ∩ G.jets.free.Omega
δ' := min G.delta (ε/2)
ρ' := min G.rho (ε/2)
```

Both radii are positive. δ'≤G.delta≤G.jets.rooms.radius. All closed source balls of radius δ' lie in interior S by G.source_interior, hence in Ω' using both old source_sub fields. Apply F4 to this Ω',ρ',F; native smooth/rank restrict from D and original source_rank/interiority restrict from G.jets.free. No new local atlas is chosen. Use B for both original branches with C=canonicalChange(σ_i), δ=δ',ρ=ρ'. The endpoint equalities apply because this open product is inside closedPolydisk ε.

Output the following explicit equalities as part of the producer, in addition to the genuine fully filled record:

```lean
∃ G' : CompatiblePlumbingData d S P,
  G'.H = F ∧ G'.jets.free.H = F ∧
  G'.Omega = Ω' ∧ G'.jets.free.Omega = Ω' ∧
  G'.rho = ρ' ∧ G'.jets.free.rho = ρ' ∧ G'.delta = δ' ∧
  G'.jets.rooms = G.jets.rooms ∧
  (∀ i, (G'.jets.left i).change = canonicalChange (σ i)) ∧
  (∀ i, (G'.jets.right i).change = canonicalChange (σ i))
```

The `actual_transition` record field follows from the already existing `actual_local_transition J' i z` for the newly assembled jet packet J' (`GlobalPlumbingConsumers.lean:46`). Also prove the actual normalized transition equality

```
plumbingTransition (G'.jets.left i).change (G'.jets.right i).change
  = KinkyPlumbing.signedSwap (σ i)
```

using planeTwist_involutive. The identical σ in both changes is essential. If canonical endpoint inputs use unrelated signs, do not claim this standard signed swap.

For the original consumer set `σ_i := decide(normalDet (G.jets.left i).change < 0)` and obtain the equal right sign from the existing actual orientation producer. Preserve explicit oX until the actual original regular-level orientation producer is composed. The generic F/B/G leaves themselves do not need an orientability input: the equal signed endpoint laws are their explicit intermediate input.

## Actual consumers and radius compatibility

Use `actualOriginalCutPresentationTarget_holds X d S hS P G' rmax hrmax`, not a raw wrapper that picks another G. Likewise use `actualPlumbingQuotientTarget_holds X d S hS P G'` or its exact `expanded_prescribed_quotient_consumer` to obtain the actual-image closed embedding.

CAUTION: these two existential consumers independently choose a normal radius. Do not silently identify their radii. For a final single-r cut→quotient→actual-image chain, use the stronger collision classification first and restrict its exact kernel characterization to any sufficiently smaller compact radius chosen by the cut theorem. The fixed-radius quotient descent is proved in `PlumbingCollisionQuotient.lean`; factor or reuse its underlying proof on that chosen radius. This is a separate small consumer obligation, not a reason to weaken either target.

The existing compact parameter type is EXACTLY `CompactParameters S r := S ×ˢ closedBall 0 (r/2)` (PlumbingCollisionQuotientTarget.lean:25), not radius r. Record that factor when selecting bounds and marking the frontier. Under CLI4's whole-frontier identity, the resulting map at a frontier parameter is exactly the ORIGINAL `G.H (z,w)`, with all w in the new allowed radius, and in fact F=G.H there for every w globally.

K need not preserve the old `S ×ˢ closedBall 0 r`. This construction chooses fresh radii and the resulting actual image of F. It does not assert equality with the old fixed thickened set. Nor does it replace the original source S by a round standard disk. Source-disk relocation and its full boundary marking remain a separate theorem with genuine disk hypotheses.

## Task DAG and honest completion boundary

| Leaf | Input | Output | Ready without K? |
|---|---|---|---|
| F1 | native F, open-domain zero identity | exact horizontal derivative | yes |
| F2 | full native rank + F1 | actual full jet and literal quotient basis | yes |
| F3 | native smooth F + equality transport | smooth total tangent sections | yes |
| F4 | F1/F2/F3, original source interior/rank | FreeImmersion with exact F/Ω/ρ | yes |
| B | F4 output + exact open original branch equations | prescribed canonical BranchJets and native full jets | yes, conditional equations |
| G | F/B + actual same-original canonical endpoints | new G' with explicit fields and signed transition | yes, conditional F inputs |
| K→G | CLI4 actual global K and signed endpoint theorem | eliminate the F inputs with F=G.H∘K1 | waits only for CLI4 |
| Q | actual G', compact S | same-radius cut and closed actual-image realization | after G; radius alignment still explicit |
| Standard source pair | actual source disk geometry and boundary-marked disk transport | original finite pair versus standard model | still missing |

Do not count this document as closing any leaf. The whole Freedman topological Poincaré theorem, arbitrary Casson standardness, DET and full geometric handle cancellation remain unproved in this specification.
