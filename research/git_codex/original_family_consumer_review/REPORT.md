# Original-family consumer audit

This bounded source audit distinguishes the original-center family, omission of already fixed whole holes, and the actual S2 endpoint. The current geometric route can supply the first after its remaining composition and index obligations; it does not by itself supply the other two. No Lean proof, compile, Git operation, or source modification was performed. The reviewer authored the frozen single-stem, radial-stem-family and regular-family sources; this report is not independent acceptance of those packages. Source snapshots are identified in SOURCE_READS.json.

## Literal consumer and indexing

`TubeAssembly.lean:3806` defines `FlatChartFamily M k ι` for arbitrary `ι : Type*`, with no Countable or Infinite instance. Its fields are open chart domains U, homeomorphisms Uᵢ ≃ₜ ℝ×Eₖ, closed tubes Tᵢ equal to the halfspace preimages, pairwise disjoint tubes, and **LocallyFinite U**. The derived disk Dᵢ is the coordinate preimage of `modelDisc k`, a fixed closed model disk centered at (1,0) of radius 1/8; no original-hole argument is present. `AnchoredTubeGeometry.lean:29` extends exactly this structure with pᵢ∈Uᵢ and coordinate pᵢ=(1,0). Its theorem at line102 proves pᵢ∈interior Dᵢ.

The weaker `RayTubeChartFamily` at line515 stores pairwise disjoint, locally finite **tubes**; its omission consumer at line531 does not require domain local finiteness. Converting that family to the literal anchored/flat structure at line2210 additionally requires LocallyFinite of its full chart domains. Our frozen regular-family output supplies this stronger property, so this particular conversion is aligned. Its direct constructor retains the original centers; do not use an existential conversion whose stated output retains only tube equalities and then silently infer an unstated center equation.

The family structures do not constrain ι, but the actual Lashof application uses an at-most-countable omitted-center set: printed p304 starts with a countable locally finite cover, p305 omits finitely many top-handle disks in each compact chart stage, and p307 calls their centers a countable sequence, locally finite in the working manifold. Nothing makes that set necessarily infinite or nonempty. The proposed spatial whole-ball omission target in `lashof_spatial_globalization/TARGET.md` explicitly uses `[Countable ι]`, not ι=ℕ. Thus a Countable-index producer, including empty and finite cases and retaining the original index, suffices for this application; producing arbitrary uncountable data is not required. Repeated enumeration by ℕ is invalid here because distinct labels with the same center cannot have disjoint nonempty tubes. An equivalence ℕ≃ι handles only the infinite case. DS015_INDEX_TARGET.md gives an exact subset-of-ℕ adapter specification with no dummy centers.

## Exact sufficient original-center producer

The following is a specification, not a proved declaration of this audit. Use `Euclidean4 := EuclideanSpace ℝ (Fin 4)` and the existing namespaces/types. In the same original Hausdorff E4-charted M, with original homotopy equivalence h:M ≃ₕ Sphere4 and p:M, put P=({p}ᶜ:Set M). For every `{ι : Type*} [Countable ι]`, original b:ι→P, `Function.Injective b`, and `LocallyFinite (fun i => ({b i} : Set P))`, produce

```lean
∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ι,
  ∀ i, A.p i = b i
```

A useful stronger intermediate output is

```lean
∃ R : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P 3,
  (∀ i, (R i).center = b i) ∧
  (∀ i j, i ≠ j → Disjoint (Set.range (R i).F) (Set.range (R j).F)) ∧
  LocallyFinite (fun i => Set.range (R i).F)
```

This carries genuine full ambient open embeddings and properness of each **whole closed-halfspace restriction**, because those are literal fields of RegularRayChart (line555), and gives the anchored family by the existing explicit constructor. Tube disjointness and tube local finiteness follow by subset. The original b, topology and puncture are unchanged. No supplied rays, desired homeomorphism, corridors, tube family, global PL structure or smoothing is a premise.

Here h is a **homotopy equivalence**, not a homeomorphism. The existing `BasicTopology.lean:33` supplies compactness from the manifold and h via its referenced manifold theorem; compactness is not inferred for arbitrary spaces merely from homotopy equivalence. `SmoothingDependency.lean:64–74` supplies the actual puncture's contractibility, countability and metrizability. This audit consumes those existing source interfaces without re-auditing their full dependencies.

## Does the current end route reach that producer?

Yes at the mathematical interface level, conditional on completing each actual component and retaining the original centers; no acceptance status is upgraded here.

1. Choose a centered whole-space open chart u:E4→M with u(0)=p and a fixed small coordinate end E₀. Compactness of M makes the complement of E₀ compact in P. Local finiteness of the original singleton family therefore gives finitely many centers outside E₀. Actual finite-center compression must produce a homeomorphism Hc:P≃ₜP taking every center into E₀. Merely assuming a fitted enclosing cell or Hc would not complete this step.
2. A controlled **global** radialization homeomorphism Hr must move these centers to positively radially separated qᵢ in E₀. Point selection in pairwise disjoint small neighborhoods alone does not produce Hr. Actual locally supported point moves and locally finite pasting, including the inverse, are required. The neighborhoods must also preserve a common small outer coordinate bound and the finite-positive-norm-superlevel condition. These are conditions to derive from the original locally finite configuration and controlled supports, not extra arbitrary hypotheses on b.
3. The frozen `PuncturedRegularRayFamily.exists_regular_ray_family` presently takes q:ℕ→P0, finite positive norm superlevels, and positive-ray separation; it constructs both the actual corridors and actual charts. It outputs center=q, whole range norm<3‖qᵢ‖, pairwise disjoint whole ranges, and local finiteness in P0=E4\{0}. The Countable-index adapter is still required for original finite/empty/general countable ι. The infinite calibration is an actual infinite nonempty family, not a proof that arbitrary original data already satisfy radial separation.
4. A common bound such as ‖qᵢ‖<5/16 puts all full ranges inside norm<15/16. The original-puncture transport must use a **closed-radius factorization** to prove properness and local finiteness in the whole original P, not just in the open end. The inspected current `PunctureClosedMargin.lean` interfaces `proper_transfer` and `locallyFinite_transfer` do exactly this for a common radius and an actual u. This is a source-interface observation, not independent acceptance of root's current package. Open embedding and pairwise disjointness transport through injectivity.
5. Pull the resulting charts back by (Hr∘Hc)⁻¹. This restores exactly the original bᵢ and preserves properness, disjointness and local finiteness. The resulting family may leave E₀, which is allowed in this absolute original-center contract. Existing `RegularRayChart.ambientExtend` and `LocallyFinite.image_homeomorph` expose the relevant transport interfaces. Preserve a center equation and full-domain local finiteness through the construction, rather than only the existential tube-equality conclusion of `exists_family_rechartAmbient_of_regular`.

Thus finite exceptions need not remain obstacles in the pure-end construction, provided the global compression/radialization and pullback are real. This does not prove the generic compact-X omission theorem for arbitrary manifolds or arbitrary protected X. Nor does it satisfy the separate `RayStraighteningExists` wrapper for arbitrarily prescribed parameterized rays: the source application permits choosing new escape paths from the original centers.

## Original centers are not the original whole holes

`FlatChartFamily.toGlobalIsotopy` (TubeAssembly:3881) returns continuous Ψ:I×P→P, identity at t=0, an open embedding at each time, and time-one range disjoint from the union of its **derived** Dᵢ. Anchoring makes each bᵢ an interior point of Dᵢ. It does not assert Bᵢ⊆Dᵢ for any previously fixed omitted Bᵢ.

The proposed spatial target explicitly supplies chart carriers `cᵢ '' closedBall 0 2`, pairwise disjoint and locally finite, and asks to omit the original whole `cᵢ '' closedBall 0 1`. This is additional geometric compatibility; it is not already included in the anchored-family type or the radial-family theorem. The source p305 chooses omitted small top-handle disks before the p307–309 paths and tubes; p308 says each tube contains a small disk about its center. This explains the intended coordination, but it does not substitute for a Lean theorem matching the actual omitted domains.

Two honest sufficient bridges remain available as tasks, neither proved here:

- Coordinate the chart-stage omission so that its actual omitted whole holes lie inside the derived Dᵢ, and prove the partial local-homeomorphism/formal construction valid for that choice. Merely shrinking a fixed hole enlarges its complement by an annulus; the old partial map does not automatically extend there.
- Keep the original holes and construct a single homeomorphism H of P with H(Bᵢ)⊆Dᵢ, using locally finite, disjoint radius-2 chart carriers. Then `H.symm ∘ Ψ₁ ∘ H` avoids the **original** union of Bᵢ. A concrete local route is to choose 0<δᵢ<1 with `cᵢ '' closedBall 0 δᵢ ⊆ interior Dᵢ`, and use a radial homeomorphism that sends radius1 to δᵢ and is identity from radius2 onward. The increasing radial profile is δᵢr on [0,1], δᵢ+(2−δᵢ)(r−1) on [1,2], and r on [2,∞). One still must actually extend through the chart and paste the locally finite homeomorphisms/inverses. This is a precise missing producer, not an accepted existing API or an arbitrary compact engulfment claim. In the relative version its support carriers must avoid the protected set; the current original-center route is only absolute.

A final omission embedding is not a surjective ambient homeomorphism; the surjective H above is only the conjugating change of coordinates. The DS001 public output proves slicewise openness, while the broader spatial target asks that `(t,x)↦(t,Ψ(t,x))` be an open embedding. This stronger time-dependent requirement remains a distinct broader-contract issue. It is not needed just to compose the final time-one map for absolute S2 existence.

## Actual S2 endpoint and first remaining spatial producer

A bounded search in `stable435/formal` found `ActualPunctureOpenImmersionInput` defined and used only in `OpenImmersionConsumer.lean:24,37,55`; no actual DS001-to-S2 family call appears there. The input is still an explicit unproved realization principle. It takes the same P, its soft topological hypotheses, a continuous base map and an actual tangent-to-pullback germ, and requires only

```lean
∃ g : P → Poincare4D.Euclidean4, IsLocalHomeomorph g
```

The consumer at line36 uses the constant zero base map, obtains the genuine formal germ and pulls back the Euclidean smooth atlas after realization. There is no prescribed end agreement, nonempty protected X, hole family, indexing, or prescribed equality to the base map in this output. CX106 supplies local handle lifts and a locally finite neighborhood-loss theorem; its handoff explicitly leaves the actual chartwise spatial realization, top-index omission and assembly unfinished.

Once the original-center family and a whole-hole compatibility bridge are available, the first substantial remaining producer is an actual spatial partial realization on an open U⊂P, with an actual locally finite omitted-hole family Bᵢ and `P \ ⋃i Bᵢ ⊆ U`, producing `g:U→E4` with IsLocalHomeomorph g from the original chart/formal data. Its chartwise induction must retain the actual compatible maps and prescribed old regions; deleting top-dimensional cells without handling their remaining annuli is insufficient. A time-one omission embedding e:P→P with range(e)⊆U then yields the required local homeomorphism by restriction and composition. This conditional composition is elementary but does not manufacture the partial realization.

For absolute S2, a coordinated choice of Bᵢ inside the produced disk neighborhoods can replace proving the entire stronger generic whole-ball/relative/horn theorem, if that actual spatial producer is proved for the coordinated choice. No report in this scope asserts that a tube family is already the complete S2 proof.
