# Actual Type-II refined depth-one relevel

**CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL.** Sole author is the existing Claude proof engineer. Exclusive scope `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_type_ii_refined_depth_one_relevel`. Root has source-integrated and released the predecessor; proceed with the two exact raw contracts in this fresh scope. Root has dispatched this exact task through shared Git; this dispatch alone is not ACK or author start. Preserve prior work, all scopes and the existing author session.

Predecessors are Claude fixed-first-component descendant proof `c2f89ecdc81a836ce4d1dd948884d42c928d1bf2` / handoff `69cb1f10c5f843bd162ae414ec2911048998439a` / integration `dd6d2668b820c1bd9173cf128b844c0c5939a4e0` / release `871351b2bee351b174eec275e4a69af17fd91afa`, ramified phase/component/unique child `91cf116477dae14b9e85e4dca40ce8f8ed6f8cf6` / integration `d1f1e2be4deba647308bb97b84470e73c2277416`, and original first-height margin/relevel base and step in integration `9fc979de50b78ca95688e8ea15491d51d3583da2`. Consume these actual proofs. Keep original `T,D,w,e` and source level `gapCentre e`. The new mathematical output is an actual continuous second height, with distinct Cantor exit levels on the real refined depth-one pieces and a bounded localized perturbation of the same first height.

## Exact original base and insertion point

Freeze `originalRefinedDepthOneRelevelTarget` in `source/TypeIIRefinedDepthOneRelevelTarget.lean`, and the independently expanded contract in `source/TypeIIRefinedDepthOneRelevelFullLiteralTarget.lean`. Keep every input and output of `Poincare4D.ActualTypeIIRelevelStep.relevelBaseTarget` verbatim, including its outer positive ε, finite trace and one existential first-height tuple `W,κ,θ₁,a,δ,J,Fdisk,E,ε₀`. The whole first-height boundary, signed gauge, original placement, room, gap/mark and flatness fields remain about that exact `θ₁`. Append the refined branch inside the same `∃ ε₀`, after its existing margin clauses. Call `relevelBase_holds` exactly once. Preserve the entire original tuple in the consumer. Do not invoke an unrelated second first-height supplier or take any successful refined height, geometry, indexing, or injective exit values as input.

The following is the exact inherited contract. The line after the last conjunct is where the new tail goes. The complete literal must additionally expand `StageInv` into the six fields from `TypeIIRelevelStepTarget.lean:68–77`, and spell out each newly owned helper and the explicit branch maps below. Existing original primitives such as `descPiece`, `par`, `stdPath`, `successorPiece`, `gapCentre`, `phaseExponent`, and `cantorExitLevels` may remain named.

```lean
def relevelBaseTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (ε : ℝ), 0 < ε →
    -- (1) the exact finite trace
    (∀ i, IsCompact (successorPiece T D w (gapCentre e) i) ∧
      successorPiece T D w (gapCentre e) i ⊆ interior (hatch i.1)) ∧
    (∀ i j, i ≠ j → Disjoint (successorPiece T D w (gapCentre e) i) (successorPiece T D w (gapCentre e) j)) ∧
    (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      (sourceRead T D w (gapCentre e) p ∈ tubeOf T (D + 1 + 1) v.val ↔
        ∃ h : Bool, p ∈ successorPiece T D w (gapCentre e) (h, v))) ∧
    -- (2) the produced first height, and (3) boundary, gap, marks, room and flatness
    ∃ (W κ : ℝ) (θ₁ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ) (δ : ℝ),
      gapHalfWidth e < W ∧ W < gapHalfWidth e + ε ∧
      gapCentre e - W ∈ cantorExitLevels ∧ gapCentre e + W ∈ cantorExitLevels ∧
      0 < κ ∧ κ < W - gapHalfWidth e ∧
      Continuous θ₁ ∧
      Function.Injective a ∧ (∀ i, a i ∈ cantorExitLevels) ∧
      0 < δ ∧ (∀ (i : Bool × Succ T D w) (y : ℝ), |y - a i| < δ →
        ∀ v : List Bool, v.length < e.length + 3 → y ∉ closedGap v) ∧
      (∀ i, |a i - (if i.1 then gapCentre e + W else gapCentre e - W)| < κ) ∧
      (∀ i, ∀ p ∈ successorPiece T D w (gapCentre e) i, θ₁ p = a i) ∧
      (∀ p, |θ₁ p - (gapCentre e + boxHeight W p)| ≤ κ) ∧
      (∀ p, p ∉ interior (hatch true) → p ∉ interior (hatch false) → θ₁ p = gapCentre e + boxHeight W p) ∧
      (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ₁ (r, 0) ≠ θ₁ (r + 2 * Real.pi, 0)) ∧
      (∀ p ∈ truncEdge 2, θ₁ p = gapCentre e) ∧
      (∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θ₁ p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧
      stageBox T D w (gapCentre e) (gapHalfWidth e) =
        {x : Ambient | (x.1, x.2.2) ∈ tubeOf T (D + 1) w ∧ x.2.1 ∈ closedGap e} ∧
      stagePlacement T D w '' spanBox 2 (gapCentre e) (gapHalfWidth e) =
        stageBox T D w (gapCentre e) (gapHalfWidth e) ∧
      ∃ (J : Parameters ≃ₜ Parameters) (Fdisk : Parameters → Parameters)
          (E : OpenPartialHomeomorph Ambient Ambient),
        (∀ b, J b = parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2) (diskTwist b)) ∧
        (∀ b, Fdisk b = stdPath T (D + 1) w (J b)) ∧
        (∀ b, Fdisk (J.symm b) = stdPath T (D + 1) w b) ∧
        {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source ∧
        (∀ W' L' : ℝ, boxLift W' L' '' spanDomain ⊆ E.source) ∧
        (∀ L' w' : ℝ, spanBox 2 L' w' ⊆ E.source) ∧
        (∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x) ∧
        (∀ x ∈ E.source, (E x).2.1 = x.2.1) ∧
        heightLift θ₁ '' spanDomain ⊆ E.source ∧
        (∀ u : Real.Angle, stagePlacement T D w (heightLift θ₁ (innerCircleMap 2 u)) =
          ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧
        Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2)) ∧
        stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =
          range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) ∧
        (∀ (h : Bool) (v : Desc T D w 0),
          descPiece T D w (gapCentre e) 0 (h, v) = successorPiece T D w (gapCentre e) (h, eqDesc0 T D w v)) ∧
        ∃ ε₀ : ℝ, StageInv T D w e 0 θ₁ (fun i => a (i.1, eqDesc0 T D w i.2)) ε₀ ∧
          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e
```

## Exact refined labels, actual pieces and support rooms

Write (d=D+1), (d_1=d+1), (L_0=mathrm{gapCentre}(e)), (B_2=mathrm{closedBall}(0:mathbb C,2)), and (operatorname{old}(j,h,u)=mathrm{descPiece} T D w L_0 j (h,u)). For (i=(h,u):mathrm{Bool}	imesmathrm{Desc} T D w 1), define its exact original first parent (v_0(i)=mathrm{par} T D w 0 u). The parent height is
```text
parentHeight(i) := a (h, eqDesc0 T D w (v₀(i)))
```
with the exact returned base family `a`. The routing inputs of the accepted descendant theorem are discharged at depth one and zero using the actual cast:
```text
ancestor T d₁ 1 (liftVertex u) = (par T D w 0 u).val
ancestor T d₁ 0 (liftVertex (par T D w 0 u)) = (par T D w 0 u).val
```
Here `liftVertex` is literally `Fin.cast (congrArg T.width (Nat.add_right_comm (D+1) j 1)) u.val` at the appropriate (j). For (j=0,1) the two depths are definitionally equal. Reduce the cast with proof irrelevance / `Fin.ext`, then unfold `ancestor` and `par`. Do not assume the routing or require an all-depth routing theorem in this packet.

For a first port (v_0:mathrm{Desc} T D w 0) let (a_0=(T.children d v_0.val).1), (k=(T.children d v_0.val).2), (s=T.sign d a_0) and (m=s(k)mathbin{mathrm{xor}}mathrm{true}). Its exact eligibility predicate is
```text
eligible(v₀) := phaseBudget k < 1 ∨ T.kinkCount d w ≤ 9
```
where `phaseBudget k` is the full finite sum over `ℓ : Fin (T.kinkCount d a₀)` with term zero at `ℓ = k` and (238/(2048|(k.val:mathbb R)-(ell.val:mathbb R)|-119)) elsewhere. Use this disjunction exactly. An arbitrary-width first port with proved budget is eligible. A first port without this disjunction remains a single unsplit label with the entire original source piece.

Use a finite label type, for example
```text
Refined := { j : (Bool × Desc T D w 1) × Bool //
  j.2 = false ∨ eligible(v₀(j.1)) }
```
Thus false is always a valid tag, and true is valid precisely when splitting. The full literal uses this subtype, or expands the chosen definitionally equal finite representation. Let `i(q)=(h,u)` and `b(q)` be the coarse original label and branch tag of `q : Refined`. Build the exact first disk
```text
FirstDisk(h,v₀,b) := range (fun ξ : B₂ =>
  hatchMap h (diskUinv (parentSign T D w) (hatchAngle h)
    (childA k + childC (n := T.kinkCount d a₀) •
      conjIf m ((if b then -lq else lq) + (wtr : ℂ) * ξ))))
```
The full literal must expand `hatchMap`, `diskUinv`, `parentSign`, `hatchAngle` and `conjIf` to their original affine/circle definitions, as in the accepted ramified and descendant complete literals. In particular `parentSign T D w = T.sign D (T.children D w).1 (T.children D w).2` is distinct from the selected child sign `s k`. Define
```text
K(q) := if eligible(v₀(i(q))) then old(1,h,u) ∩ FirstDisk(h,v₀(i(q)),b(q))
        else old(1,h,u)
U(q) := if eligible(v₀(i(q))) then interior (FirstDisk(h,v₀(i(q)),b(q)))
        else interior (old(0,h,v₀(i(q))))
```
Use classical decidability or an explicit local instance. These are literal original source sets in ambient (mathbb R	imesmathbb R). Each `K(q) ⊆ U(q)`, and each `U(q) ⊆ interior (old(0,h,v₀(i(q))))`. In the eligible case `componentDescendant_holds` at the routed (j=0) nesting supplies inclusion in the interior of the intersection. The accepted `ramifiedComponent_holds` places that entire first disk in the old parent piece, so the intersection is the disk. In the fallback case use the actual `desc_nested`.

Return compactness of every `K(q)`, pairwise disjointness for all distinct refined labels, openness of each `U(q)`, both inclusions just stated, and exact per-coarse coverage
```text
∀ i, old(1,i.1,i.2) = ⋃ q : Refined, ⋃ (_ : i(q)=i), K(q).
```
In the eligible case the two sets and coverage are actual output of `componentDescendant_holds`. In the fallback case the sole false tag yields exact equality. Across distinct coarse labels use existing `disjoint_descPiece`. Within the same eligible coarse label use its two proven disjoint pieces. No hidden all-ports small-width premise. Empty refined pieces and even an empty whole index are supported. Do not require nonemptiness of a branch at the next depth.

## Actual scalar relevel tail in the same base tuple

After the geometry conjuncts above, return
```text
∃ (θ₂ : ℝ × ℝ → ℝ) (b₂ : Refined → ℝ) (ε₂ r : ℝ),
  Continuous θ₂ ∧ Function.Injective b₂ ∧
  (∀ q, b₂ q ∈ cantorExitLevels) ∧
  (∀ q, |b₂ q - parentHeight(i(q))| < ε₀) ∧
  (∀ q, ∀ x ∈ K(q), θ₂ x = b₂ q) ∧
  0 < ε₂ ∧ ε₂ ≤ ε₀ / 2 ∧ 0 < r ∧
  (∀ q q', q ≠ q' → 8 * ε₂ ≤ |b₂ q - b₂ q'|) ∧
  (∀ q y, |y - b₂ q| < 4 * ε₂ →
    ∀ v : List Bool, v.length < e.length + 4 → y ∉ closedGap v) ∧
  (∀ q, (K(q)).Nonempty → thickening r (K(q)) ⊆ U(q)) ∧
  (∀ x, (∀ q, (K(q)).Nonempty → x ∉ thickening r (K(q))) → θ₂ x = θ₁ x) ∧
  (∀ x, (∀ i₀ : Bool × Desc T D w 0,
    x ∉ interior (old(0,i₀.1,i₀.2))) → θ₂ x = θ₁ x) ∧
  (∀ x, |θ₂ x - θ₁ x| ≤ ε₀).
```
All heights are from the same accepted base and its exact `ε₀`. The thickening statement is intentionally for nonempty pieces. Empty pieces are still valid labels and may receive distinct exit levels, but create no perturbation support. Do not infer disjoint thickenings as an output unless obtaining them directly from the actual construction. No new flatness conclusion for `θ₂` is part of this contract.

## Proof DAG and exact APIs

1. Invoke `Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds` (`actual_type_ii_descendant_relevel_step/source/TypeIIRelevelStep.lean:127`). Carry every witness unchanged. Let `b₀ i₀ := a (i₀.1,eqDesc0 T D w i₀.2)`. The same `StageInv` supplies `Continuous θ₁`, constancy on each old parent piece, Cantor exits and the (8epsilon_0) separation.
2. Build the labels and prove the finite geometry. `Fintype (Desc T D w j)` is already in `TypeIIRelevelStep.lean:33`, using the finite vertex subtype. The new finite subtype of the product is straightforward. Use `TypeIIComponentDescendantTarget.lean:54` for `liftVertex` and `TypeIIComponentDescendantCore.lean:39` for `Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds`. The fixed-first proofs consume `TypeIIRamifiedComponents.lean:298` (`ramifiedComponent_holds`). For unsplit use `actual_type_ii_descendant_trace/source/TypeIIDescendantTrace.lean:140,146,196` (`isCompact_descPiece`, `disjoint_descPiece`, `desc_nested`). Establish `θ₁ x = parentHeight(i(q))` for all `x∈U(q)` from the old stage invariant.
3. Choose real exits using `Poincare4D.BingShrinking.Whitehead.CantorExit.exists_exitLevels_near` (`whitehead_cantor_exit/WhiteheadCantorExitDense.lean:44)) for each old parent value at radius `ε₀` and forbidden set ∅. Within a parent, code the **whole refined label**, including its branch tag, by an injection into ℕ, such as from `Fintype.equivFin Refined`. Distinct parents remain distinct because their old values differ by at least (8epsilon_0), while each new value lies strictly within (epsilon_0) of its parent. This is the old quantitative proof pattern in `TypeIIRelevelStep.lean:58–124`, with the actual new family.
4. Apply the generic scalar `Poincare4D.BingShrinking.Whitehead.exists_relevel_finset` (`shrinking/WhiteheadRotatedRelevel.lean:235)) to the finset `Finset.univ.filter (fun q => (K q).Nonempty)`. Supply the **actual** `K`, `U`, the original first height and the produced exits. The library module's generic metric bump lemma is used here with actual original source sets. There is no invocation of rotated-stage geometry. It gives the exact supported perturbation and pointwise bound ( epsilon_0). The common open support inclusion yields equality off old parent interiors. The original retained θ₁ construction may keep its existing boundary/gap/flatness data, without asserting corresponding unproved claims for θ₂.
5. Apply `Poincare4D.ActualTypeIIRelevelStep.exists_sep` (`TypeIIRelevelStep.lean:38`) and `Poincare4D.ActualTypeIIFirstHeight.common_margin` (`actual_type_ii_first_height/source/TypeIIFirstHeightMargin.lean:24`) to the actual finite exit family. Set `ε₂ := min (ε₀ / 2) (min (σ / 8) (ρ / 4))` with separation σ and common margin ρ for depth `e.length+4`. This gives all positive-scale, pairwise and gap controls. Preserve empty-family cases supported by these suppliers.

The first component disks themselves may meet the boundary of the coarse depth-zero piece. This step modifies only strictly nested **depth-one** pieces, where the original first height is constant on the real open support rooms. A height separately assigned to the entire first disks would require a new construction on the original hatch rooms. No successful second component geometry, all-depth refined index, θ-limit, branch survival, contraction, singleton, hairs, mapping cylinder, Casson standardness, DET, or Poincaré claim is part of this contract.

## Official author gate

Inherit Lean 4.35, the exact accepted object ordering and scope-local Mathlib compatibility/aliases. Copy the accepted predecessor wrapper to the new scope and change only the own path/owned allowlist and explicit accepted supplier additions as needed. Use the same bounded 240-second, 8 GiB and 8M-heartbeat policy or stricter inherited limits. Preserve all failures/probes.

From the new scope, compile the two frozen target files in order:
```sh
python3 environment/build.py TypeIIRefinedDepthOneRelevelTarget
python3 environment/build.py TypeIIRefinedDepthOneRelevelFullLiteralTarget
```
Commit actual ACK and raw review request with source hashes and official source/snapshot/receipt/log/environment/object bindings. **Wait for root's exact Git raw freeze and explicit Core approval before proof compilation.** Suggested bounded proof modules after approval:
```sh
python3 environment/build.py TypeIIRefinedDepthOneRelevelGeometry
python3 environment/build.py TypeIIRefinedDepthOneRelevelCore
python3 environment/build.py TypeIIRefinedDepthOneRelevelLiteral
python3 environment/build.py AuditTypeIIRefinedDepthOneRelevel
```
Use an independently expanded literal, exact target/literal checks, source/module provenance, actual direct consumption of base/ramified-descendant/generic scalar suppliers, owned standard-three-axiom and safety checks, real transitive closure report, and source/snapshot/receipt/log/environment/object binding. Report official completion and exact Git candidate/handoff only after the gate. Independent source review is separate from independent compilation. No sorry, admit, sorryAx, unsafe substitution, unproved new axiom, public push, or unrelated worktree mutation.
