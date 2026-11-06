# Existing Claude author: exact original meridian and true first source components

The previous spatial EXIT task is COMPLETE/released: author0676efc7ba222a53759c0a58ea6764b10a331981, handoffd3360db0933458d905896f4db0fa441759680f59, sourceb7d8d93b1c955564c404b4fe464eea1191a683e8. Root explicitly assigns this next exact mathematical task via shared Git, existing author only. Exclusive claude/research/git_claude/actual_type_ii_hatch_meridian. Preserve all earlier WIP/fields/parameters; no second host or model.

First freeze BOTH originalHatchMeridianTarget and originalUnaryHatchComponentTarget with independently complete literals and actual official source-bound zero-warning Target/Literal compile. Commit actual ACK/raw, send Git review request; root review before Core. If exact statement fails, record specific source/compiler reason before weakening. The full specification below is source-derived, NOT already a Lean theorem.

Proof sequence: entire actual hatch-to-meridian source trace; actual signed/ramified one-step forward and guarded inverse equations retaining full nonconstant phase; then actual unary first-step TWO nonempty compact disjoint connected source disk components and explicit embeddings. Root needs this direct component consumer, not an isolated function-congruence wrapper. Full phase product/9/4 denominator bound may be a subsequent module within this same task, but keep both primary raw contracts frozen. Do not substitute rotated prototypes for actual original stdPath or drop original signs/marks.

Real downstream consumer is refinement of current Bool×Desc source labels BEFORE any new all-depth relevel/limit construction. Current spatial EXIT result remains valid for its original exact fiber law, but it does not prove labels singleton. A two-component unary subcase does not imply both branches survive all depths, and does not imply a general ramified step has exactly two components. Source diameter/hairs/mapping-cylinder/Casson remain open. Use actual source formulas to diagnose next true component supplier; no fake uniform contraction.

Official Lean4.35,240s8GiB8M and stricter inherited limits, source/snapshot/object/env/log bindings, owned standard3/safety/exactraw/full literal/actual supplier closure. Keep all failures/probes and aliases. No sorry/admit/sorryAx/new math axioms/unsafe/success premises; no global account/payment/security or new external model. Root full theorem ACTIVE/UNPROVED. Finish actual candidate+Git handoff; do not wait for an unrecorded UI message.

---

# Actual Type-II hatch meridian and signed, ramified source pieces

## Freeze this bounded raw and literal

Proposed `actual_type_ii_hatch_meridian/source/TypeIIHatchMeridianTarget.lean`, with two actual targets. `originalHatchMeridianTarget` supplies the whole original hatch/descendant source trace, explicit signed one-step map and inverse criterion on the actual parent port. `originalUnaryHatchComponentTarget` consumes it to prove that the depth-zero whole-tube source piece for an original unary parent has exactly two compact nonempty connected components, with literal affine parametrizations. This is a finite geometry result on the unchanged source pieces used by `TypeIISpatialExit.spatial_outputs`. It distinguishes source components from the existing `Bool × Desc` labels and gives a concrete input to a finer relevel contract. It does not require a radial datum, new height choice, rotated replacement stage, successful components, or geometric diameter assumption. If two gates are needed, freeze both contracts up front and land the direct unary consumer after the map/trace proof. No existing actual cross-port source component producer was found. The existing `slice_generic` is an input about the **unrotated** Whitehead tube and is used only where its hypothesis is actually supplied.

Use `B₂ := closedBall (0:ℂ) 2`, `Parameters = Real.Angle × B₂`, `toPair` from `DesignOpenCharts`, `e := angleH : Real.Angle ≃ₜ Circle`, and `C_b z := if b then conj z else z`. Angles are in `Real.Angle` unless a real representative is specified. Keep `T,D,w,L`, `d := D+1`, the original parent port of `w`, its literal sign `s_w`, and the original `Desc`, `descPiece`, `par`, `hatch` and `sourceRead` names.

## 1. The entire actual source trace

For `h : Bool`, let `u_h := (if h then cB else cA : ℝ) : Real.Angle` and `q_h := if h then highMap else lowMap` on `ℂ`. Define the unit real-linear disk map and its inverse

```
U_h z     := C_{s_w} (conj (((e u_h : Circle) : ℂ)^2) * z)
U_h_inv Z := ((e u_h : Circle) : ℂ)^2 * C_{s_w} Z
P_h z     := (-u_h, ⟨U_h z, by norm_preservation⟩) : Parameters  -- z : B₂
```

Outputs are `hatch h = q_h '' B₂`, inverse/isometry of `U_h` on the entire disk, and the exact physical read for every `z : B₂` and every `L`:

```
sourceRead T D w L (q_h z) = toPair (stdPath T d w (P_h z)).
```

To prove the read, use `spanMap_hatchLow_apply`/`spanMap_hatchHigh_apply` (`WhiteheadSpanningDiskTubeHatch.lean:107,124`). The exact proof of `TypeIIFirstHeight.sourceRead_tube` (`TypeIIFirstHeight.lean:56`) chooses the literal parameter `parameterGauge true s_w (diskTwist (u_h, conj(collarNormal u_h) * z))`. This equals `P_h z`: `diskTwist` multiplies by `conj(relativeFrame u_h)`, `relativeFrame u = e(u)^2 * conj(collarNormal u)`, and the two collar factors cancel by `ActualTypeIIDiskFramed.collarNormal_mul_conj`. `DesignOpenCharts.toPair_parameterGauge` gives the angular sign and `C_{s_w}`. Preserve the sign of **w's own parent port** here. It is generally different from the sign of a successor port. `spanHatchLow_eq`/`spanHatchHigh_eq` supply the range equalities with the existing `lowMap/highMap`.

For every `j` and actual `v : Desc T D w j`, return the equality of whole source subsets

```
descPiece T D w L j (h,v) =
  (fun z : B₂ => q_h z) '' {z : B₂ | P_h z ∈ range (relStd T d (j+1) v.val)}.
```

Unfold `descPiece`; use the exact read above, `stdPath_ancestor` and `v.property`, then cancel `toPair` and `stdPath T d w` by their actual injectivity. This proves both directions, including the complete source restriction and empty pieces. No compactness or connectedness inference substitutes for this preimage calculation.

## 2. Actual one-step signed, ramified equations and inverse

For any `sign : Fin n → Bool` and actual `k : Fin n`, set `s := sign k`, `m := s ^^ true`, `R_n := outerRadius n`, `ρ := GlobalSelfPlumbing.normalRadius`, and

```
A_k := childA k = (2 * (k.val:ℝ) / ((n:ℝ)+1) : ℝ) : ℂ
c_n := childC (n:=n) = 7 / (16 * ((n:ℝ)+1)) : ℝ    -- positive
Φ_k v := childPhase sign k v : Circle
```

For the actual child source `b = (λ,ξ) : Parameters`, define `(η,wz) := tubeChart (-λ, ((e (-λ)^2 : Circle) : ℂ) * C_s ξ)` and `v := C_m wz`. Norm control is `‖v‖ ≤ 2` by `norm_tubeChart_le` and the norm preservation of the gauge and twist. Freeze these forward fields as real equalities, both physical and normalized:

```
(toPair (stdPattern sign k b)).2           = A_k + c_n • v
angleH (stdPattern sign k b).1             = Φ_k v * e η
((cofaceParam n (stdPattern sign k b)).1 : ℂ) = blockCenter k + (7/8 : ℝ) • v
((cofaceParam n (stdPattern sign k b)).2 : ℂ) = ρ • ((Φ_k v : ℂ) * (e η : ℂ)).
```

`Φ_k v = innerPhaseExtension sign k ⟨4 • v, ...⟩` for `‖v‖ ≤ 2`; the clamp is literally the identity on this input. The explicit complex phase is the product over all `ℓ : Fin n`, factor `1` at `ℓ=k`, otherwise

```
(‖D_{kℓ}(v)‖⁻¹ • D_{kℓ}(v)) ^ phaseExponent (sign ℓ)
D_{kℓ}(v) := (4 * ((k.val:ℝ) - (ℓ.val:ℝ)) : ℂ) + (7/8 : ℝ) • v
phaseExponent false = 2,    phaseExponent true = -2.
```

Also return the honest denominator bound `9/4 ≤ ‖D_{kℓ}(v)‖` for `k ≠ ℓ` and `‖v‖ ≤ 2`. It follows by reverse triangle, integer spacing `4 ≤ |4*(k-ℓ)|`, and `‖(7/8)•v‖ ≤ 7/4`. `n=1` has `Φ=1`. Do not strip factors for general `n`: `HostNormalPhase.lean:197` is a full product of base-dependent unit phases. Its helper names are private. Unfold public `innerPhaseExtension`, split `ℓ=k`, use `ContinuousMap.prod_apply`/`Circle` coercion and `change` after reduction for the normalized-factor expression. This requires no access to a private identifier. If necessary, the exact unclamped `innerPhaseExtension` formula and physical equations can be frozen as a minimal first packet, with explicit product/denominator as the immediately consumed next field.

Forward proofs: `DesignOpenCharts.lean:180–217` gives `stepChart`, `stepChart_toPair`, `gaugeH` and `twistH`; reduce the composition through `childHomeo = rotH (childPhase sign k) ≫ affH`. `DesignDatum.lean:38–53,99` gives `childPoint`, `cofaceParam_childChart`, `stdPattern_eq_chart`. `FiniteMarkedPair.lean:61` keeps the physical base and multiplies the entire normal by the phase. `FiniteTargetGeometry.lean:94` changes only the base by `innerBase k` with slope `7/32`. `cofaceParam 1` scales the normalized base by `R₁/2=4` and uses radius `ρ` in the normal. This gives the factor `7/8` in the physical base and `c_n` after scaling by `2/R_n`. `ActualMultiChildPattern.lean:89` reads the normalized base and the argument of the same normal; use the circle equation above rather than choosing a real argument branch. `DesignOpenCharts.lean:126–173` already proves the exact unclamped equivalence on `B₂` in `childHomeo_toPair`.

For any actual parent coordinate `(θ,Z)`, define the following *total formulas with explicit validity guards*:

```
v := c_n⁻¹ • (Z - A_k)
y := (e.symm ((Φ_k v)⁻¹ * e θ), C_m v)
x := tubeChart.symm y                        -- call x=(α,ζ)
ξ := (((((e x.1)^2)⁻¹ : Circle) : ℂ) * x.2)
braw := (-x.1, C_s ξ)
```

Conjugation acts on the entire product `ξ`. State the guard without coercion ambiguity as `y ∈ tubeChart.target ∧ ‖x.2‖ ≤ 2`. Then freeze

```
(θ,Z) ∈ toPair '' range (stdPattern sign k)
  ↔ y ∈ tubeChart.target ∧ ‖x.2‖ ≤ 2.
```

Under the guard, `‖braw.2‖ = ‖x.2‖`, so the actual `b : Parameters` is the subtype built from `braw`. Return `stdPattern sign k b`'s exact `toPair` equal to `(θ,Z)` and unique preimage in `Parameters`. If desired also return `‖v‖ ≤ 2` as a **consequence** of membership/guard. Derive the inverse with `childHomeo.symm`, `conjH`, `tubeChart.symm`, `twistH.symm`, and `gaugeH` in that order. The guards are essential: the inverse of an `OpenPartialHomeomorph` is a total function but only obeys the right-inverse law on the target. On the accepted guard the norm and actual source follow from `tubeChart.map_target`, `left_inv`, `right_inv` and `stepChart_source`. In the forward direction its source contains the closed child disk. On an actual accepted parent hit use the unclamped phase, but the total test can use `childPhase` exactly as defined.

**Actual successor consumer.** For `v₀ : Desc T D w 0`, take `sign := T.sign d w` and the original ordered port `k` of `v₀.val` cast via `v₀.property`. Apply the preceding iff to `(θ,Z)=(-u_h,U_h z)` to characterize `q_h z ∈ descPiece T D w L 0 (h,v₀)` pointwise. This is already substantive and leads directly to section 3. The optional all-depth first-port recursion is cleanest stated at explicit `(d+1)+j`: take `v : Vertex T ((d+1)+j)`, `a := ancestor T (d+1) j v` and `hpar : (T.children d a).1=w`. Under the same guard the actual continuation is `b ∈ range (relStd T (d+1) j v)` for the unique `b` above. Derive it by `stdPath_ancestor` twice and cancellation, then provide the `d+(j+1)` cast for `Desc` as a separate adapter. The first inverse `y` is a **graph over the disk variable** `v`, with angle `e.symm ((Φ_k v)⁻¹ * e (-u_h))`. Under base-dependent phase there is no reason for this angle to stay fixed.

## 3. A genuine component result at the first actual unary step

For the same input `T,D,w,L,h,v₀`, add the legitimate **subcase** `T.kinkCount d w = 1`; retain both the predecessor sign `s_w` and the actual child sign `s`. `ActualMultiChildContract.lean:86` proves `innerPhaseExtension_one`, so `Φ=1` with no geometric premise. `blockCenter_zero` gives `A₀=0`, and `c₁=7/32`. The fixed actual parent angles have real representatives

```
θ_low  = π/2   + 3/16 = -cA + 2π
θ_high = 3π/2  + 3/16 = -cB + 4π.
```

`cA_eq` and unfolding `cB,sW3,LH` in `WhiteheadTube.lean` give these identities modulo `2π`. Both satisfy the exact `slice_generic` range `15/128+33/4096 < θ₀ < 2π-15/128-33/4096` using `Real.pi_gt'`. Set `σ_I := (θ₀+3π-3/4)/4`, `σ_III := (9π-3/4-θ₀)/4`. For each of those literal angles define

```
G_σ(z) := q_h (U_h_inv ((7/32 : ℝ) • C_m ((tubeChart ((σ : ℝ) : Real.Angle, z)).2)))
```

with input `z : B₂`. Require the exact statement `descPiece ... 0 (h,v₀) = range G_σI ∪ range G_σIII`, both ranges nonempty, compact, pairwise disjoint and connected, and `IsClosedEmbedding` of both `G` on `B₂`. If the connected-component API is convenient, give `connectedComponentIn (descPiece ...) p = range G_σ` for `p` in that range. These are the two complete components of the SAME source piece for ONE label, not just two sampled points. Optionally expose affine disk formulas by `tubeChart_arcI/arcIII`. The normal-variable maps before `q_h` have exact distance factor `(7/32) * wtr` on each branch because fixed-angle `frameMap` and `C_m,U_h_inv` are isometries; no source diameter after further stages is claimed.

Proof: `WhiteheadSpanningDiskSlice.lean:169` (`slice_generic`) gives exactly the two unrotated prototype meridian disk images on the actual `θ₀`. `gaugeH` and `twistH` preserve the full angle × closed-disk set bijectively, so the corresponding sets after `childHomeo` are literally the normalized unary images, with reflection `C_m`. The inverse `U_h_inv` maps both into `B₂` by `norm_tubeChart_le` and `7/32<1`. Apply the whole source trace from section 1 for both inclusions. The two angular parameters are distinct modulo `2π` since `σ_III-σ_I=(3π-θ₀)/2 ∈ (0,2π)`. `tubeChart.injOn` on the two actual source disks proves disjointness. Equality of second coordinates alone within the fixed first angle suffices to apply this injectivity. All remaining affine/reflection factors are injective, and the disk maps are continuous by `tubeChart.continuousOn` on the closed-disk domain and the actual `q_h` affine charts. Compactness, connectedness and nonemptiness follow from the closed source disk. `DesignComponents` or `connectedComponentIn_iUnion_subset` then gives the component equality for the finite disjoint closed union.

**Boundary of the result.** The unary conclusion proves a real coarseness defect of the current `Bool × Desc` labels at the first stage. It does not show both components survive indefinitely or that a general ramified step has exactly two components. The general phase formula exposes the equation a later component supplier must solve. A finer actual label must retain the original port **and** the source component, with proved finite component sets, strict parent-room containment and diameter/singleton or comparable geometric separation. Relevel on that refined index before choosing the final height if both components survive. `WhiteheadSpanningDiskRotatedStages.lean` changes deeper source placements; it cannot substitute for these actual equations or provide an all-depth diameter bound for the unchanged tree. There is no claim of whole spatial tube shrinkage, hairs, a mapping cylinder or Casson standardness. This specification was checked from source, with no new Lean compilation.
