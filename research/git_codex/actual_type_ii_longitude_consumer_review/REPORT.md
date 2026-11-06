# S10/type-II original longitude and the smallest signed-child consumer

Independent read-only source review, 2026-11-07. Claude's worktree and frozen Lean declarations were preserved. No new compilation was run.

## The required longitude

Freedman 1982, pp. 406–407, chooses Δ spanning the **core** of each child solid torus b at its diatic level. He removes the interior of Δ's own collar, giving δ, and translates by a radial height θ which is zero on ∂δ. Thus d meets B at the **inner edge of that same collar**, at the original diatic level. At p. 425, type II uses product coordinates on B in which this actual intersection is S¹ × {a boundary point} × {midpoint}. It does not select a zero-framed parallel longitude of an independently marked torus chart. Step 3 Stage 1 at p. 429 then asks for a mapping cylinder with further compatibility at d and both end tori. [Local primary paper](/Users/zeng/Lean4D-worktrees/codex-desk/research/sources/freedman1982.pdf)

The current Lean downstream theorem Theorem81Assembly.theorem81_assembly requires a StarLikeChart for each nontrivial α₃ fiber, plus nullity and disjointness from α₂ '' (α₁ '' A). It has no longitude field. DesignStep12Shrink.lean:19 explicitly states that its model has no diagonal solid tori B and no Step 3. The requirement that Δ itself have boundary twistedLongitude u = tubeChart (u,u.toCircle²) came from routing note 0b7dd5669 and raw twistedClaspDiskTarget eb78407f4. The original signedTubeParam₀ and stdPath remain valid parameterizations. Their z=0 section is still the same core since u²·0=0. The z=1 section should not be imposed as the boundary of Δ or d here.

The actual standard coface Parameters is Real.Angle × closedBall (0 : ℂ) 2 (ActualSignedCofaceContract.lean:23), and S4d's open chart identifies the entire radius-2 stage. The literal z=1 section is strictly inside that source. The full child therefore uses R=2, with meridional boundary point represented by positive real 2. Restricting to R=1 changes the physical solid torus and requires its own actual identification. S4c's levelTube (1/64) is a containing set for a different consumer.

## Actual suppliers and latest Claude evidence

| Exact source | Available conclusion |
| --- | --- |
| WhiteheadSpanningDiskTube.spanMap_mem_tubeSet_iff, Claude d2563b1d0, line 601 | Full original capsule preimage of tubeSet R is exactly the four collar portions and two hatched disks for 0≤R≤2. |
| WhiteheadSpanningDiskCollarRetained.spanMap_innerCircleMap and collar_truncation_contract, Claude a3af5644d, lines 242 and 255 | The literal source inner edge has range truncEdge R. Pointwise spanMap (innerCircleMap R u) = tubeChart (u,(R:ℂ)*collarNormal u). |
| WhiteheadSpanningDiskBoxHeight.box_avoiding_height_contract, Claude 9fb2875aa, line 515 | Actual d = boxLift W L '' truncDisk R is a closed embedded disk. Its exact whole box intersection is boxLift W L '' truncEdge R at level L. Its hats are at L−W and L+W and it misses the open box. |
| WhiteheadSpanningDiskFlat.isFlatTwoCell_boxLift, Claude 0cc63da3f, line 612 | The same actual prototype lift is a flat 2-cell for W>0. |
| ActualDesignDatum.stdPattern_eq_chart and parameterGauge_involutive, S4b integration source e64e7886a | Existing original parent, childChart, mirror and gauge factorization. |
| ActualDesignOpenCharts.openStageChart_holds, Claude aaca52ddf / integration 54bb5b34a | Original stdPath extends to an open partial homeomorphism containing the whole closed radius-2 torus, and child chart extends globally. This is spatial chart room. |
| ActualTwistedLongitudeFraming.relativeDegreeTwo_holds, noCollarRotation_holds, twistedLongitude_frame_holds, Claude b635913f5 | Actual relative direction has degree two and lacks a continuous real phase on the circle. A unit-circle-valued fiber coordinate change exists. Claude erratum 397fb6a62 and proof handoff 0d27ccb38 ACK integration 27999394b, without editing frozen Lean. |
| ActualTypeIIDiskFramed.typeIIDiskFramedTarget, Claude 19f7a94ba | New raw prototype matches the correction. Target001 is declaration-only official success. |
| ActualTypeIIDiskFramed.typeIIBoundaryPointwiseTarget, Claude 4af8d2c6a / handoff ccd32f403 | The exact pointwise strengthening in both model charts is also independently frozen as a raw declaration. Its official Target001 has exit zero and matching source, snapshot, object and log; the actual proof was still pending review. |

WhiteheadUpperDiagonal.placedDisk already uses heightLift θ '' truncDisk 2, but places it by iterates of the older unramified rotChart. Its signed/ramified identification is explicitly outside that module. Reuse its boundary-level and future-box clearance only after the actual placement match.

## Author's local prototype and pointwise consumer

The frozen typeIIDiskFramedTarget 19f7a94ba is the right bounded local contract. It supplies a homeomorphism onto the SAME spanBox R L w, its exact disk intersection, and full coordinate equality with twistedBox via conjugate(relativeFrame). Its unrestricted equation for two total coordinate functions is algebra and gives no chart property outside boxModel R. Positivity of w makes the level interval nondegenerate. No reason to change its frozen bytes.

The separate frozen typeIIBoundaryPointwiseTarget supplies the correct contract for the original disk **parameter** read, beyond the image equality. It includes the following first identity and the exact twisted-coordinate version using conjugate(relativeFrame u)·R. No duplicate target is needed.

~~~lean
theorem typeII_diskFramed_original_innerCircle_pointwise
    {R W w : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (L : ℝ)
    (u : Real.Angle) :
    boxLift W L (innerCircleMap R u) =
      diskFramedBox L w (u, (R : ℂ), (0 : ℝ))
~~~

Use truncEdge_eq, range_innerCircleMap, boxHeight_of_truncEdge, boxLift_proj and spanMap_innerCircleMap. This pointwise equation needs no positivity of w or W. Use isFlatTwoCell_boxLift for local flatness, separately from the closed-embedding clause.

## Next exact raw on the SAME signed child

Recommended name nativeTypeIIDiskFramedOriginalChildTarget. Inputs are the original LevelTree T, D and w : Vertex T (D+1). Let (v,k) := T.children D w, s := T.sign D v k, G := parameterGauge true s, and old := stdPath T (D+1) w. Preserve all of these, the original Parameters, the original childChart and original parent stdPath. Keep the CP2 attaching marking and actual FullProductExists dependency intact.

Let η(u):=u.toCircle², n(u):=collarNormal u, κ(u):=conj(relativeFrame u). Prove ‖κ(u)‖=1 and η(u)κ(u)=n(u) using the original definition, norm_collarNormal, circle norms and Complex.mul_conj'. Write K(u,z):=(u,κ(u)z), with inverse conjugate multiplication. The exact transition from new disk coordinates to old coordinates is J=G⁻¹∘K. Since G is involutive, its forward formula uses G directly. The inverse is K⁻¹∘G. The real-phase obstruction does not prevent this coordinate change. It is a second chart of the physical torus, with no claim that it is isotopic relative to the old marking.

Lean-shaped raw, with the norm proof indicated rather than a new chart success premise.

~~~lean
∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D+1)),
  let v := (T.children D w).1
  let k := (T.children D w).2
  let s := T.sign D v k
  let G := parameterGauge true s
  let old := stdPath T (D+1) w
  ∃ (J : Parameters ≃ₜ Parameters) (Fdisk : Parameters → Parameters),
    (∀ b, J b =
      G (b.1, ⟨conj(relativeFrame b.1) * b.2.val, normBound⟩)) ∧
    (∀ b, Fdisk b = old (J b)) ∧
    (∀ b, Fdisk b =
      stdPath T D v (childChart (T.sign D v) k (diskParam (s ^^ true) b))) ∧
    IsClosedEmbedding Fdisk ∧ Set.range Fdisk = Set.range old ∧
    (∀ a, Fdisk (J.symm a) = old a) ∧
    (∀ b, ‖(J b).2.val‖ = ‖b.2.val‖)
~~~

Here diskParam m (u,z) packages tubeChart (u,n(u)*z), then applies the existing mirror to the **output normal coordinate** when m=true, exactly as signedTubeParam₀ packages tubeChart (u,η(u)*z). It stays in radius 2 by norm_tubeChart_le and norm_collarNormal. Derive the equality from stdPath_succ and stdPattern_eq_chart. Use continuous_parameterGauge plus unit multiplication and conjugation for continuity, then continuous_stdPath and injective_stdPath on compact Parameters for the closed embedding. The inverse equation preserves every old marked parameter. Norm preservation supplies all restricted radial slices as well, should a real consumer later ask for one.

**Actual 4D box application.** Use R=2 for the full original stage, with its own gap center L and positive half-width w₀. The target box is exactly

~~~lean
{ x : Ambient |
  (x.1, x.2.2) ∈ toPair '' Set.range (stdPath T (D+1) w) ∧
  x.2.1 ∈ Icc (L-w₀) (L+w₀) }
~~~

The actual coordinate map uses toPair (Fdisk (u,z)) and height L+w₀*y, preserving the original midpoint y=0. Let P be the SAME original parent/child/mirror spatial placement crossed with the identity on physical height, first on its genuine domain. The remaining equations for the exact original child are:

1. P '' spanBox 2 L w₀ = B_original with the whole old stdPath stage and the exact original closed gap. Use spanClosedTube_eq_tubeSet, the Fdisk pointwise equality and its inverse. Do not replace the fixed box by a smaller radius-one torus.
2. For every original disk angle u, P (boxLift W L (innerCircleMap 2 u)) is toPair (Fdisk (u,2)) at height L, hence toPair (stdPath T (D+1) w (J (u,2))) at the same height. Recover the old coordinate chart on every original a by J.symm. This preserves source angle and the actual physical attachment.
3. With d_phys := P '' (boxLift W L '' truncDisk 2), d_phys ∩ B_original equals the range of the pointwise boundary above. Prove P injective on the whole union before transporting intersections. The actual full prototype disk lies in the genuine spatial chart room by norm_spanMap_snd_le. For local flatness after placement use the actual open chart, not just a compact embedding, and IsFlatTwoCell.image_of_openOn.
4. In the signed/ramified design, identify the same actual chart, closed Cantor gap and height range with the exact B at that child. When passing from the prototype boxLift to the actual θ, preserve its original boundary level and both hat source identities, and prove whole physical avoidance, disjointness and the one-disk/one-hair constraints. The existing unramified height proof is evidence for its own geometry.

The local error was the chosen parallel longitude. Correcting it and constructing the explicit separate product coordinates requires no new clasp disk. The full S10 route still needs genuine signed/ramified 4D box identification, compatible heights and Freedman conditions (1)–(4), hairs, per-disk relative Lemma 8.1, and the mapping-cylinder/quotient matching giving hstar₃. The unit transition preserves physical meridional disks as sets, while it can change the coordinate description of a Whitehead end decomposition. Addenda C/E still require those exact transported end data. Infinite Casson standardness, DET and the original theorem remain unproved.
