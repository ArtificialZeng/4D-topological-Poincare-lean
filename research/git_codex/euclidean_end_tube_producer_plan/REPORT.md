# Bounded result: explicit cusp first, original-center family next

The concrete local producer is ready as an exact implementation task. For positive continuous width w and λ>0, the prescribed map

```text
G(s,z) = (T, (w(T)/(1+‖z‖)) • z),
T = c + λ exp(s) + ‖z‖²
```

has an explicit inverse on an open image. On the whole closed halfspace s≥0, bounded first output coordinate bounds both s and z, giving compact preimages in finite dimension. The ‖z‖² term forces transverse escape toward infinite height; shrinking transverse balls alone would not supply this proof. The center is exactly G(1,0)=(c+λ exp(1),0). `LOCAL_CUSP_SPEC.md` freezes the complete mathematical argument and exact required E3 instance; DS-009 owns the future formal proof.

One exact API mismatch was found: Mathlib's existing unit-ball homeomorphism uses the square-root radial formula, while DS-009 specifies z/(1+‖z‖). The latter has the elementary inverse u/(1−‖u‖), which needs its own helper. The spec does not silently swap formulas. A useful properness API is `isProperMap_of_comp_of_t2`: prove properness of the scalar height on the halfspace, then apply it with the first projection.

`GLOBAL_ROUTE.md` gives an explicit original-center construction plan. For centers with norm tending to zero inside a smaller punctured ball, DS003 supplies small disjoint neighborhoods. Existing Euclidean point moves, finite avoidance of prior radial lines, and the accepted exact-overlap closed-cover gluing theorem can produce a global homeomorphism H. Disjoint radial stems through H(qₙ), DS003 corridor selection and the cusp give proper regular charts. Pullback by H⁻¹ restores every original qₙ. This handles even an original family lying entirely on one radial line. Each remaining formal bridge and the unaudited reference point-move dependency are listed separately.

For the coordinate step, choose L(1,0)=inversion(H(qₙ)); the extended stem becomes t≥1/2. Then c=3/4 and λ=1/(4 exp(1)) give the exact center without an orthonormal-coordinate calculation. A common outer-radius margin allows a subsequent properness proof in the original punctured manifold, rather than just its open end chart.

The family plan does not contain prescribed whole omitted holes merely from center equality. Shrinking already fixed holes requires an actual extension over the newly added annuli; the chartwise construction must allow the new hole choice. Fixed finite exceptional holes also require compatible relative geometry. A smaller end avoiding a fixed compact exceptional set exists, but adding newly exceptional holes has not been shown to preserve that clean partition. The original `END_TAIL_TARGET` and full S2 consumer therefore remain open.

This scope contains only Markdown specifications, source hashes and freeze metadata. It ran no Lean compilation, made no Git change, edited no external source, and asserts no new kernel or independent mathematical acceptance. The local formula is an explicit construction proposed in coordination, not a formula quoted from Lashof; primary-source pp308–309 justify its intended role in the original-center normal-tube stage.

Allocation addendum at final freeze: root reported that DeepSeek's task could not resume because its 256 goal-round budget was exhausted, with no DS009 source directory or Git WIP. Root transferred the actual cusp proof to Codex in the disjoint new scope `research/git_codex/radial_cusp_producer/`; no DeepSeek proof is claimed or copied. The updated DS009 contract explicitly permits the square-root formula. Codex will use that concrete formula to reuse `univUnitBall`. The earlier immutable `LOCAL_CUSP_SPEC.md` remains the exact historical rational-formula specification; its proposed ownership and its “explicit target revision” warning are superseded by this addendum and the updated task contract. Both formulas have the same height/properness mechanism, but are not identified as functions. This plan freeze itself still contains no formal proof.
