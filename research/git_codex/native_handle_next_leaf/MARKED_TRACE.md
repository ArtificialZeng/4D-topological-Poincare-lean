# Existing crossing versus the SAME-B marked trace

Bounded source analysis for CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP. Read-only; no compilation, Git, model calls or mathematical edits. C=/Users/zeng/Lean4D-worktrees/codex; CQ=/Users/zeng/Lean4D-worktrees/claude-q. Claude-q CP3 commit supplied by root:89b3833f0; read current source bytes below.

## The actual existing comparison and its exact point laws

Fix actual `F`, actual produced `A : JointRoundings F c ρ`. Write Uc=`A.cut.unionHomeomorph hg.continuous`, P=`controlledAllStrataPastingHomeomorph A`, E=`S.endpointHomeomorph`, and a=Uc.trans(P.trans e0), where e0 is E restricted to its actual initial/upper sublevels.

These are the definitions inside `Poincare4D.ControlledAllStrataAttachment.exists_actual_relative_all_cell_attachment` (`C/research/git_codex/controlled_all_strata_attachment/ActualRelativeAllCellAttachment.lean`). They concern SAME original W/g and actual original cut handles. They are NOT the static g regular-band family B.

| Source marking | Actual proved formula | What is not proved |
|---|---|---|
| Original lower copy x | `(a (A.cut.lowerCopy x)).val = E (P ⟨x.val,Or.inl x.property⟩).val` | Identity on ALL old lower points is not exported or justified. |
| Original full cut cell q | `(a (A.cut.cellCopy q)).val = E (P ⟨A.cut.allCellMap q,Or.inr ⟨q,rfl⟩⟩).val` | Its value need not be the literal old `closedHandle q`. The existing map deliberately transports the marking. |
| Original deeper cut | g(x)<=c-A.b implies a(lowerCopy x)=x, and inverse at such physical y returns the literal lower copy | This is a genuine quantitative protected cut, not whole-lower fixing. |
| Actual local outer seam of P | Outside union of region interiors, P(x)=x; on each actual outer region seam the same identity holds | The whole a is then E(x), not automatically x unless E is also stationary there. |
| Physical upper y, inverse | Physical inverse of the union comparison is `P.symm ⟨E.symm y,...⟩`; then apply Uc.symm for a.symm | No old core/free-face formula for E.symm is supplied. |

The last inverse formula is definitional composition plus the explicitly exported e0.symm(y)=E.symm(y). `ActualJointDeepTransport.exists_actual_joint_upper_transport_fixing_deep` in `C/research/git_codex/actual_joint_deep_transport/ActualDeepUpperTransport.lean` exports S, E=S.endpointHomeomorph, actual forward/inverse restriction formulas and both-end preservation. The later shorter crossing theorem retains E but existentially hides S; retain its actual producer witness if further marking must be proved.

## (a) Local lower cells and actual old critical-chart core

`controlledAllStrataPastingHomeomorph_on_region` / `_outside_interiors` / `_deep_fixed` and their end/inverse companions live in `controlled_all_strata_attachment/ControlledAllPasting.lean`.

For interior p, `controlledAllRegionPair A (.inl p)` is the actual `controlledInteriorLiteralPairHomeomorph A p`, up to set-congruence. The sharp LOCAL formula is:

```lean
(controlledInteriorLiteralPairHomeomorph A p
  ⟨nativeInteriorSourceMap A p z, ...⟩).val =
    nativeInteriorTargetMap A p (controlledInteriorFaceHomeomorph A p z)
```

It is proved by `controlledInteriorLiteralPair_apply` in `ControlledInteriorLiteralPair.lean`. Its inverse is obtained from that same homeomorphism's apply/symm laws, not a new guessed coordinate inverse. The face comparison is the existing `actualCutPhysicalHomeomorph` restricted to the proved artificial zero face; it retains every original coordinate and fixes the actual outer seam/deep cut (`ControlledInteriorFace.lean`).

`ActualNativeInteriorPair.nativeInteriorSource_original_cell` in `actual_native_interior_pair/OriginalInteriorCell.lean` says:

```lean
nativeInteriorSourceMap A p (interiorCellPhysical A p q) = A.cut.cellMap (.inl p) q
```

Consequently, on the actual reparametrized core q=(u,0), the existing crossing gives the EXACT formula

```text
a(cellCopy(.inl p,(u,0))) =
 E(nativeInteriorTargetMap A p
   (controlledInteriorFaceHomeomorph A p (interiorCellPhysical A p (u,0)))) .
```

This is a real original-chart/core marking formula, not a proof of core identity. The full old handle core is `handleCore (F.interior.D p.val)`; the actual cut core is its explicit `interiorParameters` reparametrization. Do not identify those parametrizations without the corresponding equation. Lower pieces of a full old core use the lower-copy formula; the cell-covered piece uses the displayed formula.

The selected source chain has NO theorem that this whole composite preserves the old negative axis/core pointwise, preserves its normal framing, or equals the identity on an open neighbourhood of that core. Such facts may admit further model calculations; absence here is not a counterexample. The correct next contract must specify the desired independent source marking, not infer it from arbitrary homeomorphism existence.

## (b) Upper free face and SAME original B

Claude-q `SingleCrossingTraceTarget.lean` / `SingleCrossingTrace.lean` now prove:

- `beltGapTarget_holds`: a nonzero-normal old beltTube point is OUTSIDE range(old closedHandle); the old handle meets level c+r²/2 only in its belt sphere. Therefore the full old belt normal tube cannot be declared an old closedHandle face.
- `domeLeafTarget_holds`: the independent SAME-chart dome `domeHandle D` contains the entire old handle, has its independently specified `domeSet` image and actual curved lower cap, and its positive face lies at c+r²/2.
- Pointwise `domeHandle D (domeBeltSource D w) = (beltTubeMap D w).val`, with the converse range inclusion on the specified open part of that positive face. This is an actual literal full-tube face marking.

The last equality IMMEDIATELY gives the corresponding SAME-B forward equation at any band level t using the existing `bandBeltTube_apply_val`: apply B.maps to the two identical source-level points. The inverse equation for that SAME B is equally immediate from `(B.maps ...).symm_apply_apply`. No new global trace geometry is needed to package these two face-transport equations alone.

What is genuinely MISSING is identification of that independent dome face/collar with the outgoing marked face of the EXISTING `a`/`CommonCrossing.homeo` source. Neither P nor E is tied to B: P is a homeomorphism of closed attachment sets with seam/depth control; E comes from a time-dependent rounded-function suspension assembled with a constrained partition. B is the separately selected smooth static-g regular-band transport, and the current types impose no equality of their vector fields, trajectories, normal coordinates, or tube maps. Mere existence of E and B cannot yield equality.

In particular, E is an ambient homeomorphism, but P has no exported ambient OPEN-neighbourhood extension or open free-face collar. Its true relative-open-set mapping property is not itself an actual five-dimensional marked collar. Both these distinctions survive unfolding the definitions.

## Exact next compatibility obligation, without rebuilding the topological trace

Retain the existing actual a and its exact cell/core formulas. Independently define the domed/collared source marks from the proved dome, its curved cap and the existing actual regular collar. Then construct a RELATIVE COLLARED comparison J from the old actual crossing source to that independently specified trace, preserving the appropriate deeper protected level and vertical-side marks. Export forward AND inverse seam equations.

For its independently defined outgoing source marking m_out(w), the eventual actual realization H must prove the parameterized equation

```text
H(m_out(w)) = (bandBeltTube D₂ h₂ B t ht w).val
H.symm((bandBeltTube D₂ h₂ B t ht w).val) = m_out(w)
```

and the appropriate attaching-side equation with the SAME B/old narrowed attaching map (Claude CP1 already proves that map literally equals the attaching tube). The marking m_out must come from dome/collar source coordinates before H/J are constructed; defining it as H.symm(desired tube) would be circular. The equality needed for `CommonCrossing.homeo` is H composed with J versus its ACTUAL existing Uc/P/E composite on the specified seam/core/free-face loci, not equality of unrelated existential realizations.

This is the current L2b/L2c/L4 geometric input. L3's plain dome-face→SAME-B formula is available now by substitution. L5 meridian reparametrization remains separate. Do not demand entire lower sublevel or entire old handle pointwise fixation; keep genuine deeper fixing and transported actual markings. No new success certificate, Boundaryless W, DET, handle cancellation, or original theorem completion is inferred.

## Selected current source SHA256
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/controlled_all_strata_attachment/ActualRelativeAllCellAttachment.lean`: `6bddb0c570caa1b24c167d7e20a97a2368cd66cfd978fd85c4afb07dca29f6fb`
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/controlled_all_strata_attachment/ControlledAllPasting.lean`: `ed18196fcd9829832463852c031cae90381ba1875cfafe06e007c113dbc20690`
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/controlled_all_strata_attachment/ControlledInteriorLiteralPair.lean`: `71aa4a6163033336273413f166956c2fcba36b226b71606d274e771547df4d60`
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_joint_deep_transport/ActualDeepUpperTransport.lean`: `93163f1dd98e43f6a6064a64e7c87f791f11246a56018ea91d60274883113c02`
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_native_interior_pair/OriginalInteriorCell.lean`: `f627282d70b50f8e09ccf26cdec0dfc7247b456b4862704ae9a21cb1f521ed3f`
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_single_crossing_thick_overlap/source/SingleCrossingTraceTarget.lean`: `9fd9e686c050eb21e327b76a2d63387e44b9272e987aaef0beb837d70b7d049d`
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_single_crossing_thick_overlap/source/SingleCrossingTrace.lean`: `3ad4ac357bec1c775b8e788d73e39263bd45017b64549fc1732989de3aafa489`
