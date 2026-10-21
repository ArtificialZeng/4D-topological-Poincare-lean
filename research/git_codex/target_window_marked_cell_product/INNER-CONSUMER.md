# Frozen inner-cut geometry: exact consumer contract

All seven mathematical sources in inner-prefix-manifest.json are frozen. Their final official Lean 4.35 receipts have exit 0, identical before/after source hashes, and empty logs. No inner perimeter, boundary bijection, disk extension, or FullProductExists is claimed here. Prefix audit status is stated in the manifest; this is not an independent final acceptance.

Import TargetInnerCutBoundaryShape (it includes every inner producer below). Namespace:
Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct.
Objects: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_marked_cell_product/objects.

The literal objects are:
- innerLiftEdge := {w : quarterLift | (w : ℂ).re = 1/2}.
- realInnerCut s := {z : ℝ×ℂ | z∈cell s false false ∧ z.2.re=0 ∧ archBRadius z≤1-grooveRadius}.
- innerRadius = 1-grooveRadius; innerRoof = 2π+1/4.
- innerLower y = 2π+θB-sqrt(innerRadius²-y²)/128.

Actual rectangle and inverse:
- innerCutFlattening s : realInnerCut s ≃ₜ innerCutAfterA, forward literal aPush, inverse literal aPull.
- innerCutAfterARectangle : (I×I) ≃ₜ innerCutAfterA.
- realInnerCutRectangle s : (I×I) ≃ₜ realInnerCut s.
Its forward value is aPull(innerPoint(u,v)), where y=innerRadius*u and innerPoint=(innerLower y+v*(innerRoof-innerLower y), y*I). Every inverse and continuity law is proved; neither target is defined as an image.

Actual floor arc:
- floor_inner_band, floor_inner_real_zero, floor_inner_height_mem, floor_inner_push, floor_inner_mem_cut.
- floor_inner_push says the original floor inverse, after the SAME aPush, is (its original physical height,0).
- innerLiftEdgeHomeomorph : I ≃ₜ innerLiftEdge has value 1/2+(-1/2+u/2)*I.
- innerFloorHeight s : C(innerLiftEdge,Icc axisAInner axisAOuter) has literal value (floorSurfHomeo c).symm(quarterMap w).first.
- innerFloorHeightHomeomorph s : innerLiftEdge ≃ₜ Icc axisAInner axisAOuter is a proved continuous bijection with a true inverse. It covers the whole original floor half-circle, not merely its two endpoints.
No named normalized floor sourceparameter was constructed. It can be obtained by composing the affine interval parameter Ainner+u*(Aouter-Ainner) with this homeomorphism's inverse; this is an ordinary consumer construction, not a missing geometry premise.

Actual ceiling arc:
- innerCeilingArc s : C(innerLiftEdge,realInnerCut s) has literal value windowR s ((floorSurfHomeo c).symm(rhoSurf s(quarterMap w))).
- innerCeilingBoundary s := {z:realInnerCut s | z.val.first=innerRoof ∨ bRim z.val}.
- range_innerCeilingArc s : range(innerCeilingArc s)=innerCeilingBoundary s.
- innerCeilingBoundaryHomeomorph s : innerLiftEdge ≃ₜ innerCeilingBoundary s.
These proofs identify the original negative-half-period floor trace (ζ=-2, lift Im=-1/2) in both directions, then use the original rho/physical mirror formula. They reuse outer's general band_left_arch_radius and original page/band inverse lemmas, not outer's positive ζ=2 trace theorem.

Exact normalized boundary shape:
- realInnerCutRectangle_ceiling_iff s p :
  realInnerCutRectangle s p ∈ innerCeilingBoundary s ↔ p.1=1 ∨ p.2=0 ∨ p.2=1.
Thus the original ceiling occupies the OTHER three sides of the normalized rectangle. The original floor occupies a middle interval of the p.1=0 side; the two remaining intervals of that side are the two actual central edges.
A convenient consumer normalization has a=(Ainner-Binner)/(roof-Binner), b=(Aouter-Binner)/(roof-Binner), 0<a<b<1. Floor is (0,a+u*(b-a)); left-central is (0,a*(1-t)); right-central is (0,b+t*(1-b)); ceiling is the remaining U-shaped three-side arc. These last normalized formulas/inequalities are a proposed construction, not yet compiled declarations.

Already frozen exact central laws from TargetCentralEdgeMarkings:
- axisEdge s 1 t = (axisAInner+t*(axisBInner-axisAInner),0).
- axisEdge s 2 t = (axisAOuter+t*(innerRoof-axisAOuter),0).
- axisEdge_original_floor and axisEdge_original_ceiling bind their endpoints to the SAME quarterCorner values and the SAME original floor/rho-ceiling (using DS162). The left source corner is 1/2-I/2, the right source corner is 1/2.

Required genuine next output (only s input):
H s : (innerLiftEdge×I) ≃ₜ realInnerCut s,
with four proved laws on its ambient ℝ×ℂ values:
1. H s (w,0) = ((floorSurfHomeo (xor s true)).symm(quarterMap w.val) : ℝ×ℂ).
2. H s (w,1) = windowR s ((floorSurfHomeo (xor s true)).symm(rhoSurf s(quarterMap w.val)) : ℝ×ℂ).
3. If (w.val:ℂ)=1/2-I/2, then H s (w,t)=(axisEdge s 1 t : ℝ×ℂ).
4. If (w.val:ℂ)=1/2, then H s (w,t)=(axisEdge s 2 t : ℝ×ℂ).

Do not add a desired boundary bijection, square/ball certificate, or inverse as a premise. UnitSquareFourEdges and UnitSquareBoundaryExtension from the frozen outer packet are the intended shared continuous-pasting and genuine disk-extension helpers; actual four-arc coverage/injectivity/corners must be supplied here. Derive the opposite imaginary face later by mirror+swap+timeflip from this ONE H, not an independent choice.
