import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyRadiusBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalCancellationReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Choose the initial scale with headroom for both Whitney families, while
retaining the existing prepared output structure. Radius enlargement does
not change the underlying input maps, signs, points, or charts. The final
Prop.16.1 output depends on the original input only through its boundary. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Algebraic
variable {M A B : Type} [TopologicalSpace M] [TopologicalSpace A] [TopologicalSpace B]
  {r : M → HalfLine} {δ δ' : ControlRadius} {K : Set M} {f : C(A,M)} {g : C(B,M)}

def ControlledWhitneyPairing.enlargeRadius {x y : M}
    (W : ControlledWhitneyPairing r δ K x y)
    (h : ∀ t, δ t ≤ δ' t) : ControlledWhitneyPairing r δ' K x y where
  disc := W.disc
  hits_first := W.hits_first
  hits_second := W.hits_second
  disjoint_obstacle := W.disjoint_obstacle
  small := hasControlDiameter_mono_radius h W.small

def SignedDeltaAlgebraicallyTrivial.enlargeRadius
    (T : SignedDeltaAlgebraicallyTrivial r δ K f g)
    (h : ∀ t, δ t ≤ δ' t) : SignedDeltaAlgebraicallyTrivial r δ' K f g where
  toSignedTransversePair := T.toSignedTransversePair
  pairInvolution := T.pairInvolution
  involutive := T.involutive
  no_fixed := T.no_fixed
  opposite_sign := T.opposite_sign
  controlled_whitney := fun p => (T.controlled_whitney p).map (fun W => W.enlargeRadius h)

def SignedDeltaAlgebraicallyDual.enlargeRadius
    (T : SignedDeltaAlgebraicallyDual r δ K f g)
    (h : ∀ t, δ t ≤ δ' t) : SignedDeltaAlgebraicallyDual r δ' K f g where
  toSignedTransversePair := T.toSignedTransversePair
  distinguished := T.distinguished
  distinguished_pos := T.distinguished_pos
  restInvolution := T.restInvolution
  rest_involutive := T.rest_involutive
  rest_no_fixed := T.rest_no_fixed
  rest_opposite_sign := T.rest_opposite_sign
  rest_whitney := fun p => (T.rest_whitney p).map (fun W => W.enlargeRadius h)

def SignedSelfIntersectionTrivial.enlargeRadius {g : C(SphereS2,M)}
    (T : SignedSelfIntersectionTrivial r δ K g)
    (h : ∀ t, δ t ≤ δ' t) : SignedSelfIntersectionTrivial r δ' K g where
  finite_self := T.finite_self
  sign := T.sign
  inv := T.inv
  involutive := T.involutive
  no_fixed := T.no_fixed
  opposite_sign := T.opposite_sign
  controlled_whitney := fun p => (T.controlled_whitney p).map (fun W => W.enlargeRadius h)
end Algebraic

section Input
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ δ' : ControlRadius} {K : Set M} {ι : Type}

def SmoothTransverseChart.enlargeRadius {A B : Set M} {p : M}
    (C : SmoothTransverseChart r δ K A B p)
    (h : ∀ t, δ t ≤ δ' t) : SmoothTransverseChart r δ' K A B p where
  chart := C.chart
  center_eq := C.center_eq
  scale_four := C.scale_four
  imgBall_small := hasControlDiameter_mono_radius h C.imgBall_small
  planeA_subset := C.planeA_subset
  planeB_subset := C.planeB_subset

/-- Enlarging the geometric scale of an input preserves its actual
underlying framed families, their orientations, and the exact signed
intersection labels. Only inequalities and availability of loop fillings
are restricted. -/
def TwoScaleGenuineSmoothCInfDETInput.enlargeRadius
    (P : TwoScaleGenuineSmoothCInfDETInput r δ K ι)
    (h : ∀ t, δ t ≤ δ' t) : TwoScaleGenuineSmoothCInfDETInput r δ' K ι where
  K_closed := P.K_closed
  isClosed_K_closed := P.isClosed_K_closed
  K_closed_subset := P.K_closed_subset
  orient := P.orient
  proper_r := P.proper_r
  continuous_r := P.continuous_r
  boundary := P.boundary
  isClosed_K_union_bdy := P.isClosed_K_union_bdy
  pairwise_disjoint_boundary := P.pairwise_disjoint_boundary
  one_connected_all := fun ρ hρ => P.one_connected_all ρ (fun t => (h t).trans (hρ t))
  one_connected_compl_all := fun ρ hρ => P.one_connected_compl_all ρ (fun t => (h t).trans (hρ t))
  discCInf := P.discCInf
  disc_small := fun i => hasControlDiameter_mono_radius h (P.disc_small i)
  disc_bijective_fderiv := P.disc_bijective_fderiv
  disc_dp_open := P.disc_dp_open
  disc_finite_dp := P.disc_finite_dp
  disc_disjoint_bdy_ne := P.disc_disjoint_bdy_ne
  disc_int_disjoint_bdy := P.disc_int_disjoint_bdy
  dualCInf := P.dualCInf
  dual_small := fun i => hasControlDiameter_mono_radius h (P.dual_small i)
  dual_disjoint_bdy := P.dual_disjoint_bdy
  dual_bijective_fderiv := P.dual_bijective_fderiv
  locally_finite := P.locally_finite
  diag_dual := fun i => (P.diag_dual i).enlargeRadius h
  off_diag_trivial := fun i j hij => (P.off_diag_trivial i j hij).enlargeRadius h
  dual_off_diag_trivial := fun i j hij => (P.dual_off_diag_trivial i j hij).enlargeRadius h
  dual_self_trivial := fun i => (P.dual_self_trivial i).enlargeRadius h
  diag_sign_eq := P.diag_sign_eq
  off_diag_sign_eq := P.off_diag_sign_eq
  dual_off_diag_sign_eq := P.dual_off_diag_sign_eq
  dual_self_sign_eq := P.dual_self_sign_eq
  diag_charts := fun i p => (P.diag_charts i p).enlargeRadius h
  off_diag_charts := fun i j hij p => (P.off_diag_charts i j hij p).enlargeRadius h
  dual_off_diag_charts := fun i j hij p => (P.dual_off_diag_charts i j hij p).enlargeRadius h
  dual_self_charts := fun i p => (P.dual_self_charts i p).enlargeRadius h


/-- The Prop.16.1 output is independent of input data other than the framed
boundary. The radius enlargement above leaves those boundaries identical,
so every geometric output field can be transported back unchanged. -/
def TwoScaleProp16_1Output.ofEnlargedInput
    {P : TwoScaleGenuineSmoothCInfDETInput r δ K ι} (h : ∀ t, δ t ≤ δ' t)
    {δ_out η_fill : ControlRadius}
    (OG : TwoScaleProp16_1Output (P.enlargeRadius h) δ_out η_fill) :
    TwoScaleProp16_1Output P δ_out η_fill where
  disc' := OG.disc'
  disc'_small := OG.disc'_small
  disc'_lf := OG.disc'_lf
  framing_open_on_interior := OG.framing_open_on_interior
  dual' := OG.dual'
  dual'_small := OG.dual'_small
  geom_dual_diag := OG.geom_dual_diag
  geom_dual_diag_unique := OG.geom_dual_diag_unique
  geom_dual_off_diag := OG.geom_dual_off_diag
  κ := OG.κ
  b_W := OG.b_W
  b_W_pw := OG.b_W_pw
  whitney := OG.whitney
  whitney_small := OG.whitney_small
  whitney_lf := OG.whitney_lf
  whitney_bij_fderiv := OG.whitney_bij_fderiv
  whitney_dp_open := OG.whitney_dp_open
  whitney_finite_dp := OG.whitney_finite_dp
  b_Sigma := OG.b_Sigma
  transverseCapSurf := OG.transverseCapSurf
  transverse_pos_genus := OG.transverse_pos_genus
  transverseCapSurf_small := OG.transverseCapSurf_small
  transverseCapSurf_lf := OG.transverseCapSurf_lf
  transverseBody_pw := OG.transverseBody_pw
  transverse_hit := OG.transverse_hit
  transverse_off_diag := OG.transverse_off_diag
  caps_alg_trivial_distinct := OG.caps_alg_trivial_distinct
  caps_self_trivial := OG.caps_self_trivial
  b_W_K := OG.b_W_K
  outerCollar := OG.outerCollar
  outerCollar_small := OG.outerCollar_small
  outerCollar_lf := OG.outerCollar_lf
  outerCollar_pw := OG.outerCollar_pw
  outerCollar_avoid_bdy := OG.outerCollar_avoid_bdy
  one_connected_compl_eta := OG.one_connected_compl_eta
  collar_extension_of_flat_interior := OG.collar_extension_of_flat_interior
end Input

#print axioms TwoScaleGenuineSmoothCInfDETInput.enlargeRadius
#print axioms TwoScaleProp16_1Output.ofEnlargedInput
end Poincare4DModern.Core
