import ActualImmersedThickeningConsumers
import FinitePlumbingRoomsConsumer
import PlumbingNormalQuotients

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

/-- Explicit constant invertible REAL-linear triangular change, fixing the
original parametrized source axis exactly. No determinant/framing sign claimed. -/
structure TriangularChange where
  A : ℂ →L[ℝ] ℂ
  B : ℂ ≃L[ℝ] ℂ
  Lambda : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)
  formula : ∀ u w : ℂ, Lambda (u,w)=(u+A w,B w)

/-- Actual transition: right Lambda inverse after swap after left Lambda. -/
def plumbingTransition (left right : TriangularChange) :
    (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (left.Lambda.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)).trans right.Lambda.symm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Independently supplied free global thickening with its ACTUAL quotient
frame and full derivative, retaining physical target boundary/interiority. -/
structure FreeImmersion (d : ℂ → X) (S : Set ℂ) where
  Omega : Set ℂ
  open_Omega : IsOpen Omega
  source_sub : S⊆Omega
  source_rank : ∀ z∈Omega, Injective (mfderiv IPlane JFour d z)
  source_interior : ∀ z∈Omega, JFour.IsInteriorPoint (d z)
  v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z)
  frame_smooth : ∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
    (fun z => (⟨d z,v i z⟩ : TangentBundle JFour X)) Omega
  rho : ℝ
  rho_pos : 0<rho
  H : ℂ × ℂ → X
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Omega ×ˢ ball (0:ℂ) rho)
  zero : ∀ z∈Omega, H (z,0)=d z
  jets : ∀ z∈Omega, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
    (∀ i, b i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) ∧
    ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
      mfderiv (IPlane.prod IPlane) JFour H (z,0)=L.toContinuousLinearMap ∧
      (∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z a) ∧
      (∀ w : ℂ, L (0,w)=frameColumn (fun i=>v i z) w)
  rank : ∀ p∈Omega ×ˢ ball (0:ℂ) rho,
    Injective (mfderiv (IPlane.prod IPlane) JFour H p)

/-- CP1 output for one actual branch: native FULL jet equality and a genuine
smooth sheared plumbing map retaining the original zero section on a room. -/
structure BranchJet (H : ℂ × ℂ → X) (d : ℂ → X) (x : ℂ) (localMap : Ambient → X) where
  change : TriangularChange
  source_radius : ℝ
  normal_radius : ℝ
  source_radius_pos : 0<source_radius
  normal_radius_pos : 0<normal_radius
  local_smooth : ContMDiffOn ICoord JFour ∞ (localMap ∘ change.Lambda)
    (ball (0:ℂ) source_radius ×ˢ ball (0:ℂ) normal_radius)
  original_axis : ∀ u∈ball (0:ℂ) source_radius,
    localMap (change.Lambda (u,0))=d (x+u)
  center_eq : localMap (change.Lambda (0,0))=H (x,0)
  native_full_jet :
    mfderiv ICoord JFour (localMap ∘ change.Lambda) (0,0)=
      (tangentSpaceCast JFour (H (x,0)) (localMap (change.Lambda (0,0))) :
        TangentSpace JFour (H (x,0)) →L[ℝ] TangentSpace JFour (localMap (change.Lambda (0,0)))) ∘L
      mfderiv (IPlane.prod IPlane) JFour H (x,0)

/-- Real raw-data jet producer; the SAME P charts and global free H are retained. -/
structure PlumbingJetData (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S) where
  free : FreeImmersion d S
  rooms : FinitePlumbingRooms P
  left : ∀ i : P.representatives,
    BranchJet free.H d i.val.val.1 (H0 (P.normal_form i))
  right : ∀ i : P.representatives,
    BranchJet free.H d i.val.val.2 (H1 (P.normal_form i))

/-- FULL assigned result. This is stronger than CP1 and must not be reported
proved merely by producing PlumbingJetData. A single final global map agrees
with both SAME original P-chart branches on genuinely positive uniform rooms. -/
structure CompatiblePlumbingData (d : ℂ → X) (S : Set ℂ)
    (P : IsolatedDoublePointPacket d S) where
  jets : PlumbingJetData d S P
  Omega : Set ℂ
  open_Omega : IsOpen Omega
  source_sub : S⊆Omega
  rho : ℝ
  rho_pos : 0<rho
  delta : ℝ
  delta_pos : 0<delta
  delta_room : delta≤jets.rooms.radius
  source_interior : ∀ i : P.representatives,
    sourceClosedBall i.val.val.1 delta⊆interior S ∧
    sourceClosedBall i.val.val.2 delta⊆interior S
  H : ℂ × ℂ → X
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Omega ×ˢ ball (0:ℂ) rho)
  zero : ∀ z∈Omega, H (z,0)=d z
  rank : ∀ p∈Omega ×ˢ ball (0:ℂ) rho,
    Injective (mfderiv (IPlane.prod IPlane) JFour H p)
  left_source_room : ∀ i : P.representatives, (fun u : ℂ => i.val.val.1+u) '' ball 0 delta⊆Omega
  right_source_room : ∀ i : P.representatives, (fun u : ℂ => i.val.val.2+u) '' ball 0 delta⊆Omega
  left_matches : ∀ (i : P.representatives) (u : ℂ), u∈ball (0:ℂ) delta → ∀ w∈ball (0:ℂ) rho,
    H (i.val.val.1+u,w)=H0 (P.normal_form i) ((jets.left i).change.Lambda (u,w))
  right_matches : ∀ (i : P.representatives) (u : ℂ), u∈ball (0:ℂ) delta → ∀ w∈ball (0:ℂ) rho,
    H (i.val.val.2+u,w)=H1 (P.normal_form i) ((jets.right i).change.Lambda (u,w))
  actual_transition : ∀ (i : P.representatives) z,
    H0 (P.normal_form i) ((jets.left i).change.Lambda z)=
    H1 (P.normal_form i) ((jets.right i).change.Lambda
      (plumbingTransition (jets.left i).change (jets.right i).change z))

/-- CP1: only original d/S/P geometry; no H/frame/GL matrix success premise. -/
def actualPlumbingJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    Nonempty (PlumbingJetData d S P)

/-- FULL raw target, separately frozen before any proofs. -/
def actualGlobalPlumbingCompatibilityTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    Nonempty (CompatiblePlumbingData d S P)

end Poincare4D.ActualGlobalPlumbingCompatibility
