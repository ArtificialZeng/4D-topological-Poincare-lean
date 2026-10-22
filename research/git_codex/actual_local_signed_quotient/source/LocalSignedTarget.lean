import OriginalCutLocalPorts
import DifferentialGeometry.Topology.Attachment.Homeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

abbrev Tube (a r : ℝ) := KinkyPlumbing.closedTube (r/2) a

/-- Literal original translated tube parameter, membership derived from G. -/
def branchParameter (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (side : Bool) (z : Tube a r) : LocalDomain G i a r := by
  have hb : dist (center (i,side)+z.val.1) (center (i,side)) ≤ a := by
    simpa [dist_eq_norm] using z.property.1
  refine ⟨⟨(center (i,side)+z.val.1,z.val.2),
    interior_subset (source_interior_radius G ha (i,side) hb),
    mem_closedBall_zero_iff.mpr z.property.2⟩,?_⟩
  cases side
  · exact Or.inl hb
  · exact Or.inr hb

abbrev leftParameter (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) := branchParameter G i a r ha false
abbrev rightParameter (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) := branchParameter G i a r ha true

structure UnscaledComparison (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (σ : Bool) (hba : r/2<a) where
  equiv : LocalPiece G i a r ≃ₜ KinkyPlumbing.ClosedPlumbing σ hba.le
  left_eq : ∀ z : Tube a r, equiv (Quotient.mk _ (leftParameter G i a r ha z)) =
    adjunctionLower (i := KinkyPlumbing.closedPortInclusion hba.le)
      (KinkyPlumbing.closedPortTransition σ hba.le) z
  right_eq : ∀ z : Tube a r, equiv (Quotient.mk _ (rightParameter G i a r ha z)) =
    adjunctionCell (KinkyPlumbing.closedPortInclusion hba.le)
      (KinkyPlumbing.closedPortTransition σ hba.le) z

structure LocalSignedComparison (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (σ : Bool) (ψ : ℂ ≃ₜ ℂ) where
  tube : Tube a r ≃ₜ KinkyPlumbing.closedTube GlobalSelfPlumbing.normalRadius GlobalSelfPlumbing.portRadius
  tube_apply : ∀ z, (tube z).val = (ψ z.val.1,ψ z.val.2)
  sphere : sphere (0 : ℂ) a ≃ₜ sphere (0 : ℂ) GlobalSelfPlumbing.portRadius
  sphere_apply : ∀ u, (sphere u).val = ψ u.val
  disk : closedBall (0 : ℂ) (r/2) ≃ₜ closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius
  disk_apply : ∀ w, (disk w).val = ψ w.val
  zero_fixed : ψ 0 = 0
  equiv : LocalPiece G i a r ≃ₜ GlobalSelfPlumbing.LocalPatch σ
  left_eq : ∀ z : Tube a r, equiv (Quotient.mk _ (leftParameter G i a r ha z)) =
    adjunctionLower (i := KinkyPlumbing.closedPortInclusion (by norm_num))
      (KinkyPlumbing.closedPortTransition σ (by norm_num)) (tube z)
  right_eq : ∀ z : Tube a r, equiv (Quotient.mk _ (rightParameter G i a r ha z)) =
    adjunctionCell (KinkyPlumbing.closedPortInclusion (by norm_num))
      (KinkyPlumbing.closedPortTransition σ (by norm_num)) (tube z)
  left_port : ∀ (u : Metric.sphere (0 : ℂ) a) (w : closedBall (0 : ℂ) (r/2)),
    equiv (Quotient.mk _ (localPortParameter G ha (⟨(i,false),(u,w)⟩ : Trace P a r))) =
      GlobalSelfPlumbing.leftOuter σ (sphere u,disk w)
  right_port : ∀ (u : Metric.sphere (0 : ℂ) a) (w : closedBall (0 : ℂ) (r/2)),
    equiv (Quotient.mk _ (localPortParameter G ha (⟨(i,true),(u,w)⟩ : Trace P a r))) =
      GlobalSelfPlumbing.rightOuter σ (sphere u,disk w)

def unscaledLocalSignedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hba : r/2<a) (σ : Bool),
    plumbingTransition (G.jets.left i).change (G.jets.right i).change = KinkyPlumbing.signedSwap σ →
    Nonempty (UnscaledComparison G i a r ha σ hba)

def actualLocalSignedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hba : r/2<a) (σ : Bool),
    plumbingTransition (G.jets.left i).change (G.jets.right i).change = KinkyPlumbing.signedSwap σ →
    ∀ (ψ : ℂ ≃ₜ ℂ), ψ 0=0 →
      ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius →
      ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius →
      (∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)) →
      Nonempty (LocalSignedComparison G i a r ha σ ψ)

end Poincare4D.ActualLocalSignedQuotient
