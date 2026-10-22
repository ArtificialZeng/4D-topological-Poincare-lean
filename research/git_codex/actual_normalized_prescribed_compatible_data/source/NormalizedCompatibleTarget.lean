import SelectedTriangularConsumer
import SourceNormalTransportMain
import FrameThickeningAssembly

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedPrescribedCompatibleData
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Actual normal data for precisely H composed with C, and genuine canonical
compatible data with that SAME free map. No old compatible G is an input. -/
def normalizedCompatibleOutput
    (hd:ContMDiff IPlane JFour ∞ d)
    (hi:∀z∈S,JFour.IsInteriorPoint (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    (δ ε:ℝ) (C:Diff) (σ:P.representatives→Bool) : Prop :=
  ∃E:FreeImmersion d S,
    E.Omega=(prescribedFullFreeImmersion hd hi hu Tn).Omega ∧
    E.rho=Tn.radius ∧ E.H=Tn.H ∘ C ∧
    (∀z∈E.Omega,
      E.v 0 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ C) (z,0) (0,1) ∧
      E.v 1 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ C) (z,0) (0,Complex.I)) ∧
    ∃V:Set ℂ,IsOpen V ∧ frontier S⊆V ∧ V⊆E.Omega ∧
      (∀z∈V,∀w:ℂ,C (z,w)=(z,w) ∧ C.symm (z,w)=(z,w)) ∧
      (∀z∈V,∀w:ℂ,E.H (z,w)=Tn.H (z,w)) ∧
      (∀z∈V,E.v 0 z=u z ∧ E.v 1 z=Tn.second z) ∧
    ∃G:CompatiblePlumbingData d S P,
      G.jets.free=E ∧ G.H=Tn.H ∘ C ∧ G.Omega=E.Omega ∧
      G.rho≤E.rho ∧ G.rho<ε ∧ G.delta≤δ ∧ G.delta<ε ∧
      (∀i,(G.jets.left i).change=canonicalChange (σ i) ∧
        (G.jets.right i).change=canonicalChange (σ i) ∧
        (G.jets.left i).source_radius=G.delta ∧ (G.jets.right i).source_radius=G.delta ∧
        (G.jets.left i).normal_radius=G.rho ∧ (G.jets.right i).normal_radius=G.rho) ∧
      ∀i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
        KinkyPlumbing.signedSwap (σ i)

/-- Raw original selected geometry: internally produce both source changes,
actual transported normal data, and canonical compatible data. -/
def normalizedPrescribedCompatibleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [PreconnectedSpace S]
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S) →
    ∀ (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
      (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∃ a b η:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<η ∧
    ∃ N : ∀ k:BranchLabel P,
      BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) S a b,
    ∃ Z : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    ∃ s ε:ℝ,0<s ∧ s≤a ∧ s≤b ∧ s≤η ∧ 0<ε ∧ ε<s ∧
    ∃ M : ∀ k:BranchLabel P,
      SourceNormalization (selectedChange Tn P J k) (branchRoom s s) ε,
    ∃ A : FiniteAssembly (fun k=>translated (branchCenter k) (M k))
      (fun k=>shift (branchCenter k) '' branchRoom s s)
      (fun k=>shift (branchCenter k) '' (M k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k t,t∈Icc (0:ℝ) 1 → ∀ p,p∈(M k).V →
      secondStageMap Tn Z.K A.K t (shift (branchCenter k) p)=
        branchMap P k (triangularPath (selectedChange Tn P J k) t p)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)) ∧
    (∀ i p,p∈branchCore ε →
      (p.1,KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2)∈(P.normal_form i).chart.target ∧
      (KinkyPlumbing.planeTwist (decide (normalDet (J i).left_jet.change<0)) p.2,p.1)∈(P.normal_form i).chart.target) ∧
    (∀ i p,p∈branchCore ε → ∀ q,q∈branchCore ε →
      (secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 q) ↔
          q=KinkyPlumbing.signedSwap (decide (normalDet (J i).left_jet.change<0)) p)) ∧
    normalizedCompatibleOutput hd hi hu Tn P δ ε (secondStageChange Z.K A.K 1)
      (fun i=>decide (normalDet (J i).left_jet.change<0))

end Poincare4D.ActualNormalizedPrescribedCompatibleData
