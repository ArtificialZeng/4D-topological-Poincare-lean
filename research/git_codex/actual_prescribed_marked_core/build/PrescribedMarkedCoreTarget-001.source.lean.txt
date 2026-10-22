import NormalizedCompatibleGiven
import MarkedOriginalCore
import LensCutBridge
import RawOriginalLensRoomsConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedMarkedCoreSpec
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

open ActualNormalizedPrescribedCompatibleData ActualMarkedOriginalCoreAssembly
open ActualPlumbingCutPresentation ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualOriginalLensRoundRooms ActualOriginalLensCutBridge

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Full marked finite core on the SAME already normalized H∘C. The source
lens homeomorphism, cut/radii, finite enumeration and all comparison witnesses
are outputs. The original e is retained on the entire Circle×normalBall. -/
def markedPrescribedCoreOutput
    (Tn:PrescribedThickening d complexLens O u)
    (P:IsolatedDoublePointPacket d complexLens) (C:Diff)
    (signs:P.representatives→Bool) (G:CompatiblePlumbingData d complexLens P)
    (e:Lens≃ₜClosedDisk) (_he:BoundaryComparison e) : Prop :=
  ∃(n:ℕ)(κ:P.representatives≃Fin n),
  let sign := fun j:Fin n=>signs (κ.symm j)
  ∀ rmax:ℝ,0<rmax →
  ∃(a:ℝ)(ha:CutRadius G a)(r:ℝ),
    0<r ∧ r<min rmax G.rho ∧ r/2<a ∧ a<GlobalSelfPlumbing.portRadius ∧
  ∃h:complexLens≃ₜclosedBall (0:ℂ) (FiniteKinkPorts.outerRadius n),
    (∀ t:unitInterval,(h (sourceLensHomeo.symm (lensDiam t))).val=
      FiniteKinkPorts.outerRadius n • (semicirclePoint t true).val) ∧
    (∀ t:unitInterval,(h (sourceLensHomeo.symm (lensUpper t))).val=
      FiniteKinkPorts.outerRadius n • (semicirclePoint t false).val) ∧
    (∀(i:P.representatives)(side:Bool)(z:ℂ)(hz:‖z‖≤a),
      (h ⟨center (i,side)+z,interior_subset (source_interior_radius G ha (i,side)
        (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz))⟩).val=
        FiniteKinkPorts.center (κ i,side)+(GlobalSelfPlumbing.portRadius/a) • star z) ∧
  ∃(χ:ℂ≃ₜℂ)
    (hA:χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    (hB:χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius),
    χ 0=0 ∧
    (∀ z,χ (Complex.conjCLE z)=Complex.conjCLE (χ z)) ∧
    (∀ z,‖z‖≤r/2 → χ z=(GlobalSelfPlumbing.normalRadius/(r/2)) • star z) ∧
    (∀ z,‖z‖=a → χ z=(GlobalSelfPlumbing.portRadius/a) • star z) ∧
  ∃(Out:Outside G a r≃ₜFiniteKinkPorts.Outside n)
    (Tr:Trace P a r≃ₜFiniteKinkPorts.Trace n)
    (Loc:LocalPieces G a r≃ₜFiniteKinkPlumbing.LocalPatches sign),
    (∀p,(Out p).1.val=(h p.1.val).val ∧ (Out p).2.val=χ p.2.val) ∧
    (∀(i:P.representatives)(side:Bool)(z:sphere (0:ℂ) a)
      (w:closedBall (0:ℂ) (r/2)),
      Tr ⟨(i,side),(z,w)⟩=⟨(κ i,side),(sphereTransport χ a _ hA z,setTransport χ _ _ hB w)⟩) ∧
  ∃(R:RealizedCut G a r ha)(F:WholeFiniteCutComparison G a r ha n sign Loc Out R),
    ActualFiniteCoreIdentification.CoreIdentification G κ a r ha h χ sign R F ∧
    IsClosedEmbedding (realizedMap R F.equiv) ∧
    Set.range (fun z:FiniteKinkCore.SourceDisk n=>realizedMap R F.equiv
      (FiniteKinkCore.coreDisk sign z))=d '' complexLens ∧
    (∀p:CompactParameters complexLens r,
      realizedMap R F.equiv (F.equiv (R.cut.symm (Quotient.mk _ p)))=Tn.H (C p.val)) ∧
    (∀(θ:Circle)(w:closedBall (0:ℂ) (r/2)),
      realizedMap R F.equiv (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w))=
        Tn.H (boundaryParameter e θ w).val)

def normalizedPrescribedMarkedCoreOutput
    (hd:ContMDiff IPlane JFour ∞ d)
    (hi:∀z∈complexLens,JFour.IsInteriorPoint (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d complexLens O u) (P:IsolatedDoublePointPacket d complexLens)
    (δ ε:ℝ) (C:Diff) (signs:P.representatives→Bool) (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e) : Prop :=
  ∃E:FreeImmersion d complexLens,
    E.Omega=(prescribedFullFreeImmersion hd hi hu Tn).Omega ∧
    E.rho=Tn.radius ∧ E.H=Tn.H ∘ C ∧
    (∀z∈E.Omega,
      E.v 0 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ C) (z,0) (0,1) ∧
      E.v 1 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ C) (z,0) (0,Complex.I)) ∧
    ∃V:Set ℂ,IsOpen V ∧ frontier complexLens⊆V ∧ V⊆E.Omega ∧
      (∀z∈V,∀w:ℂ,C (z,w)=(z,w) ∧ C.symm (z,w)=(z,w)) ∧
      (∀z∈V,∀w:ℂ,E.H (z,w)=Tn.H (z,w)) ∧
      (∀z∈V,E.v 0 z=u z ∧ E.v 1 z=Tn.second z) ∧
    ∃G:CompatiblePlumbingData d complexLens P,
      G.jets.free=E ∧ G.H=Tn.H ∘ C ∧ G.Omega=E.Omega ∧
      G.rho≤E.rho ∧ G.rho<ε ∧ G.delta≤δ ∧ G.delta<ε ∧
      (∀i,(G.jets.left i).change=canonicalChange (signs i) ∧
        (G.jets.right i).change=canonicalChange (signs i) ∧
        (G.jets.left i).source_radius=G.delta ∧ (G.jets.right i).source_radius=G.delta ∧
        (G.jets.left i).normal_radius=G.rho ∧ (G.jets.right i).normal_radius=G.rho) ∧
      (∀i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
        KinkyPlumbing.signedSwap (signs i)) ∧
      markedPrescribedCoreOutput Tn P C signs G e he

/-- Intermediate consumer keeps C and its actual compatible-data output; the
original raw target below internally produces that input once. No new K is run. -/
def givenNormalizedMarkedCoreTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (hd:ContMDiff IPlane JFour ∞ d)
    (hi:∀z∈complexLens,JFour.IsInteriorPoint (d z)) (O:Set ℂ)
    (u:∀z:ℂ,TangentSpace JFour (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d complexLens O u)
    (P:IsolatedDoublePointPacket d complexLens)
    (δ ε:ℝ) (C:Diff) (signs:P.representatives→Bool)
    (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e),
    normalizedCompatibleOutput hd hi hu Tn P δ ε C signs →
    normalizedPrescribedMarkedCoreOutput hd hi hu Tn P δ ε C signs e he

/-- Original lens, same original Tn and selected J. No G, successful room map,
cut, marked-core realization or normalization is an input. -/
def prescribedMarkedCoreTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (hi : ∀ z∈complexLens,JFour.IsInteriorPoint (d z)) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d complexLens O u) (P : IsolatedDoublePointPacket d complexLens)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior complexLens ∧
      sourceClosedBall i.val.val.2 δ⊆interior complexLens) →
    ∀ (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
      (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
      (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e),
    ∃ a b η:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<η ∧
    ∃ N : ∀ k:BranchLabel P,
      BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) complexLens a b,
    ∃ Z : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) complexLens
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    ∃ s ε:ℝ,0<s ∧ s≤a ∧ s≤b ∧ s≤η ∧ 0<ε ∧ ε<s ∧
    ∃ M : ∀ k:BranchLabel P,
      SourceNormalization (selectedChange Tn P J k) (branchRoom s s) ε,
    ∃ A : FiniteAssembly (fun k=>translated (branchCenter k) (M k))
      (fun k=>shift (branchCenter k) '' branchRoom s s)
      (fun k=>shift (branchCenter k) '' (M k).Q) complexLens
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
    normalizedPrescribedMarkedCoreOutput hd hi hu Tn P δ ε (secondStageChange Z.K A.K 1)
      (fun i=>decide (normalDet (J i).left_jet.change<0)) e he

end Poincare4D.ActualPrescribedMarkedCoreSpec
