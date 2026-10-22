import SelectedPrescribedSignsCore
import SelectedGermGlobalMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSourceNormalTransportSpec
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSupportedPlumbingIsotopy ActualSelectedPrescribedSigns
open ActualRelativeGermFinite ActualGlobalSourceNormalization ActualDoublePointPlumbing

/-- Source-change transport for the actual map, not preservation of the old
interior frame. The two new columns are its actual native normal derivatives.
Boundary frame preservation is proved on a produced open whole-frontier room. -/
def sourceNormalTransportTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (S : Set ℂ) (F : FreeImmersion d S)
    (K : Diff) (Q : Set (ℂ × ℂ)),
    IsCompact Q → Q⊆(F.Omega ×ˢ ball (0:ℂ) F.rho) ∩ (interior S ×ˢ (univ:Set ℂ)) →
    (∀ p,p∉Q → K p=p ∧ K.symm p=p) →
    (∀ z:ℂ,K (z,0)=(z,0)) →
    ∃ F' : FreeImmersion d S,
      F'.Omega=F.Omega ∧ F'.rho=F.rho ∧ F'.H=F.H ∘ K ∧
      (∀ z∈F.Omega,
        F'.v 0 z=mfderiv (IPlane.prod IPlane) JFour (F.H ∘ K) (z,0) (0,1) ∧
        F'.v 1 z=mfderiv (IPlane.prod IPlane) JFour (F.H ∘ K) (z,0) (0,Complex.I)) ∧
      ∃ V:Set ℂ,IsOpen V ∧ frontier S∩F.Omega⊆V ∧ V⊆F.Omega ∧
        (∀ z∈V,∀ w:ℂ,K (z,w)=(z,w) ∧ K.symm (z,w)=(z,w)) ∧
        (∀ z∈V,∀ w:ℂ,F'.H (z,w)=F.H (z,w)) ∧
        (∀ j:Fin 2,∀ z∈V,F'.v j z=F.v j z)

open ActualGlobalSourceNormalization ActualRelativeGermPlumbing
open ActualDoublePointNormalForm ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualGlobalPlumbingPasting
open ActualFinitePlumbingRooms

/-- Original SAME-J consumer: construct the first actual finite normalization
internally, then its actual transported normal data; retain all original
normalization witnesses and unchanged boundary germs. -/
def selectedSameJNormalTransportTarget : Prop :=
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S) →
    ∀ J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ,
    ∃ a b ε:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<ε ∧
    ∃ N : ∀ k:BranchLabel P,
      BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) S a b,
    ∃ Z : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k,ε<(N k).epsilon) ∧
    Pairwise (fun k l:BranchLabel P => Disjoint
      (shift (branchCenter k) '' branchRoom a b)
      (shift (branchCenter l) '' branchRoom a b)) ∧
    (∀ k t p,p∈branchRoom a b →
      Tn.H (Z.K t (shift (branchCenter k) p))=
        Tn.H (shift (branchCenter k) ((N k).D t p))) ∧
    (∀ k p,p∈branchCore ε →
      Z.K 1 (shift (branchCenter k) p)=
        shift (branchCenter k) (selectedBranch Tn P J k p)) ∧
    (∀ i p,p∈branchCore ε →
      Tn.H (Z.K 1 (shift i.val.val.1 p))=
        H0 (P.normal_form i) ((J i).left_jet.change.Lambda p)) ∧
    (∀ i p,p∈branchCore ε →
      Tn.H (Z.K 1 (shift i.val.val.2 p))=
        H1 (P.normal_form i) ((J i).right_jet.change.Lambda p)) ∧
    ∃ F' : FreeImmersion d S,
      F'.Omega=(prescribedFullFreeImmersion hd hi hu Tn).Omega ∧
      F'.rho=Tn.radius ∧ F'.H=Tn.H ∘ Z.K 1 ∧
      (∀ z∈F'.Omega,
        F'.v 0 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ Z.K 1) (z,0) (0,1) ∧
        F'.v 1 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ Z.K 1) (z,0) (0,Complex.I)) ∧
      ∃ V:Set ℂ,IsOpen V ∧ frontier S∩F'.Omega⊆V ∧ V⊆F'.Omega ∧
        (∀ z∈V,∀ w:ℂ,Z.K 1 (z,w)=(z,w) ∧ (Z.K 1).symm (z,w)=(z,w)) ∧
        (∀ z∈V,∀ w:ℂ,F'.H (z,w)=Tn.H (z,w)) ∧
        (∀ z∈V,F'.v 0 z=u z ∧ F'.v 1 z=Tn.second z)

end Poincare4D.ActualSourceNormalTransportSpec
