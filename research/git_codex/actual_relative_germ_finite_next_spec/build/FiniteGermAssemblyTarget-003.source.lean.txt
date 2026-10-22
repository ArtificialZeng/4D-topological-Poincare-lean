import BranchGermTarget
import FiniteComposition
import SourceRoom
import TranslatedFactors

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms

/-- Generic finite consumer: local supported families are inputs ONLY here.
The selected-J original target below must construct them from the true germs. -/
structure FiniteAssembly {ι : Type*} (F : ι → ℝ → Diff)
    (R Q : ι → Set (ℂ × ℂ)) (S : Set ℂ) (D : Set (ℂ × ℂ)) where
  K : ℝ → Diff
  smooth : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => K q.1 q.2)
  smooth_inv : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (K q.1).symm q.2)
  initial : K 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞
  room : ∀ j t p,p∈R j → K t p=F j t p ∧ (K t).symm p=(F j t).symm p
  compact_support : IsCompact (⋃ j,Q j)
  support_sub : (⋃ j,Q j) ⊆ D ∩ (interior S ×ˢ (univ : Set ℂ))
  outside : ∀ t p,p∉⋃ j,Q j → K t p=p ∧ (K t).symm p=p
  axis : ∀ t z,K t (z,0)=(z,0) ∧ (K t).symm (z,0)=(z,0)
  frontier_fixed : ∀ t z,z∈frontier S → ∀ w:ℂ,
    K t (z,w)=(z,w) ∧ (K t).symm (z,w)=(z,w)
  preserves : ∀ t,MapsTo (K t) D D ∧ MapsTo (K t).symm D D

def finiteGermAssemblyTarget : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : ι → ℝ → Diff)
    (R Q : ι → Set (ℂ × ℂ)) (S : Set ℂ) (D : Set (ℂ × ℂ)),
    (∀ j,ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => F j q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (F j q.1).symm q.2)) →
    (∀ j,F j 0=Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞) →
    (∀ j,IsCompact (Q j)) → (∀ j,Q j⊆R j) →
    (∀ j,R j⊆D ∩ (interior S ×ˢ (univ : Set ℂ))) →
    Pairwise (fun j k => Disjoint (R j) (R k)) →
    (∀ j t p,p∉Q j → F j t p=p ∧ (F j t).symm p=p) →
    (∀ j t z,F j t (z,0)=(z,0) ∧ (F j t).symm (z,0)=(z,0)) →
    Nonempty (FiniteAssembly F R Q S D)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

def selectedBranch (Tn : PrescribedThickening d S O u)
    (P : IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (k : BranchLabel P) : PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞ :=
  if k.2 then (J k.1).right else (J k.1).left

def translatedFamily {C : PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞}
    {c:ℂ} {S:Set ℂ} {a b:ℝ} (N : BranchGermExtension C c S a b) (t:ℝ) : Diff :=
  ((translation c).symm.trans (N.D t)).trans (translation c)

/-- Original selected-germ target. The actual J and all centers stay fixed;
only its supported realization rooms and common core may shrink. No local
extension, global K, successful pair equivalence or unchanged normal jet is input. -/
def selectedSameJGermGlobalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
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
        H1 (P.normal_form i) ((J i).right_jet.change.Lambda p))

end Poincare4D.ActualRelativeGermFinite
