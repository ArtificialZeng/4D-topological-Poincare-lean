import FiniteGermConsumer
import OriginalOpenQuotientCore
import Mathlib.Topology.Homeomorph.Quotient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec ActualPrescribedQuotientNextSpec
open ActualRelativeGermPlumbing ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy ActualGlobalPlumbingPasting

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- The true pullback of the whole original open product domain. No claim that
K preserves this smaller product is made. -/
def pulledParameters (K:Diff) (Ω:Set ℂ) (r:ℝ) : Set (ℂ × ℂ) :=
  K ⁻¹' OpenParameters Ω r

/-- Conjugate the actual original generators, retaining all original domain
conditions. This relation is NOT defined from equality of image points. -/
def normalizedStep (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    {δ ρ:ℝ} (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (p q:ℂ × ℂ) : Prop := prescribedPlumbingStep Tn P J (K p) (K q)

def normalizedSetoid (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    {δ ρ:ℝ} (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) : Setoid (pulledParameters K Ω r) :=
  Relation.EqvGen.setoid (fun p q=>normalizedStep Tn P J K p.val q.val)

abbrev NormalizedQuotient (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    {δ ρ:ℝ} (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) := Quotient (normalizedSetoid Tn P J K Ω r)

/-- Full realization and exact markings of H ∘ K on its actual pulled domain.
This output deliberately does not introduce a new normal frame or prescribed jet. -/
structure NormalizedRealization (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (K:Diff) (Ω:Set ℂ) (r:ℝ) where
  open_domain : IsOpen (pulledParameters K Ω r)
  zero_mem : ∀z∈S,(z,0)∈pulledParameters K Ω r
  image_eq : (Tn.H ∘ K) '' pulledParameters K Ω r = Tn.H '' OpenParameters Ω r
  open_image : IsOpen ((Tn.H ∘ K) '' pulledParameters K Ω r)
  original_disk : d '' S ⊆ (Tn.H ∘ K) '' pulledParameters K Ω r
  toOriginal : NormalizedQuotient Tn P J K Ω r ≃ₜ NonlinearPlumbingQuotient Tn P J Ω r
  original_mark : ∀p:pulledParameters K Ω r,
    toOriginal (Quotient.mk _ p)=Quotient.mk _ ⟨K p.val,p.property⟩
  original_inverse : ∀p:OpenParameters Ω r,
    toOriginal.symm (Quotient.mk _ p)=Quotient.mk _
      ⟨K.symm p.val,by change K (K.symm p.val)∈OpenParameters Ω r;rw [K.apply_symm_apply];exact p.property⟩
  E : NormalizedQuotient Tn P J K Ω r ≃ₜ (Tn.H '' OpenParameters Ω r)
  forward : ∀p:pulledParameters K Ω r,(E (Quotient.mk _ p)).val=Tn.H (K p.val)
  inverse : ∀y:Tn.H '' OpenParameters Ω r,∀p:pulledParameters K Ω r,
    Tn.H (K p.val)=y.val → E.symm y=Quotient.mk _ p
  kernel : ∀p q:pulledParameters K Ω r,
    (normalizedSetoid Tn P J K Ω r).r p q ↔ Tn.H (K p.val)=Tn.H (K q.val)
  zero_mark : ∀p:pulledParameters K Ω r,p.val.2=0→(E (Quotient.mk _ p)).val=d p.val.1
  frontier_mark : ∀p:pulledParameters K Ω r,p.val.1∈frontier S→
    (E (Quotient.mk _ p)).val=Tn.H p.val
  frontier_no_extra : ∀p q:pulledParameters K Ω r,p.val.1∈frontier S→
    (Quotient.mk (normalizedSetoid Tn P J K Ω r) p=Quotient.mk _ q ↔ p=q)

/-- The original J is held fixed. The actual finite K is produced, with its
original branch marks retained, before realizing the conjugated quotient. -/
def normalizedSameJOutput (Tn:PrescribedThickening d S O u)
    (P:IsolatedDoublePointPacket d S) {δ ρ:ℝ}
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω:Set ℂ) (r:ℝ) : Prop :=
  ∃ a b ε:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<ε ∧
    ∃ N:∀k:BranchLabel P,BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) S a b,
    ∃ Z:FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
      (∀k,ε<(N k).epsilon) ∧
      (∀ k p,p∈branchCore ε → Z.K 1 (shift (branchCenter k) p)=
        shift (branchCenter k) (selectedBranch Tn P J k p)) ∧
      (∀ i p,p∈branchCore ε → Tn.H (Z.K 1 (shift i.val.val.1 p))=
        H0 (P.normal_form i) ((J i).left_jet.change.Lambda p)) ∧
      (∀ i p,p∈branchCore ε → Tn.H (Z.K 1 (shift i.val.val.2 p))=
        H1 (P.normal_form i) ((J i).right_jet.change.Lambda p)) ∧
      Nonempty (NormalizedRealization Tn P J (Z.K 1) Ω r)

/-- Raw original entry: both open quotient and supported finite K are outputs,
not hypotheses. The original disk, H, prescribed section and packet are retained. -/
def normalizedPrescribedOpenQuotientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (_hd:ContMDiff IPlane JFour ∞ d) (S:Set ℂ) (_hS:IsCompact S)
    (_hi:∀z∈S,JFour.IsInteriorPoint (d z)) (O:Set ℂ)
    (u:∀z:ℂ,TangentSpace JFour (d z))
    (_hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    (_hcenters:∀i:P.representatives,i.val.val.1∈interior S∧i.val.val.2∈interior S),
    ∃δ ρ:ℝ,0<δ∧0<ρ∧ρ<Tn.radius∧
      (∀i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S∧
        sourceClosedBall i.val.val.2 δ⊆interior S)∧
      ∃J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ,
      ∃Ω:Set ℂ,IsOpen Ω∧S⊆Ω∧Ω⊆Tn.omega∧
      ∃r:ℝ,0<r∧r<ρ∧normalizedSameJOutput Tn P J Ω r

end Poincare4D.ActualNormalizedOpenQuotient
