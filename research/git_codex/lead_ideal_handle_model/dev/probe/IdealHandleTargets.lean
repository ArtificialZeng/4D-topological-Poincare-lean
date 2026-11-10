import IdealHandleDecomposition
import NullStarLikeRel

/-!
Frozen statements only. None of the recognition, localization, completion or
comparison propositions in this module is asserted as a theorem.
-/
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking (IsFlatFourCell)
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- The ideal version of Theorem 8.1: actual quotient existence, recognition of
its canonical quotient, and source-majorant approximation fixing a closed collar.
The standard handle is noncompact in its normal direction. -/
def idealTheorem81Target : Prop :=
  ∀ (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    AdmissibleDesign P θ →
    (∃ (Y : Type) (_ : MetricSpace Y) (q : Handle → Y), IsHandleAlphaQuotient P θ q) ∧
    (∃ h : Handle ≃ₜ HandleAlphaQuotient P θ,
      ∀ x ∈ protectedCollar, h x = handleAlphaProjection P θ x) ∧
    ∀ {Y : Type} [MetricSpace Y] (q : Handle → Y), IsHandleAlphaQuotient P θ q →
      IsProperMap q ∧ MajorantNearHomeomorphismRel q protectedCollar

/-- No annular equivalence class crosses either deleted radial end or the base
boundary. This needs heightwise algebra, in addition to compact-core support. -/
def annularSaturationTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    AdmissibleDesign P θ →
    ∀ X Y : Ambient, X ∈ annularDomain → AmbientMinusRel P θ X Y → Y ∈ annularDomain

/-- The geometric cell statement, before dividing out any type I/II classes. -/
def typeIIIFlatTarget : Prop := IsFlatFourCell typeIII

/-- Quotient existence, properness and the annular quotient comparison only.
In particular this does NOT give a homeomorphism of the whole quotient with H.
The small diagram is induced by the explicit chart, not arbitrary recognition. -/
def handleQuotientTopologyTarget : Prop :=
  idealAmbientRelationTarget →
  ∀ (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    AdmissibleDesign P θ →
    (∃ (Y : Type) (_ : MetricSpace Y) (q : Handle → Y), IsHandleAlphaQuotient P θ q) ∧
    ∀ {Y : Type} [MetricSpace Y] (q : Handle → Y), IsHandleAlphaQuotient P θ q →
      IsProperMap q ∧
      (∃ y₀ : Y, q ⁻¹' {y₀} = typeIII) ∧
      IsOpen (q '' annularImage) ∧ (q ⁻¹' (q '' annularImage) = annularImage) ∧
      IsOpen (q '' collarRegion) ∧
      IsQuotientMap (imageRestriction q collarRegion) ∧
      Function.Injective (imageRestriction q collarRegion) ∧
      ∀ {Z : Type} [MetricSpace Z] (qa : Ambient → Z), IsAmbientMinusQuotient P θ qa →
        ∃ h : ↥(qa '' annularDomain) ≃ₜ ↥(q '' annularImage),
          ∀ X : Annular,
            ((h (imageRestriction qa annularDomain X) : ↥(q '' annularImage)) : Y) = q (chart X)

/-- Concrete local Euclidean condition, including the separability convention of §7.
This is geometry of the SOURCE, not recognition of a decomposition quotient. -/
def IsFourManifold (X : Type) [TopologicalSpace X] : Prop :=
  SecondCountableTopology X ∧
  ∀ x : X, ∃ k : OpenPartialHomeomorph X (ℂ × ℂ), x ∈ k.source

def ambientManifoldTarget : Prop := IsFourManifold Ambient

/-- Noncompact, relative restriction (Thm 7.3) in the manifold setting of the
paper. A majorant approximation already makes Y homeomorphic to X. -/
def majorantOpenRestrictionTarget : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] [LocallyCompactSpace X]
    (q : X → Y), IsFourManifold X → IsProperMap q → IsQuotientMap q →
    ∀ A : Set X, IsClosed A → (∀ x ∈ A, ∀ y : X, q y = q x → y = x) →
    MajorantNearHomeomorphismRel q A →
    ∀ U : Set X, IsOpen U → q ⁻¹' (q '' U) = U →
      MajorantNearHomeomorphismRel (imageRestriction q U) (Subtype.val ⁻¹' A)

/-- Invariance of source-majorant approximation under changes of coordinates.
Uniform continuity of an arbitrary target homeomorphism is not assumed. -/
def majorantTransportTarget : Prop :=
  ∀ {X Y X' Y' : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y']
    [LocallyCompactSpace X] (q : X → Y) (hs : X' ≃ₜ X) (ht : Y ≃ₜ Y')
    (A : Set X), MajorantNearHomeomorphismRel q A →
      MajorantNearHomeomorphismRel (fun x => ht (q (hs x))) (hs ⁻¹' A)

/-- The collar extension on p.426, stated only for this handle and its explicit
central cell. The collar map is a homeomorphism onto an open image, by its
quotient and injectivity hypotheses. No generic locality assertion for arbitrary
locally compact spaces is used. -/
def annularCollarGluingTarget : Prop :=
  ∀ {Y : Type} [MetricSpace Y] (q : Handle → Y), IsProperMap q → IsQuotientMap q →
    ∀ y₀ : Y, q ⁻¹' {y₀} = typeIII →
      IsOpen (q '' annularImage) → q ⁻¹' (q '' annularImage) = annularImage →
      IsOpen (q '' collarRegion) →
      IsQuotientMap (imageRestriction q collarRegion) →
      Function.Injective (imageRestriction q collarRegion) →
      MajorantNearHomeomorphismRel (imageRestriction q annularImage) (Subtype.val ⁻¹' protectedCollar) →
        MajorantNearHomeomorphismRel (imageRestriction q typeIIIᶜ) (Subtype.val ⁻¹' protectedCollar)

/-- The preliminary reduction on p.426 in a noncompact, relative form. This is a
GENERIC completion theorem with one flat cell; it does not assume recognition of
the handle quotient. Its proof must control the end at the removed cell. -/
def singleFlatCellCompletionTarget : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] [LocallyCompactSpace X]
    (q : X → Y), IsProperMap q → IsQuotientMap q →
    ∀ (C A : Set X) (y₀ : Y), q ⁻¹' {y₀} = C → IsFlatFourCell C →
      IsClosed A → Disjoint C A →
      MajorantNearHomeomorphismRel (imageRestriction q Cᶜ) (Subtype.val ⁻¹' A) →
        MajorantNearHomeomorphismRel q A

/-- Conditional reduction to be proved AFTER review. Step 3 remains explicit.
The two phase-1 propositions are premises, not claimed suppliers here. -/
def idealTheorem81ReductionTarget : Prop :=
  idealStepThreeTarget → idealAmbientRelationTarget → idealAmbientLocalizationTarget →
    annularSaturationTarget → typeIIIFlatTarget → handleQuotientTopologyTarget →
    ambientManifoldTarget → majorantOpenRestrictionTarget → majorantTransportTarget → annularCollarGluingTarget →
    singleFlatCellCompletionTarget → idealTheorem81Target

end Poincare4D.IdealHandleModel
