import IdealAmbientRelation
import IdealCompactAssembly
import IdealHoles
import SupportedQuotientTopology
import QuotientComparison

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking (restrictPiece NearHomeomorphismRel SupportedIn)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

structure AlphaCoreModel (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ) where
  Q : Type
  metricQ : MetricSpace Q
  π : Ambient → Q
  stepOne : IsStepOneMap P π
  X₂ : Type
  metricX₂ : MetricSpace X₂
  α₂ : ↥(π '' coreK) → X₂
  disk : IsDiskQuotient P θ π α₂
  Y : Type
  metricY : MetricSpace Y
  α₃ : X₂ → Y
  hole : IsHoleQuotient P π α₂ α₃
attribute [instance] AlphaCoreModel.metricQ AlphaCoreModel.metricX₂ AlphaCoreModel.metricY

variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
variable {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}

theorem exists_alphaCoreModel (hP : IsPathDesign P) (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) :
    Nonempty (AlphaCoreModel P θ) := by
  obtain ⟨Q,mQ,π,hπ⟩ := (idealStepOne_holds P hP).1
  obtain ⟨X₂,m₂,α₂,h₂⟩ := exists_diskQuotient hP hn hρ hF π hπ
  obtain ⟨Y,mY,α₃,h₃⟩ := exists_holeQuotient hP hn hρ hF hπ h₂
  exact ⟨⟨Q,mQ,π,hπ,X₂,m₂,α₂,h₂,Y,mY,α₃,h₃⟩⟩

def AlphaCoreModel.F (M : AlphaCoreModel P θ) : ↥coreK → M.Y := M.α₃ ∘ M.α₂ ∘ restrictPiece M.π coreK

theorem AlphaCoreModel.continuous_F (M : AlphaCoreModel P θ) : Continuous M.F :=
  M.hole.1.comp (M.disk.1.comp ((M.stepOne.1.comp continuous_subtype_val).subtype_mk _))

theorem AlphaCoreModel.surjective_F (M : AlphaCoreModel P θ) : Function.Surjective M.F := by
  apply M.hole.2.1.comp (M.disk.2.1.comp ?_)
  rintro ⟨u,⟨x,hx,hxu⟩⟩
  exact ⟨⟨x,hx⟩,Subtype.ext hxu⟩

theorem AlphaCoreModel.fibres (M : AlphaCoreModel P θ) (hP : IsPathDesign P)
    (hn : ∀ e, ([] : List Step) ∉ P e) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) (x y : ↥coreK) :
    M.F x = M.F y ↔ AmbientMinusRel P θ x y :=
  (idealAmbientRelation_holds P hP hn ρ ε κ W θ hρ hF).2 M.π M.stepOne M.α₂ M.disk M.α₃ M.hole x y

theorem AlphaCoreModel.approx (M : AlphaCoreModel P θ) (hs : idealStepThreeTarget)
    (hP : IsPathDesign P) (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hS : ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p))
    (A : Set ↥coreK) (hA : IsClosed A) (m : ℕ) (hAm : ∀ x ∈ A, (x : Ambient) ∉ stage4 P m)
    (hAd : ∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ placedDisk p (θ e p))
    (hAh : ∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ closedHole e p) : NearHomeomorphismRel M.F A :=
  (idealCompactAssembly_holds hs P hP hn ρ ε κ W θ hρ hF hS M.π M.stepOne M.α₂ M.disk M.α₃ M.hole
    A hA m hAm hAd hAh).2

theorem canonical_minus_spec : IsAmbientMinusQuotient P θ (ambientMinusProjection P θ) :=
  ⟨isQuotientMap_quot_mk,fun _ _ => ⟨Quot.eqvGen_exact,Quot.eqvGen_sound⟩⟩

theorem minus_support (hP : IsPathDesign P) (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {Y : Type} [TopologicalSpace Y] {q : Ambient → Y} (hq : IsAmbientMinusQuotient P θ q)
    (x y : Ambient) (he : q x = q y) (hne : x ≠ y) : x ∈ coreK ∧ y ∈ coreK := by
  have h := (idealAmbientRelation_holds P hP hn ρ ε κ W θ hρ hF).1 x y ((hq.2 x y).1 he) hne
  exact ⟨coreU_subset_coreK h.1,coreU_subset_coreK h.2⟩

theorem AlphaCoreModel.compact_kernel (M : AlphaCoreModel P θ) (hP : IsPathDesign P)
    (hn : ∀ e, ([] : List Step) ∉ P e) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) {Y : Type} [TopologicalSpace Y]
    (q : Ambient → Y) (hq : IsAmbientMinusQuotient P θ q) : IsCompact (coreKernel q coreK) := by
  haveI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hc : IsCompact {p : ↥coreK × ↥coreK | M.F p.1 = M.F p.2} :=
    (isClosed_eq (M.continuous_F.comp continuous_fst) (M.continuous_F.comp continuous_snd)).isCompact
  have he : coreKernel q coreK = Prod.map Subtype.val Subtype.val '' {p : ↥coreK × ↥coreK | M.F p.1 = M.F p.2} := by
    ext p
    constructor
    · rintro ⟨hx,hy,hxy⟩
      exact ⟨(⟨p.1,hx⟩,⟨p.2,hy⟩),(M.fibres hP hn hρ hF _ _).2 ((hq.2 _ _).1 hxy),rfl⟩
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      exact ⟨x.2,y.2,(hq.2 _ _).2 ((M.fibres hP hn hρ hF _ _).1 hxy)⟩
  rw [he]
  exact hc.image (continuous_subtype_val.prodMap continuous_subtype_val)
end Poincare4D.IdealWholeModel
