import BottomCompositeValues
import TopBoundaryQuotient
import OriginalAdjunctionEndRestrictions

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ProperCobordism Poincare4D.ProperJointHandles
open Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCCommonEndCutContract Poincare4D.HCAllStrataCriticalValueContract
open Poincare4D.NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P]
attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- Core consumer of the single DS081 end-restriction producer: on the SAME
actual `A`, `E` and `Φ`, the actual DS082 bottom quotient composite and the
actual DS084 top quotient composite are real homeomorphisms onto the literal
original `f₀` and `f₁` upper sublevels.  The DS081 ambient formula `he` and the
four arbitrary-point / inverse compatibility values are retained.  This is the
checkpoint before the four original lower/cell values are added. -/
theorem exists_bothBoundaryAdjunctionUpper_core
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
      ∃Φ : A.cut.adjunction ≃ₜ
        ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _),
      ∃EB : bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
        {x : P // f₀ x≤c+A.b/4},
      ∃ET : topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
        {x : U // f₁ x≤c+A.b/4},
      (∀z, (Φ z).val =
        E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) :
          CappedCylinder (U:Set P))) ∧
      (∀z : bottomBoundaryAdjunction (T:=A.cut) hbottom,
        bottom (U:Set P) ((EB z).val) =
          (Φ ((bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous z).val)).val) ∧
      (∀z : topBoundaryAdjunction (T:=A.cut) htop,
        top (U:Set P) ((ET z).val) =
          (Φ ((topBoundaryAdjunctionHomeomorph A htop hg.continuous z).val)).val) ∧
      (∀x : {x : P // f₀ x≤c+A.b/4},
        (Φ ((bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous
          (EB.symm x)).val)).val = bottom (U:Set P) x.val) ∧
      (∀x : {x : U // f₁ x≤c+A.b/4},
        (Φ ((topBoundaryAdjunctionHomeomorph A htop hg.continuous
          (ET.symm x)).val)).val = top (U:Set P) x.val) := by
  obtain ⟨ρ,hρ,hρη,A,E,Φ,eB,eT,he,_hlow,_hcell,_hB,_hT,
    hBforward,hTforward,hBinverse,hTinverse⟩ :=
    exists_originalAdjunction_end_restrictions F hends c hc η hη hg hsub hbottom htop
  let QB := bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous
  let QT := topBoundaryAdjunctionHomeomorph A htop hg.continuous
  let EB := QB.trans eB
  let ET := QT.trans eT
  refine ⟨ρ,hρ,hρη,A,E,Φ,EB,ET,he,?_,?_,?_,?_⟩
  · intro z
    simpa only [EB, Homeomorph.trans_apply] using hBforward (QB z)
  · intro z
    simpa only [ET, Homeomorph.trans_apply] using hTforward (QT z)
  · intro x
    have h : QB (EB.symm x) = eB.symm x := by simp [EB]
    rw [h]
    exact hBinverse x
  · intro x
    have h : QT (ET.symm x) = eT.symm x := by simp [ET]
    rw [h]
    exact hTinverse x

/-- DS085 final producer.  The single DS081 invocation supplies one actual
`A`, one actual ambient `E` and one actual upper comparison `Φ`; the actual
DS082 bottom and DS084 top quotient composites `EB`/`ET` are then composed on
that same data.  The conclusion returns the DS081 ambient formula, both
arbitrary-point values, both inverse values, and the four full original
lower/whole-cell compatibility values obtained from the DS083/DS084 complete
composite formulas.  No desired map, trace certificate or second `A` is an
input. -/
theorem exists_bothBoundaryAdjunctionUpper
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
      ∃Φ : A.cut.adjunction ≃ₜ
        ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _),
      ∃EB : bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
        {x : P // f₀ x≤c+A.b/4},
      ∃ET : topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
        {x : U // f₁ x≤c+A.b/4},
      (∀z, (Φ z).val =
        E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) :
          CappedCylinder (U:Set P))) ∧
      (∀z : bottomBoundaryAdjunction (T:=A.cut) hbottom,
        bottom (U:Set P) ((EB z).val) =
          (Φ ((bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous z).val)).val) ∧
      (∀z : topBoundaryAdjunction (T:=A.cut) htop,
        top (U:Set P) ((ET z).val) =
          (Φ ((topBoundaryAdjunctionHomeomorph A htop hg.continuous z).val)).val) ∧
      (∀x : {x : P // f₀ x≤c+A.b/4},
        (Φ ((bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous
          (EB.symm x)).val)).val = bottom (U:Set P) x.val) ∧
      (∀x : {x : U // f₁ x≤c+A.b/4},
        (Φ ((topBoundaryAdjunctionHomeomorph A htop hg.continuous
          (ET.symm x)).val)).val = top (U:Set P) x.val) ∧
      (∀x : bottomBoundaryLower (T:=A.cut),
        bottom (U:Set P)
          ((EB (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
            (bottomBoundaryAttaching (T:=A.cut) hbottom) x)).val) =
          (Φ (A.cut.lowerCopy ⟨bottom (U:Set P) x.val, by
            change g (bottom (U:Set P) x.val) ≤ c-A.cut.δ
            rw [hbottom]
            exact x.property⟩)).val) ∧
      (∀q : BottomBoundaryCells (F:=F) (c:=c),
        bottom (U:Set P)
          ((EB (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
            (bottomBoundaryAttaching (T:=A.cut) hbottom) q)).val) =
          (Φ (A.cut.cellCopy
            (bottomBoundaryCellInclusion (T:=A.cut) q))).val) ∧
      (∀x : topBoundaryLower (T:=A.cut),
        top (U:Set P)
          ((ET (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
            (topBoundaryAttaching (T:=A.cut) htop) x)).val) =
          (Φ (A.cut.lowerCopy ⟨top (U:Set P) x.val, by
            change g (top (U:Set P) x.val) ≤ c-A.cut.δ
            rw [htop]
            exact x.property⟩)).val) ∧
      (∀q : TopBoundaryCells (F:=F) (c:=c),
        top (U:Set P)
          ((ET (adjunctionCell (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
            (topBoundaryAttaching (T:=A.cut) htop) q)).val) =
          (Φ (A.cut.cellCopy
            (topBoundaryCellInclusion (T:=A.cut) q))).val) := by
  obtain ⟨ρ,hρ,hρη,A,E,Φ,EB,ET,he,hB,hT,hBinv,hTinv⟩ :=
    exists_bothBoundaryAdjunctionUpper_core F hends c hc η hη hg hsub hbottom htop
  refine ⟨ρ,hρ,hρη,A,E,Φ,EB,ET,he,hB,hT,hBinv,hTinv,?_,?_,?_,?_⟩
  · intro x
    have h := hB (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
      (bottomBoundaryAttaching (T:=A.cut) hbottom) x)
    rw [bottomBoundaryAdjunctionHomeomorph_lower] at h
    exact h
  · intro q
    have h := hB (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
      (bottomBoundaryAttaching (T:=A.cut) hbottom) q)
    rw [bottomBoundaryAdjunctionHomeomorph_cell] at h
    exact h
  · intro x
    have h := hT (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
      (topBoundaryAttaching (T:=A.cut) htop) x)
    rw [topBoundaryAdjunctionHomeomorph_lower] at h
    exact h
  · intro q
    have h := hT (adjunctionCell (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
      (topBoundaryAttaching (T:=A.cut) htop) q)
    rw [topBoundaryAdjunctionHomeomorph_cell] at h
    exact h

end Poincare4D.ActualAllStrataPairPasting
