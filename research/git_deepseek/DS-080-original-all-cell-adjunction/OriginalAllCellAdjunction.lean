import ActualAllCellUpperTransport
import AllStrataAdjunction
import AllStrataBoundaryPreservation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualJointGlobalRegularFamily ActualJointUpperTransport HCAllStrataCriticalValueContract
open NativeComparisonTransport
open Poincare4D.AllStrataPairBoundaryPreservation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- The original adjunction of the LITERAL whole original cell union is
homeomorphic to the actual normalized H₀ target.  It is the literal
composition of the two already proved homeomorphisms: the union adjunction
homeomorphism of `A.cut` and the simultaneous all-strata pasting
homeomorphism.  No new cell model, face model, compactness or Sigma
construction is introduced. -/
def originalAdjunctionInitialHomeomorph (hg : Continuous g) :
    A.cut.adjunction ≃ₜ allAttachmentTarget A :=
  (A.cut.unionHomeomorph hg).trans (allStrataPastingHomeomorph A)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem originalAdjunctionInitialHomeomorph_apply (hg : Continuous g)
    (z : A.cut.adjunction) :
    originalAdjunctionInitialHomeomorph A hg z =
      allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg z) :=
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- On an original lower point the initial composed map is the pasted map of
the underlying original lower point.  This is the exact literal value, not a
claim that all lower points are fixed. -/
theorem originalAdjunctionInitialHomeomorph_lower (hg : Continuous g)
    (x : A.cut.lowerSet) :
    (originalAdjunctionInitialHomeomorph A hg (A.cut.lowerCopy x)).val =
      (allStrataPastingHomeomorph A
        (⟨x.val, Or.inl x.property⟩ : allAttachmentSource A)).val := by
  rw [originalAdjunctionInitialHomeomorph_apply]
  exact congrArg (fun y : allAttachmentSource A =>
    (allStrataPastingHomeomorph A y).val)
    (Subtype.ext (A.cut.unionHomeomorph_lower hg x))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- On an entire original cell the initial composed map is the pasted map of
the cell image, with the whole cell contribution retained. -/
theorem originalAdjunctionInitialHomeomorph_cell (hg : Continuous g)
    (q : A.cut.cells) :
    (originalAdjunctionInitialHomeomorph A hg (A.cut.cellCopy q)).val =
      (allStrataPastingHomeomorph A
        (⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩ : allAttachmentSource A)).val := by
  rw [originalAdjunctionInitialHomeomorph_apply]
  exact congrArg (fun y : allAttachmentSource A =>
    (allStrataPastingHomeomorph A y).val)
    (Subtype.ext (A.cut.unionHomeomorph_cell hg q))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Exact bottom-end trace of the actual pasted map followed by an ambient
homeomorphism preserving the original bottom end.  The lower and entire-cell
contributions are both retained. -/
theorem originalUpperMap_trace_bottom (hg : Continuous g)
    {E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)}
    (hE : ∀x, E x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P)))
    (z : A.cut.adjunction) :
    (E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg z) :
        CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ↔
      (∃x : A.cut.lowerSet,
        x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
      (∃q : A.cut.cells,
        A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q) := by
  let u : allAttachmentSource A := A.cut.unionHomeomorph hg z
  have hp : (allStrataPastingHomeomorph A u : CappedCylinder (U:Set P))∈
      range (bottom (U:Set P)) ↔ u.val∈range (bottom (U:Set P)) :=
    (allStrataPastingHomeomorph_ends_iff A u).1
  have hu : u.val∈range (bottom (U:Set P)) ↔
      (∃x : A.cut.lowerSet,
        x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
      (∃q : A.cut.cells,
        A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q) :=
    A.cut.unionHomeomorph_trace hg (range (bottom (U:Set P))) z
  exact (hE (allStrataPastingHomeomorph A u)).trans (hp.trans hu)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Exact top-end trace of the actual pasted map followed by an ambient
homeomorphism preserving the original top end.  The lower and entire-cell
contributions are both retained. -/
theorem originalUpperMap_trace_top (hg : Continuous g)
    {E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)}
    (hE : ∀x, E x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))
    (z : A.cut.adjunction) :
    (E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg z) :
        CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) ↔
      (∃x : A.cut.lowerSet,
        x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
      (∃q : A.cut.cells,
        A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q) := by
  let u : allAttachmentSource A := A.cut.unionHomeomorph hg z
  have hp : (allStrataPastingHomeomorph A u : CappedCylinder (U:Set P))∈
      range (top (U:Set P)) ↔ u.val∈range (top (U:Set P)) :=
    (allStrataPastingHomeomorph_ends_iff A u).2
  have hu : u.val∈range (top (U:Set P)) ↔
      (∃x : A.cut.lowerSet,
        x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
      (∃q : A.cut.cells,
        A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q) :=
    A.cut.unionHomeomorph_trace hg (range (top (U:Set P))) z
  exact (hE (allStrataPastingHomeomorph A u)).trans (hp.trans hu)

/-- The full original upper comparison with every parameter internally
selected from the actual all-cell transport producer.  The forward value is
literally the ambient end-preserving homeomorphism applied to the actual
pasted whole-cell adjunction map; the original lower and entire-cell copy
formulas and both exact end traces are retained.  No lower-cut fixing, new
homeomorphism, input certificate or interior-point removal is assumed. -/
theorem exists_originalAdjunction_upper_comparison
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
          (∀z, (Φ z).val =
            E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) :
              CappedCylinder (U:Set P))) ∧
          (∀x : A.cut.lowerSet, (Φ (A.cut.lowerCopy x)).val =
            E (allStrataPastingHomeomorph A
              (⟨x.val, Or.inl x.property⟩ : allAttachmentSource A) :
              CappedCylinder (U:Set P))) ∧
          (∀q : A.cut.cells, (Φ (A.cut.cellCopy q)).val =
            E (allStrataPastingHomeomorph A
              (⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩ : allAttachmentSource A) :
              CappedCylinder (U:Set P))) ∧
          (∀z, (Φ z).val∈range (bottom (U:Set P)) ↔
            (∃x : A.cut.lowerSet,
              x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells,
              A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q)) ∧
          (∀z, (Φ z).val∈range (top (U:Set P)) ↔
            (∃x : A.cut.lowerSet,
              x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells,
              A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q)) := by
  obtain ⟨ρ,hρ,hρη,A,E,e,he,hE,-⟩ :=
    exists_actual_all_cell_upper_transport F hends c hc η hη hg hsub hbottom htop
  let Φ : A.cut.adjunction ≃ₜ
      ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _) :=
    (A.cut.unionHomeomorph hg.continuous).trans e
  refine ⟨ρ,hρ,hρη,A,E,Φ,?_,?_,?_,?_,?_⟩
  · intro z
    simpa only [Φ, Homeomorph.trans_apply] using
      he (A.cut.unionHomeomorph hg.continuous z)
  · intro x
    have hx : A.cut.unionHomeomorph hg.continuous (A.cut.lowerCopy x) =
        (⟨x.val, Or.inl x.property⟩ : allAttachmentSource A) :=
      Subtype.ext (A.cut.unionHomeomorph_lower hg.continuous x)
    simpa only [Φ, Homeomorph.trans_apply, hx] using
      he (A.cut.unionHomeomorph hg.continuous (A.cut.lowerCopy x))
  · intro q
    have hq : A.cut.unionHomeomorph hg.continuous (A.cut.cellCopy q) =
        (⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩ : allAttachmentSource A) :=
      Subtype.ext (A.cut.unionHomeomorph_cell hg.continuous q)
    simpa only [Φ, Homeomorph.trans_apply, hq] using
      he (A.cut.unionHomeomorph hg.continuous (A.cut.cellCopy q))
  · intro z
    have hv : (Φ z).val =
        E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) :
          CappedCylinder (U:Set P)) := by
      simpa only [Φ, Homeomorph.trans_apply] using
        he (A.cut.unionHomeomorph hg.continuous z)
    rw [hv]
    exact originalUpperMap_trace_bottom (A:=A) hg.continuous
      (E:=E) (fun x => (hE x).1) z
  · intro z
    have hv : (Φ z).val =
        E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) :
          CappedCylinder (U:Set P)) := by
      simpa only [Φ, Homeomorph.trans_apply] using
        he (A.cut.unionHomeomorph hg.continuous z)
    rw [hv]
    exact originalUpperMap_trace_top (A:=A) hg.continuous
      (E:=E) (fun x => (hE x).2) z

/-- CP2 exact form: after eliminating all flow and rounding parameters through
the actual transport producer, the whole original adjunction is homeomorphic
to the literal whole original upper sublevel `{w | g w≤c+A.b/4}`. -/
theorem exists_originalAdjunction_upper_homeomorph
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      Nonempty (A.cut.adjunction ≃ₜ
        ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _)) := by
  obtain ⟨ρ,hρ,hρη,A,E,Φ,-,-,-,-,-⟩ :=
    exists_originalAdjunction_upper_comparison F hends c hc η hη
      hg hsub hbottom htop
  exact ⟨ρ,hρ,hρη,A,⟨Φ⟩⟩

end Poincare4D.ActualAllStrataPairPasting
