import ActualJointFamilyRefinement
import ActualMorseDecomposition

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.RegularChartFamilyRefinement
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperMorseHandleAttachment ProperJointHandles
open CountableMorseSupplier CountableBufferedAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Only the genuine finite interior families change. The original function,
levels, buffers, noncritical neighborhoods, ends and regular bands remain.
The resulting SOURCE TOWER is reconstructed, not equated to the old tower. -/
def refinedMorseInputs (D : OriginalMorseData U g f₀ f₁) (A : MorseInputs U g f₀ f₁) :
    MorseInputs U g f₀ f₁ :=
  { A with family := fun n => refinedJointFamily D (A.family n) }

@[simp] theorem refinedMorseInputs_level (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁) : (refinedMorseInputs D A).level=A.level := rfl
@[simp] theorem refinedMorseInputs_buffer (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁) : (refinedMorseInputs D A).buffer=A.buffer := rfl
@[simp] theorem refinedMorseInputs_neighborhood (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁) : (refinedMorseInputs D A).neighborhood=A.neighborhood := rfl
@[simp] theorem refinedMorseInputs_family (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁) (n : ℕ) :
    (refinedMorseInputs D A).family n=refinedJointFamily D (A.family n) := rfl

/-- Both physical-end handle families remain literally the SAME at every
stage. This statement does not identify old/new attachment source types. -/
theorem refinedMorseInputs_same_ends (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁) (n : ℕ) :
    ((refinedMorseInputs D A).family n).bottom=(A.family n).bottom ∧
    ((refinedMorseInputs D A).family n).top=(A.family n).top := ⟨rfl,rfl⟩

theorem refinedMorseInputs_sphere_levels_regular (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁) (n : ℕ) (p) :
    RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
      (g p.val+(handleRadius (((refinedMorseInputs D A).family n).interior.D p))^2/2) ∧
    RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
      (g p.val-handleHeight (((refinedMorseInputs D A).family n).interior.D p)) :=
  refinedJointFamily_sphere_levels_regular D (A.family n) p

/-- New actual literal-source realization after genuine family refinement.
No desired source, transition, global homeomorphism or compatibility is input. -/
def refinedCountableHomeomorph (D : OriginalMorseData U g f₀ f₁)
    (A : MorseInputs U g f₀ f₁)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    actualColimit (refinedMorseInputs D A) D.smooth D.sublevels hbottom htop ≃ₜ
      CappedCylinder (U:Set P) :=
  actualCountableHomeomorph (refinedMorseInputs D A) D.smooth D.sublevels hbottom htop

/-- Faithful original-data terminal: select original levels/families internally,
refine the actual families, and reconstruct a NEW literal colimit. The same
original controlled exhaustion and all original physical-end traces survive.
Neither old/new source equality nor product/cancellation is asserted. -/
theorem exists_original_refined_countable_morse_decomposition
    (D : OriginalMorseData U g f₀ f₁)
    (H J : C(unitInterval × CappedCylinder (U:Set P),CappedCylinder (U:Set P)))
    (K : CompactExhaustion (CappedCylinder (U:Set P)))
    (hK : ∀n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
      H J (K n) (K (n+1))) :
    let hbottom := fun x : P => congrFun
      (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D) x
    let htop := fun x : U => congrFun
      (ActualIsolatedCriticalValueGap.original_top_restriction_eq D) x
    ∃A₀ A : MorseInputs U g f₀ f₁,
      A=refinedMorseInputs D A₀ ∧ A.level=A₀.level ∧ A.buffer=A₀.buffer ∧
      A.neighborhood=D.neighborhood ∧
      (∀n p, RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
          (g p.val+(handleRadius ((A.family n).interior.D p))^2/2) ∧
        RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁)
          (g p.val-handleHeight ((A.family n).interior.D p))) ∧
      ∃Q : CompactExhaustion (CappedCylinder (U:Set P)),
        (∀n, Q n={x | g x≤A.level n}) ∧ (∀n, K n⊆interior (Q n)) ∧
        (∀n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
          H J (Q n) (Q (n+1))) ∧
        ∃E : actualColimit A D.smooth D.sublevels hbottom htop ≃ₜ CappedCylinder (U:Set P),
          E=actualCountableHomeomorph A D.smooth D.sublevels hbottom htop ∧
          (∀n x, E (colimitInclusion A D.smooth D.sublevels hbottom htop n x)=
            ((stages A D.smooth D.sublevels hbottom htop n).homeo x).val) ∧
          (∀z, (E z∈range (bottom (U:Set P)) ↔
            z∈colimitBottomTrace A D.smooth D.sublevels hbottom htop) ∧
            (E z∈range (top (U:Set P)) ↔
            z∈colimitTopTrace A D.smooth D.sublevels hbottom htop)) ∧
          ∀n, Topology.IsClosedEmbedding (colimitInclusion A D.smooth D.sublevels hbottom htop n) := by
  dsimp only
  obtain ⟨A₀,hN,Q,hQ,hKQ,hctrl⟩ := exists_actual_morse_inputs D H J K hK
  let A := refinedMorseInputs D A₀
  refine ⟨A₀,A,rfl,rfl,rfl,hN,?_,Q,hQ,hKQ,hctrl,?_⟩
  · exact fun n p => refinedMorseInputs_sphere_levels_regular D A₀ n p
  · exact exists_actual_countable_buffered_attachments A D.smooth D.sublevels _ _

end Poincare4D.RegularChartFamilyRefinement
