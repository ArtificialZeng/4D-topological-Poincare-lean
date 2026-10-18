import ClosedHandleRealization
import ActualMorseHandleCharts

/-! Actual closed handles for every adjacent pair of the SAME common regular
levels. The capped manifold keeps its native boundary charts. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseHandleAttachment
open DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleCharts

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

/-- The whole native critical set of each closed layer band is realized by
complete closed handles. Every handle, core, and attaching face uses the
literal maps in `ClosedHandleRealization`; different handle images are disjoint.
This does not assert a whole-sublevel attachment or a global gradient flow. -/
def HasSlabHandles (f : ProperCobordism.CappedCylinder (U:Set P) → ℝ) (ℓ : ℕ → ℝ) : Prop :=
  ∀j : ℕ,
    let A := {p | f p∈Icc (ℓ j) (ℓ (j+1)) ∧
      IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p}
    A.Finite ∧ ∃(k : A→ℕ) (hk : ∀p,k p≤5)
      (D : (p:A)→MorseChart 5 (k p) (hk p) (f p.val) fiveModel f),
      (∀p,(D p).p=p.val ∧ IsClosedEmbedding (closedHandle (D p)) ∧
        (∀q,ℓ j<f (closedHandle (D p) q) ∧ f (closedHandle (D p) q)<ℓ (j+1))) ∧
      Pairwise (fun p q:A=>Disjoint (range (closedHandle (D p))) (range (closedHandle (D q))))

/-- The smooth proper Morse function already obtained on the actual W supplies
all the handle data on its genuine common-regular slabs, without boundaryless W
or any pre-existing handle certificate. -/
theorem hasSlabHandles_of_morse {f : ProperCobordism.CappedCylinder (U:Set P) → ℝ}
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f)
    (hnd : ∀p,IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p →
      IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p)
    (hsub : ∀a : ℝ,IsCompact {p | f p≤a})
    (N : Set (ProperCobordism.CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hbN : ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary _⊆N)
    (hNC : ∀p∈N,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p)
    (ℓ : ℕ → ℝ)
    (hregular : ∀j p,f p=ℓ j →
      ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p) :
    HasSlabHandles U f ℓ := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let X := ProperCobordism.CappedCylinder (U:Set P)
  let : IsManifold I ∞ X := CappedBoundary.isManifold_capped U
  let : IsManifold fiveModel ∞ X := by
    change IsManifold (I.transContinuousLinearEquiv fiveCoordinates) ∞ X
    infer_instance
  let d : X ≃ₘ^∞⟮I,fiveModel⟯ X :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I X fiveCoordinates
  have hInt (p:X) : I.IsInteriorPoint p ↔ fiveModel.IsInteriorPoint p :=
    (d.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)
  have hci (p:X) (hp:IsCriticalPointAt I f p) : I.IsInteriorPoint p := by
    by_contra hn
    exact hNC p (hbN ((I.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn)) hp
  have hf5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ f :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) fiveCoordinates).mpr hf
  have hcharts := hasSeparatedHandleCharts_of_morse U hf hnd N hN hbN hNC
  intro j
  let A : Set X := {p | f p∈Icc (ℓ j) (ℓ (j+1)) ∧ IsCriticalPointAt I f p}
  have hfin : A.Finite :=
    ((hcharts {p | f p≤ℓ (j+1)} (hsub _)).1).subset (fun p hp=>⟨hp.1.2,hp.2⟩)
  refine ⟨hfin,?_⟩
  exact exists_finite_handles_in_band hf5 A hfin
    (fun p hp=>(hInt p).mp (hci p hp.2))
    (fun p hp=>(isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I fiveCoordinates hf (hci p hp.2)).mpr (hnd p hp.2))
    (ℓ j) (ℓ (j+1)) (fun p hp=>
      ⟨lt_of_le_of_ne hp.1.1 (fun he=>hregular j p he.symm hp.2),
        lt_of_le_of_ne hp.1.2 (fun he=>hregular (j+1) p he hp.2)⟩)
end Poincare4D.ProperMorseHandleAttachment
