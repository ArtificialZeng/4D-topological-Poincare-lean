import B2SNativeBornRegularCylinder
import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

variable {F : NativeBirthField B O}

def bornCylinderOpenDomain (δ : ℝ) : Opens (ℝ × Circle) :=
  ⟨Ioo (-δ) δ ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩

omit [T2Space P] in
/-- The open product has the library's smooth-embedding structure in the native model. -/
theorem NativeBornRegularCylinder.open_smoothEmbedding {ε : ℝ}
    (C : NativeBornRegularCylinder F ε) :
    IsSmoothEmbedding IC nativeModel ∞
      (fun q : bornCylinderOpenDomain C.δ => bornCylinder F ε q.val) := by
  let A : Opens (ℝ × Circle) := bornCylinderOpenDomain C.δ
  have hsub : (A : Set (ℝ × Circle)) ⊆ bornCylinderDomain C.δ := fun _ h =>
    ⟨Ioo_subset_Icc_self h.1,h.2⟩
  let g : bornCylinderDomain C.δ → W U := fun q => bornCylinder F ε q.val
  let incl : A → bornCylinderDomain C.δ := Set.inclusion hsub
  let f : A → W U := g ∘ incl
  have hval : ContMDiff IC IC ∞ (Subtype.val : A → ℝ × Circle) := contMDiff_subtype_val (I := IC) (U := A)
  have hf : ContMDiff IC nativeModel ∞ f := by
    intro q
    have h := C.window q.val.1 (hsub q.property).1
    exact (bornCylinder_smoothAt F ε q.val h.1 h.2.1).comp q (hval q)
  have hg : IsEmbedding g := C.embeds
  have hIncl : IsEmbedding incl := IsEmbedding.inclusion hsub
  have hE : IsEmbedding f := hg.comp hIncl
  have hRank (q : A) : Injective (mfderiv IC nativeModel f q) := by
    have h := C.window q.val.1 (hsub q.property).1
    have hins := (Manifold.IsImmersion.of_opens (I := IC) (n := ∞) A).mfderiv_injective (by simp) q
    change Injective (mfderiv IC nativeModel ((bornCylinder F ε) ∘
      (Subtype.val : A → ℝ × Circle)) q)
    rw [mfderiv_comp q ((bornCylinder_smoothAt F ε q.val h.1 h.2.1).mdifferentiableAt (by simp))
      ((hval q).mdifferentiableAt (by simp))]
    exact (C.rank q.val (hsub q.property)).comp hins
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior_GSF
    (I := IC) (J := nativeModel) (n := ∞) (f := f) (by simp) hf hE hRank (fun q => C.physical_interior q.val (hsub q.property))

end Poincare4D.B2S
