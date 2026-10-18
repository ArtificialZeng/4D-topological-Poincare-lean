import CappedComparisonEnds

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseHandleAttachment

/-- The modification lies in the ORIGINAL complete closed handle, not merely
in its possibly larger chart target. Thus original closed-handle separation
really does control simultaneous modifications. -/
theorem roundingRegion_inside_original_handle
    {m k : ℕ} {hk : k≤m+1} {c a : ℝ} {H X : Type}
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {g : X→ℝ}
    (D : MorseChart (m+1) k hk c I g) (q : RoundingData (roundingChart D) a) :
    roundingRegion (roundingChart D) q ⊆ range (closedHandle D) := by
  rintro x ⟨y,hy,rfl⟩
  have hp := lt_min D.radius_pos D.smoothRadius_pos
  have hε : 0<handleHeight D := by unfold handleHeight; positivity
  have hr : 0<handleRadius D := by unfold handleRadius; positivity
  have hbound : morseNorm (m+1) y ≤ min D.R D.smoothRadius / 8 :=
    hy.trans (q.R₁_R₂.le.trans q.R₂_le)
  have hnonneg : 0≤morseNorm (m+1) y := norm_nonneg _
  have hsq : (morseNorm (m+1) y)^2 ≤ (min D.R D.smoothRadius / 8)^2 := by
    exact sq_le_sq₀ hnonneg (by positivity) |>.mpr hbound
  have hsplit := morseNorm_sq_eq_negPart_add_posPart hk y
  have hm : y∈modelHandle hk (handleHeight D) (handleRadius D) := by
    constructor
    · dsimp [handleRadius]
      nlinarith [sq_nonneg ‖negPart hk y‖,sq_nonneg (min D.R D.smoothRadius)]
    · dsimp [handleHeight]
      nlinarith [sq_nonneg ‖posPart hk y‖,sq_nonneg (min D.R D.smoothRadius)]
  rw [←modelHandleMap_range hk (handleHeight D) (handleRadius D) hε hr] at hm
  obtain ⟨d,hd⟩ := hm
  exact ⟨d,congrArg D.χ hd⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Simultaneous pairwise separation of the WHOLE compact rounding regions,
for any of the constructed scale choices, including equal critical values. -/
theorem joint_rounding_regions_disjoint
    {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {u v a : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (F : JointFamily U g f₀ f₁ u v N)
    (q : (p : {x | g x∈Icc u v ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}) →
      RoundingData (roundingChart (F.interior.D p)) a) :
    Pairwise (fun p p' => Disjoint (roundingRegion (roundingChart (F.interior.D p)) (q p))
      (roundingRegion (roundingChart (F.interior.D p')) (q p'))) := by
  intro p p' hne
  exact (F.interior.separated hne).mono
    (roundingRegion_inside_original_handle _ _) (roundingRegion_inside_original_handle _ _)

/-- The actual simultaneous modification region is compact, by the original
finite critical set, not an assumed locally finite family. -/
theorem joint_rounding_regions_compact
    {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {u v a : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (F : JointFamily U g f₀ f₁ u v N)
    (q : (p : {x | g x∈Icc u v ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}) →
      RoundingData (roundingChart (F.interior.D p)) a) :
    IsCompact (⋃p,roundingRegion (roundingChart (F.interior.D p)) (q p)) := by
  let := F.interior.finite.fintype
  exact isCompact_iUnion (fun p=>isCompact_roundingRegion _ (q p))

/-- Both complete old end-box families and the two entire original ends
are disjoint from the whole simultaneous interior modification region. -/
theorem joint_rounding_regions_avoid_ends
    {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {u v a : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (F : JointFamily U g f₀ f₁ u v N)
    (q : (p : {x | g x∈Icc u v ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}) →
      RoundingData (roundingChart (F.interior.D p)) a) :
    Disjoint (⋃p,roundingRegion (roundingChart (F.interior.D p)) (q p)) (protectedEnds U F) := by
  rw [disjoint_iUnion_left]
  intro p
  exact (interior_chart_avoids_ends U F p).mono_left (roundingRegion_subset_target _ (q p))

end Poincare4D.NativeCriticalAttachment
