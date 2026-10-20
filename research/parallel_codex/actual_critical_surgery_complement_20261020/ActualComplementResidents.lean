import ActualComplementOpenRegions

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c ρ : ℝ}

/-- Genuine local nonvacuity for exactly the positive radius supplied by the
previous clearance producer. The point is constructed inside the ORIGINAL
attaching tube; no desired level point or complement resident is assumed. -/
theorem incomingActualRegion_nonempty (Dq : MorseChart 5 2 two_le_five c I f)
    (hρ : 0 ≤ ρ) (hρr : ρ < handleRadius Dq) : Nonempty (incomingActualRegion Dq ρ) := by
  let s := (ρ+handleRadius Dq)/2
  have hs : 0 < s := by dsimp [s];linarith [beltNormalRadius_pos Dq]
  have hρs : ρ < s := by dsimp [s];linarith
  have hsr : s < handleRadius Dq := by dsimp [s];linarith
  let v : EuclideanSpace ℝ (Fin 3) := s • EuclideanSpace.single 0 1
  have hv : ‖v‖ = s := by simp [v,norm_smul,abs_of_pos hs]
  let u : CellBoundary 2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  let w : AttachingTubeDomain Dq := (⟨v,hv ▸ hsr⟩,u)
  let x : AttachingLevel Dq := attachingTubeMap Dq w
  have hsource := attachingModelPoint_mem_source Dq w
  have hcoord : Dq.χ.symm x.val =
      attachingModelPoint two_le_five (attachingNormalScale Dq) v u := Dq.χ.left_inv hsource
  refine ⟨⟨x,?_⟩⟩
  rw [incomingActualRegion_eq]
  refine ⟨Dq.χ.map_source hsource,?_,?_⟩
  · rw [hcoord,attachingModelPoint_positive,hv]
    nlinarith
  · rw [hcoord,attachingModelPoint_norm_sq,attachingNormalScale_sq,hv]
    have hh := handleHeight_eq_radius_sq Dq
    have hL : chartComplementRadius Dq = 2*handleRadius Dq := by
      dsimp [chartComplementRadius,handleRadius]
      ring
    rw [hL]
    nlinarith [beltNormalRadius_pos Dq]

theorem outgoingActualRegion_nonempty (Dq : MorseChart 5 2 two_le_five c I f)
    (hρ : 0 ≤ ρ) (hρr : ρ < handleRadius Dq) : Nonempty (outgoingActualRegion Dq ρ) := by
  obtain ⟨x⟩ := incomingActualRegion_nonempty Dq hρ hρr
  exact ⟨actualMorseComplementHomeomorph Dq ρ x⟩

section OriginalJointFamily
open ProperCobordism ProperJointHandles NativeComparisonTransport OriginalSmoothSphereTubes
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : TopologicalSpace.Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem indexTwoChart_target_eq {k : ℕ} {hk : k ≤ 5}
    (D : MorseChart 5 k hk c fiveModel g) (h : k = 2) :
    (indexTwoChart D h).χ.target = D.χ.target := by
  subst k
  rfl

/-- Actual original-family interpretation: both ends of the SAME local
crossing lie in the native interior, supplied by original F chart geometry. -/
theorem jointComplement_native_interior
    (F : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x ∈ Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q = 2) (ρ : ℝ)
    (x : incomingActualRegion (indexTwoChart (F.interior.D q) hq) ρ) :
    nativeModel.IsInteriorPoint x.val.val ∧
      nativeModel.IsInteriorPoint
        (actualMorseComplementHomeomorph (indexTwoChart (F.interior.D q) hq) ρ x).val.val := by
  constructor
  · apply F.interior.interior q
    rw [←indexTwoChart_target_eq (F.interior.D q) hq]
    exact x.property.1
  · exact F.interior.interior q _
      ((indexTwoChart_target_eq (F.interior.D q) hq) ▸
        (actualMorseComplementHomeomorph (indexTwoChart (F.interior.D q) hq) ρ x).property.1)
end OriginalJointFamily

end Poincare4D.ActualCriticalSurgeryComplement
