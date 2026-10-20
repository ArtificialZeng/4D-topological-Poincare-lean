import ActualReverseProtectedCrossing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalComplementInverse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport ActualSmoothMorseNormalProducts
open ActualCriticalSafeSlab ActualRadialExteriorPatch CountableMorseSupplier ActualCriticalBarrierFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c ρ : ℝ}

/-- A literal ORIGINAL ambient level complement of the SAME original closed
rb chart ball, with its inherited topology. No smooth level atlas is invented. -/
def originalLevelComplement (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    (ρ d:ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | g x=d ∧ x∉closedChartBall Dq (barrierRadius Dq ρ)}

variable {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F) (D₀ : OriginalMorseData U g f₀ f₁)
  (hρ:0<ρ) (hρr:ρ<handleRadius Dq)

/-- The actual complete flow at the positive and negative ORIGINAL asymmetric duration gives
true inverse homeomorphisms of the two ORIGINAL ambient level complements.
Backward safety and height are proved, never assumed. This claims topology,
not a canonical smooth level diffeomorphism or attachment compatibility. -/
def protectedComplementHomeomorph :
    originalLevelComplement Dq ρ (c-handleHeight Dq) ≃ₜ
      originalLevelComplement Dq ρ (c+handleHeight Dq/2) := by
  let T : ℝ := (c+handleHeight Dq/2)-(c-handleHeight Dq)
  have hT : 0≤T := by dsimp [T];linarith [attachingHeight_pos Dq]
  let f : originalLevelComplement Dq ρ (c-handleHeight Dq) →
      originalLevelComplement Dq ρ (c+handleHeight Dq/2) := fun x => by
    refine ⟨Φ.flow x.val T,?_,?_⟩
    · have heq := flow_original_height_eq Φ D₀ hρ hρr x.val x.property.1 x.property.2 ⟨hT,le_rfl⟩
      rw [x.property.1] at heq
      dsimp [T] at heq
      linarith
    · exact flow_avoids_closed_barrier Φ D₀ hρ hρr x.val x.property.1 x.property.2 ⟨hT,le_rfl⟩
  let b : originalLevelComplement Dq ρ (c+handleHeight Dq/2) →
      originalLevelComplement Dq ρ (c-handleHeight Dq) := fun x => by
    refine ⟨Φ.flow x.val (-T),?_,?_⟩
    · exact reverse_flow_reaches_original_incoming Φ D₀ hρ hρr x.val x.property.1 x.property.2
    · exact reverse_flow_avoids_closed_barrier Φ D₀ hρ hρr x.val x.property.1 x.property.2
        ⟨le_rfl,neg_nonpos.mpr hT⟩
  have hf : Continuous f :=
    (Φ.smooth.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have hb : Continuous b :=
    (Φ.smooth.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have hleft : Function.LeftInverse b f := by
    intro x
    apply Subtype.ext
    change Φ.flow (Φ.flow x.val T) (-T)=x.val
    simpa only [neg_add_cancel,Φ.initial] using (Φ.add x.val T (-T)).symm
  have hright : Function.RightInverse b f := by
    intro x
    apply Subtype.ext
    change Φ.flow (Φ.flow x.val (-T)) T=x.val
    simpa only [add_neg_cancel,Φ.initial] using (Φ.add x.val (-T) T).symm
  exact { toFun := f
          invFun := b
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hf
          continuous_invFun := hb }

@[simp] theorem protectedComplementHomeomorph_apply_val
    (x:originalLevelComplement Dq ρ (c-handleHeight Dq)) :
    (protectedComplementHomeomorph Φ D₀ hρ hρr x).val=
      Φ.flow x.val ((c+handleHeight Dq/2)-(c-handleHeight Dq)) := rfl

@[simp] theorem protectedComplementHomeomorph_symm_apply_val
    (x:originalLevelComplement Dq ρ (c+handleHeight Dq/2)) :
    ((protectedComplementHomeomorph Φ D₀ hρ hρr).symm x).val=
      Φ.flow x.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) := rfl

/-- Both literal original physical-end SETS are preserved, with actual
ambient evaluation. No pointwise fixation of the ends is asserted. -/
theorem protectedComplementHomeomorph_ends
    (x:originalLevelComplement Dq ρ (c-handleHeight Dq)) :
    ((protectedComplementHomeomorph Φ D₀ hρ hρr x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((protectedComplementHomeomorph Φ D₀ hρ hρr x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  Φ.ends x.val ((c+handleHeight Dq/2)-(c-handleHeight Dq))

theorem protectedComplementHomeomorph_symm_ends
    (x:originalLevelComplement Dq ρ (c+handleHeight Dq/2)) :
    (((protectedComplementHomeomorph Φ D₀ hρ hρr).symm x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    (((protectedComplementHomeomorph Φ D₀ hρ hρr).symm x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  Φ.ends x.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq)))

end Poincare4D.ActualCriticalComplementInverse
