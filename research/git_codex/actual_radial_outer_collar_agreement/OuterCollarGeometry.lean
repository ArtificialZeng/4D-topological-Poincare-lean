import ActualBoundaryTrackAgreement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialOuterCollarAgreement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ActualCriticalSafeSlab ActualRadialExteriorPatch ActualSmoothMorseNormalProducts
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}

/-- The genuine exterior open collar in the SAME original chart, strictly
outside rb and strictly inside the outer matching radius. -/
def outerMatchingCollar (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  Dq.χ '' {y | barrierRadius Dq ρ < morseNorm 5 y ∧
    morseNorm 5 y < outerShellRadius Dq ρ}

theorem isOpen_outerMatchingCollar (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    IsOpen (outerMatchingCollar Dq ρ) := by
  have hcont : Continuous (morseNorm 5) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact (Dq.χ.isOpen_image_iff_of_subset_source
    (fun y hy => Dq.closedBall_subset_source y
      (hy.2.le.trans (outerShellRadius_lt_chartRadii Dq hρ hρr).1.le))).mpr
    ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const))

theorem outerMatchingCollar_norm_bounds (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : CappedCylinder (U:Set P)) (hx : x∈outerMatchingCollar Dq ρ) :
    barrierRadius Dq ρ < morseNorm 5 (Dq.χ.symm x) ∧
      morseNorm 5 (Dq.χ.symm x) < outerShellRadius Dq ρ := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [Dq.χ.left_inv (Dq.closedBall_subset_source y
    (hy.2.le.trans (outerShellRadius_lt_chartRadii Dq hρ hρr).1.le))]
  exact hy

/-- On the literal incoming level, the open exterior collar is in the
same-chart complement with genuine cutoff rho/2. -/
theorem outerCollarIncoming_mem_complement
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (x : AttachingLevel Dq)
    (hx : x.val∈outerMatchingCollar Dq ρ) :
    x∈incomingActualRegion Dq (ρ/2) := by
  obtain ⟨y,hy,hyx⟩ := hx
  have hr := (outerShellRadius_lt_chartRadii Dq hρ hρr).1
  have hs : y∈Dq.χ.source := Dq.closedBall_subset_source y (hy.2.le.trans hr.le)
  have hi : Dq.χ.symm x.val=y := by rw [←hyx,Dq.χ.left_inv hs]
  have hf := Dq.normalForm_on y (hy.2.le.trans hr.le)
  rw [morseNormalForm_split,hyx,x.property] at hf
  have hn := morseNorm_sq_eq_negPart_add_posPart two_le_five y
  have ho := shellRadii_order Dq hρ hρr
  have hlow : (barrierRadius Dq ρ)^2 < morseNorm 5 y^2 := by
    nlinarith [hy.1,barrierRadius_pos Dq ρ,show 0≤morseNorm 5 y from norm_nonneg _]
  have hhigh : morseNorm 5 y^2 < (chartComplementRadius Dq)^2 := by
    nlinarith [hy.2,ho.2.2.2,outerShellRadius_pos Dq ρ,chartComplementRadius_pos Dq,
      show 0≤morseNorm 5 y from norm_nonneg _]
  refine ⟨?_,?_⟩
  · rw [←hyx]
    exact Dq.χ.map_source hs
  · change splitCoordinates two_le_five (Dq.χ.symm x.val)∈incomingSet _ _ _
    rw [hi]
    refine ⟨?_,?_,?_⟩
    · change ‖negPart two_le_five y‖^2=2*handleHeight Dq+‖posPart two_le_five y‖^2
      linarith
    · change (ρ/2)^2<‖posPart two_le_five y‖^2
      nlinarith [sq_pos_of_pos hρ,barrierRadius_sq Dq ρ]
    · change ‖negPart two_le_five y‖^2+‖posPart two_le_five y‖^2<(chartComplementRadius Dq)^2
      linarith

/-- The incoming trace is a literal preimage under the level inclusion. -/
def incomingOuterCollar (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (AttachingLevel Dq) := Subtype.val ⁻¹' outerMatchingCollar Dq ρ

/-- The outgoing trace uses the original asymmetric upper level. -/
def outgoingOuterCollar (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (BeltLevel Dq) := Subtype.val ⁻¹' outerMatchingCollar Dq ρ

theorem isOpen_incomingOuterCollar (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    IsOpen (incomingOuterCollar Dq ρ) :=
  (isOpen_outerMatchingCollar hρ hρr).preimage continuous_subtype_val

theorem isOpen_outgoingOuterCollar (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    IsOpen (outgoingOuterCollar Dq ρ) :=
  (isOpen_outerMatchingCollar hρ hρr).preimage continuous_subtype_val

/-- A constructed point in the original attaching tube has positive split
norm squared 5*rho²/8, hence total norm squared 2*h+5*rho²/4, strictly
between the barrier and outer radii. Openness alone is not used as existence. -/
theorem incomingOuterCollar_nonempty (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    (incomingOuterCollar Dq ρ).Nonempty := by
  let s : ℝ := Real.sqrt (5*ρ^2/8)
  have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s^2=5*ρ^2/8 := Real.sq_sqrt (by positivity)
  have hsr : s<handleRadius Dq := by
    have hsρ : s<ρ := by nlinarith [sq_pos_of_pos hρ]
    exact hsρ.trans hρr
  let v : EuclideanSpace ℝ (Fin 3) := s • EuclideanSpace.single 0 1
  have hv : ‖v‖=s := by simp [v,norm_smul,abs_of_pos hs]
  let u : CellBoundary 2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  let w : AttachingTubeDomain Dq := (⟨v,hv ▸ hsr⟩,u)
  let y := attachingModelPoint two_le_five (attachingNormalScale Dq) v u
  have hn : morseNorm 5 y^2=2*handleHeight Dq+5*ρ^2/4 := by
    rw [attachingModelPoint_norm_sq,attachingNormalScale_sq,hv,hs2]
    ring
  have hlo : barrierRadius Dq ρ<morseNorm 5 y := by
    nlinarith [barrierRadius_sq Dq ρ,barrierRadius_pos Dq ρ,
      show 0≤morseNorm 5 y from norm_nonneg _,sq_pos_of_pos hρ]
  have hup : morseNorm 5 y<outerShellRadius Dq ρ := by
    nlinarith [outerShellRadius_sq Dq ρ,outerShellRadius_pos Dq ρ,
      show 0≤morseNorm 5 y from norm_nonneg _,sq_pos_of_pos hρ]
  exact ⟨attachingTubeMap Dq w,y,⟨hlo,hup⟩,rfl⟩

theorem outerMatchingCollar_nonempty (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    (outerMatchingCollar Dq ρ).Nonempty := by
  obtain ⟨x,hx⟩ := incomingOuterCollar_nonempty hρ hρr
  exact ⟨x.val,hx⟩

end Poincare4D.ActualRadialOuterCollarAgreement
