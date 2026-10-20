import UpperSurgeryAdjunction
import JointChartBallInterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUpperSurgeryAdjunction
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts ActualRadialExteriorPatch
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ActualCriticalClosedTubeSeam ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {ρ : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
  (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
  (hq : J.interior.k q=2)
  (hρ : 0<ρ) (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
  {F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
    (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
    (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ)}
  (Φ : ActualRadialExteriorFlow F)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The ENTIRE closed belt block is in the original native interior.
This follows from its proved containment in the SAME original rb ball. -/
theorem closedBeltBlockMap_nativeInterior
    (w : ClosedBeltBlock (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    nativeModel.IsInteriorPoint (closedBeltBlockMap hρ hρr w).val := by
  apply joint_closedChartBall_native_interior J q hq hρ hρr
  change (beltTubeMap (indexTwoChart (J.interior.D q) hq) (closedBeltBlockToTube hρ hρr w)).val∈_
  exact closedSeamBelt_subset_barrier hρ hρr _
    ⟨closedBeltBlockToTube hρ hρr w,w.1.property,rfl⟩

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem closedBeltBlockMap_avoids_ends
    (w : ClosedBeltBlock (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (closedBeltBlockMap hρ hρr w).val∉range (bottom (U:Set P)) ∧
      (closedBeltBlockMap hρ hρr w).val∉range (top (U:Set P)) := by
  have hb : (closedBeltBlockMap hρ hρr w).val∈
      closedChartBall (indexTwoChart (J.interior.D q) hq)
        (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ) := by
    change (beltTubeMap (indexTwoChart (J.interior.D q) hq) (closedBeltBlockToTube hρ hρr w)).val∈_
    exact closedSeamBelt_subset_barrier hρ hρr _
      ⟨closedBeltBlockToTube hρ hρr w,w.1.property,rfl⟩
  have hd := disjoint_left.mp (joint_closedChartBall_disjoint_ends J q hq hρ hρr)
  exact ⟨fun he=>hd hb (Or.inl he),fun he=>hd hb (Or.inr he)⟩

/-- Exact trace on ANY original ambient subset, retaining the entire
closed-complement and whole-block contributions. -/
theorem upperSurgeryHomeomorph_trace (Q : Set (CappedCylinder (U:Set P)))
    (z : surgeryAdjunction hρ hρr) :
    (upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ z).val∈Q ↔
      (∃x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ),
        (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈Q ∧ z=incomingCopy hρ hρr x) ∨
      (∃w : ClosedBeltBlock (indexTwoChart (J.interior.D q) hq) (ρ:=ρ),
        (closedBeltBlockMap hρ hρr w).val∈Q ∧ z=beltBlockCopy hρ hρr w) := by
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := Quot.exists_rep z
    rcases a with w|x
    · exact Or.inr ⟨w,hz,rfl⟩
    · change (upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ (incomingCopy hρ hρr x)).val∈Q at hz
      rw [upperSurgeryHomeomorph_incoming D₀ J q hq hρ hρr Φ] at hz
      exact Or.inl ⟨x,hz,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨w,hw,rfl⟩)
    · rw [upperSurgeryHomeomorph_incoming D₀ J q hq hρ hρr Φ]
      exact hx
    · exact hw

/-- Both literal physical ends are exactly the original incoming end
copies. The whole closed block contributes no physical-end points, by
the original-J native-interior theorem, rather than an exclusion input. -/
theorem upperSurgeryHomeomorph_ends (z : surgeryAdjunction hρ hρr) :
    ((upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ z).val∈range (bottom (U:Set P)) ↔
      ∃x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ),
        x.val.val∈range (bottom (U:Set P)) ∧ z=incomingCopy hρ hρr x) ∧
    ((upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ z).val∈range (top (U:Set P)) ↔
      ∃x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ),
        x.val.val∈range (top (U:Set P)) ∧ z=incomingCopy hρ hρr x) := by
  constructor
  · constructor
    · intro hz
      rcases (upperSurgeryHomeomorph_trace D₀ J q hq hρ hρr Φ _ z).mp hz with
        ⟨x,hx,he⟩|⟨w,hw,_⟩
      · exact ⟨x,(closedSeamHomeomorph_ends D₀ J q hq hρ hρr Φ x).1.mp hx,he⟩
      · exact False.elim ((closedBeltBlockMap_avoids_ends J q hq hρ hρr w).1 hw)
    · rintro ⟨x,hx,he⟩
      apply (upperSurgeryHomeomorph_trace D₀ J q hq hρ hρr Φ _ z).mpr
      exact Or.inl ⟨x,(closedSeamHomeomorph_ends D₀ J q hq hρ hρr Φ x).1.mpr hx,he⟩
  · constructor
    · intro hz
      rcases (upperSurgeryHomeomorph_trace D₀ J q hq hρ hρr Φ _ z).mp hz with
        ⟨x,hx,he⟩|⟨w,hw,_⟩
      · exact ⟨x,(closedSeamHomeomorph_ends D₀ J q hq hρ hρr Φ x).2.mp hx,he⟩
      · exact False.elim ((closedBeltBlockMap_avoids_ends J q hq hρ hρr w).2 hw)
    · rintro ⟨x,hx,he⟩
      apply (upperSurgeryHomeomorph_trace D₀ J q hq hρ hρr Φ _ z).mpr
      exact Or.inl ⟨x,(closedSeamHomeomorph_ends D₀ J q hq hρ hρr Φ x).2.mpr hx,he⟩

theorem upperSurgeryHomeomorph_symm_ends
    (y : FullLevel U g (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)) :
    ((∃x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ),
      x.val.val∈range (bottom (U:Set P)) ∧
        (upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ).symm y=incomingCopy hρ hρr x) ↔
      y.val∈range (bottom (U:Set P))) ∧
    ((∃x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ),
      x.val.val∈range (top (U:Set P)) ∧
        (upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ).symm y=incomingCopy hρ hρr x) ↔
      y.val∈range (top (U:Set P))) := by
  have he := upperSurgeryHomeomorph_ends D₀ J q hq hρ hρr Φ
    ((upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ).symm y)
  rw [Homeomorph.apply_symm_apply] at he
  exact ⟨he.1.symm,he.2.symm⟩

end Poincare4D.ActualUpperSurgeryAdjunction
