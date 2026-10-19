import LocalCommonCut
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.CommonEndCutProducer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

theorem exists_shared_height_bound (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ)
    (hε : 0 < ε)
    (hne : Nonempty (BottomAt (f₀ := f₀) (u := u) (v := v) c ⊕
      TopAt (f₁ := f₁) (u := u) (v := v) c)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      (∀ p : BottomAt (f₀ := f₀) (u := u) (v := v) c,
        δ < handleHeight (F.bottom.D p.val)/2) ∧
      (∀ p : TopAt (f₁ := f₁) (u := u) (v := v) c,
        δ < handleHeight (F.top.D p.val)/2) := by
  classical
  let := F.bottom.finite.fintype
  let := F.top.finite.fintype
  let A := BottomAt (f₀ := f₀) (u := u) (v := v) c ⊕
    TopAt (f₁ := f₁) (u := u) (v := v) c
  let h : A → ℝ := Sum.elim (fun p => handleHeight (F.bottom.D p.val)/2)
    (fun p => handleHeight (F.top.D p.val)/2)
  have hh : ∀ a, 0 < h a := by
    intro a
    rcases a with a | a <;> exact half_pos (handleHeight_pos _)
  let : Nonempty A := hne
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image (Set.univ : Set A) h (Set.toFinite _) Set.univ_nonempty
  refine ⟨min ε (h a)/2, half_pos (lt_min hε (hh a)), ?_, ?_, ?_⟩
  · exact (half_lt_self (lt_min hε (hh a))).trans_le (min_le_left _ _)
  · intro p
    exact ((half_lt_self (lt_min hε (hh a))).trans_le (min_le_right _ _)).trans_le
      (hmin (Sum.inl p) (Set.mem_univ _))
  · intro p
    exact ((half_lt_self (lt_min hε (hh a))).trans_le (min_le_right _ _)).trans_le
      (hmin (Sum.inr p) (Set.mem_univ _))

theorem common_end_cut_checkpoint (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    CommonEndCutCheckpoint F c := by
  intro ε hε hne
  obtain ⟨δ,hδ,hδε,hδB,hδT⟩ := exists_shared_height_bound F c ε hε hne
  have hchoiceB (p : BottomAt (f₀ := f₀) (u := u) (v := v) c) :=
    exists_cutData (F.bottom.D p.val) (F.bottom.e p.val) (F.bottom.positive p.val)
      ε δ hε hδ (hδB p)
  have hchoiceT (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :=
    exists_cutData (F.top.D p.val) (F.top.e p.val) (F.top.positive p.val)
      ε δ hε hδ (hδT p)
  choose dB hBE hBR hBe hBδ hBs using hchoiceB
  choose dT hTE hTR hTe hTδ hTs using hchoiceT
  refine ⟨δ,hδ,hδε,(fun p => parameters (dB p)),(fun p => parameters (dT p)),
    (fun p => isClosedEmbedding_parameters (dB p)),
    (fun p => isClosedEmbedding_parameters (dT p)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p
    refine ⟨origin (F.bottom.k p.val) (4-F.bottom.k p.val), ?_⟩
    simp only [Function.comp_apply, parameters_origin]
    change bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      ((origin (F.bottom.k p.val) (4-F.bottom.k p.val)).1, 0) = _
    rw [F.bottom.zero, closedHandle_origin, F.bottom.center]
  · intro p
    refine ⟨origin (F.top.k p.val) (4-F.top.k p.val), ?_⟩
    simp only [Function.comp_apply, parameters_origin]
    change topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      ((origin (F.top.k p.val) (4-F.top.k p.val)).1, 0) = _
    rw [F.top.zero, closedHandle_origin, F.top.center]
  · intro p q
    exact parameters_zero_time_iff (dB p) q
  · intro p q
    exact parameters_zero_time_iff (dT p) q
  · intro p q
    rw [F.bottom.value]
    have hd : (dB p).δ < ε := by rw [hBδ p]; exact hδε
    simpa only [p.property] using parameters_band (F.bottom.D p.val) (F.bottom.e p.val)
      (dB p) (hBE p) (hBR p) (hBe p) ε hd (hBs p) q
  · intro p q
    rw [F.top.value]
    have hd : (dT p).δ < ε := by rw [hTδ p]; exact hδε
    simpa only [p.property] using parameters_band (F.top.D p.val) (F.top.e p.val)
      (dT p) (hTE p) (hTR p) (hTe p) ε hd (hTs p) q
  · intro p q
    rw [F.bottom.value]
    simpa only [p.property, hBδ p] using parameters_lower_iff
      (F.bottom.D p.val) (F.bottom.e p.val) (dB p) (hBE p) (hBR p) (hBe p) q
  · intro p q
    rw [F.top.value]
    simpa only [p.property, hTδ p] using parameters_lower_iff
      (F.top.D p.val) (F.top.e p.val) (dT p) (hTE p) (hTR p) (hTe p) q

#print axioms exists_shared_height_bound
#print axioms common_end_cut_checkpoint
end Poincare4D.CommonEndCutProducer
