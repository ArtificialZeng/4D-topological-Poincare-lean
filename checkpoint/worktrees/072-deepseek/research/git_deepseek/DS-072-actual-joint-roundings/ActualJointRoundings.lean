import ActualJointRoundingContract

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointRoundingContract

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open ProperMorseHandleCharts
open NativeCriticalAttachment CommonEndCutProducer HCCommonEndCutContract AllStrataCommonCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- The heterogeneous original family over the actual critical fiber. -/
@[reducible] def jointN (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℕ
  | .inl _ => 5
  | .inr _ => 4

@[reducible] def jointK (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℕ
  | .inl p => F.interior.k p.val
  | .inr (.inl p) => F.bottom.k p.val
  | .inr (.inr p) => F.top.k p.val

@[reducible] def jointK_le (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, jointK F c i ≤ jointN F c i
  | .inl p => F.interior.hk p.val
  | .inr (.inl p) => F.bottom.hk p.val
  | .inr (.inr p) => F.top.hk p.val

@[reducible] def jointC (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℝ
  | .inl p => g p.val.val
  | .inr (.inl p) => f₀ p.val.val
  | .inr (.inr p) => f₁ p.val.val

@[reducible] def jointH (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → Type
  | .inl _ => ModelProd Euclidean4 (EuclideanHalfSpace 1)
  | .inr _ => Euclidean4

@[reducible] def jointX (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → Type
  | .inl _ => CappedCylinder (U : Set P)
  | .inr (.inl _) => P
  | .inr (.inr _) => U

@[instance_reducible] def jointHtop (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, TopologicalSpace (jointH F c i)
  | .inl _ => inferInstance
  | .inr _ => inferInstance

@[instance_reducible] def jointXtop (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, TopologicalSpace (jointX F c i)
  | .inl _ => inferInstance
  | .inr (.inl _) => inferInstance
  | .inr (.inr _) => inferInstance

attribute [instance] jointHtop jointXtop

@[instance_reducible] def jointChtop (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, ChartedSpace (jointH F c i) (jointX F c i)
  | .inl _ => inferInstance
  | .inr (.inl _) => inferInstance
  | .inr (.inr _) => inferInstance

attribute [instance] jointChtop

@[reducible] def jointI (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, ModelWithCorners ℝ (MorseModel (jointN F c i)) (jointH F c i) :=
  fun i => by
    haveI : TopologicalSpace (jointH F c i) := jointHtop F c i
    match i with
    | .inl _ => exact fiveModel
    | .inr _ => exact fourModel

@[reducible] def jointg (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, jointX F c i → ℝ
  | .inl _ => g
  | .inr (.inl _) => f₀
  | .inr (.inr _) => f₁

@[reducible] def jointD (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, MorseChart (jointN F c i) (jointK F c i) (jointK_le F c i)
      (jointC F c i) (jointI F c i) (jointg F c i) :=
  fun i => by
    match i with
    | .inl p => exact F.interior.D p.val
    | .inr (.inl p) => exact F.bottom.D p.val
    | .inr (.inr p) => exact F.top.D p.val

@[reducible] def jointExt (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → unitInterval
  | .inl _ => 1
  | .inr (.inl p) => F.bottom.e p.val
  | .inr (.inr p) => F.top.e p.val

@[reducible] def jointE (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℝ :=
  fun i => (jointExt F c i : ℝ)

theorem jointE_pos (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, 0 < jointE F c i := by
  intro i
  match i with
  | .inl _ => norm_num [jointE, jointExt]
  | .inr (.inl p) => exact F.bottom.positive p.val
  | .inr (.inr p) => exact F.top.positive p.val

theorem oldRadius_joint (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, oldRadius F c i = handleRadius (jointD F c i) := by
  intro i
  match i with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem oldHeight_joint (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, oldHeight F c i = handleHeight (jointD F c i) := by
  intro i
  match i with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem jointExt_oldExtent (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    ∀ i, (jointExt F c i : ℝ) = (oldExtent F c i : ℝ) := by
  intro i
  match i with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

/-- The three original strata share one rounding scale and one physical cut. -/
theorem joint_roundings_input :
    @JointRoundingsInput P _ _ U g f₀ f₁ u v N := by
  intro F c η hη
  classical
  haveI hfin : Fintype (Index F c) := indexFintype F c
  obtain ⟨Dr, hsame, b, hbpos, hble, q, hq⟩ :=
    Poincare4D.ActualEndRoundingScalesContract.physical_uniform_rounding_input
      (jointD F c) (jointE F c) (jointE_pos F c) η hη
  have hδpos : 0 < b / 4 := by linarith
  have hδsmall : b / 4 < η := by linarith
  have hcutδ : ∀ i, b / 4 < handleHeight (jointD F c i) / 2 := fun i => by
    have h := (hq i).2.2.2.2.2.2.2
    rw [← (hq i).1]
    exact h
  have hclear : ∀ i, 0 < min η ((q i).R₀ ^ 2 / 64) := fun i => by
    refine lt_min hη ?_
    have hbig := (q i).big
    have hr := (q i).r_pos
    have h2 : 0 < (q i).r ^ 2 := by positivity
    nlinarith [hbig, h2, (q i).ε_pos, (q i).δ_pos]
  choose dc hE hR he hd hbound using fun i =>
    exists_cutData (jointD F c i) (jointExt F c i) (jointE_pos F c i)
      (min η ((q i).R₀ ^ 2 / 64)) (b / 4) (hclear i) hδpos (hcutδ i)
  let cut : CutFamily F c η :=
    { δ := b / 4
      δ_pos := hδpos
      δ_small := hδsmall
      d := dc
      E_eq := fun i => (hE i).trans (oldHeight_joint F c i).symm
      R_eq := fun i => (hR i).trans (oldRadius_joint F c i).symm
      e_eq := fun i => (he i).trans (jointExt_oldExtent F c i)
      δ_eq := fun i => hd i
      band_bound := fun i => (hbound i).trans_le (min_le_left _ _) }
  refine ⟨{
    b := b
    positive := hbpos
    small := hble
    DI := fun p => Dr (.inl p)
    DB := fun p => Dr (.inr (.inl p))
    DT := fun p => Dr (.inr (.inr p))
    sameI := fun p => hsame (.inl p)
    sameB := fun p => hsame (.inr (.inl p))
    sameT := fun p => hsame (.inr (.inr p))
    qI := fun p => q (.inl p)
    qB := fun p => q (.inr (.inl p))
    qT := fun p => q (.inr (.inr p))
    ratiosI := fun p => ⟨(hq (.inl p)).1, (hq (.inl p)).2.1, (hq (.inl p)).2.2.1,
      (hq (.inl p)).2.2.2.1, (hq (.inl p)).2.2.2.2.1⟩
    ratiosB := fun p => ⟨(hq (.inr (.inl p))).1, (hq (.inr (.inl p))).2.1,
      (hq (.inr (.inl p))).2.2.1, (hq (.inr (.inl p))).2.2.2.1,
      (hq (.inr (.inl p))).2.2.2.2.1⟩
    ratiosT := fun p => ⟨(hq (.inr (.inr p))).1, (hq (.inr (.inr p))).2.1,
      (hq (.inr (.inr p))).2.2.1, (hq (.inr (.inr p))).2.2.2.1,
      (hq (.inr (.inr p))).2.2.2.2.1⟩
    boundI := fun p => ⟨(hq (.inl p)).2.2.2.2.2.1, (hq (.inl p)).2.2.2.2.2.2.2⟩
    boundB := fun p => ⟨(hq (.inr (.inl p))).2.2.2.2.2.1,
      (hq (.inr (.inl p))).2.2.2.2.2.2.1, (hq (.inr (.inl p))).2.2.2.2.2.2.2⟩
    boundT := fun p => ⟨(hq (.inr (.inr p))).2.2.2.2.2.1,
      (hq (.inr (.inr p))).2.2.2.2.2.2.1, (hq (.inr (.inr p))).2.2.2.2.2.2.2⟩
    cut := cut
    cut_eq := rfl
    energyI := fun p => hbound (.inl p)
    energyB := fun p => hbound (.inr (.inl p))
    energyT := fun p => hbound (.inr (.inr p)) }⟩

end Poincare4D.ActualJointRoundingContract

#print axioms Poincare4D.ActualJointRoundingContract.joint_roundings_input
