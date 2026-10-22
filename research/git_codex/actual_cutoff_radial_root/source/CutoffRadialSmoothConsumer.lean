import CutoffRadialSmooth

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

theorem original_smooth_expanded_consumer :
  ∀ (q : RoundingData D η) (b : ℝ) (hb : 0<b) (hq : Ratios q b)
    (p : ℝ×Neg), p∈parameterSet b →
    ∃ φ : ℝ×Neg → ℝ,
      ContDiffAt ℝ ∞ φ p ∧ φ p=jointRoot q b hb hq p ∧
      ∀ᶠ z in 𝓝 p, 0<φ z ∧
        (z∈parameterSet b → φ z=jointRoot q b hb hq z) ∧
        ∀ y : Pos, ‖y‖=1 →
          modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ z.1
            (radialPoint z.2 y (φ z))=0
 := by
  exact actualCutoffRadialSmoothTarget_holds


theorem jointRoot_positive (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    (p : ℝ×Neg) (hp : p∈parameterSet b) : 0<jointRoot q b hb hq p := by
  have h := radialRoot_spec q hb hq (sq_nonneg ‖p.2‖) hp.2 hp.1
  have hc := (cap_bounds q hb hq hp.2).1
  change 0<radialRoot q b hb hq p.1 (‖p.2‖^2)
  linarith [h.1.1]

theorem jointRoot_actual_model (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    (p : ℝ×Neg) (hp : p∈parameterSet b) (y : Pos) (hy : ‖y‖=1) :
    modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ p.1
      (radialPoint p.2 y (jointRoot q b hb hq p))=0 := by
  rw [actual_model_eq_scalar q p.1 p.2 y hy (jointRoot_positive q hb hq p hp).le]
  exact (radialRoot_spec q hb hq (sq_nonneg ‖p.2‖) hp.2 hp.1).2

theorem jointRoot_actual_norm_bound (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    (p : ℝ×Neg) (hp : p∈parameterSet b) (y : Pos) (hy : ‖y‖=1) :
    morseNorm 5 (radialPoint p.2 y (jointRoot q b hb hq p))^2 ≤ 2*b ∧ 2*b<q.R₁^2 := by
  have h := radialRoot_spec q hb hq (sq_nonneg ‖p.2‖) hp.2 hp.1
  constructor
  · rw [radialPoint_norm_sq p.2 y hy (jointRoot_positive q hb hq p hp).le]
    change ‖p.2‖^2+radialRoot q b hb hq p.1 (‖p.2‖^2)≤2*b
    linarith [h.1.2,hp.2]
  · have ho := outer_bound q hb hq
    linarith

end Poincare4D.ActualCutoffRadialRoot
