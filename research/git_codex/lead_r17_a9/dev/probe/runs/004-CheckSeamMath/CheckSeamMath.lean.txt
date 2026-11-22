import Nov18SmoothStageClosed
import SBA5R4Assembly
import SmoothStageReduction
import SSRimRounding
import A9XGeometryResidues6
import A9XPositiveSeam4

noncomputable section
set_option autoImplicit false
open Poincare4D

#check @BoundaryPeriodicOutside.gamma
#check @BoundaryPeriodicOutside.gamma_core_re
#check @BoundaryPeriodicOutside.gamma_core_im
#check @A9X.outsideGamma_core_norm
#check @A9X.positivePinnedR32
#check @SmoothStageLead.unaryTree
#eval (SmoothStageLead.unaryTree.sign 0 (0 : Fin 1) (0 : Fin 1))
#eval (SmoothStageLead.unaryTree.sign 1 (0 : Fin 1) (0 : Fin 1))
#eval (SmoothStageLead.unaryTree.sign 2 (0 : Fin 1) (0 : Fin 1))

example : FiniteKinkPorts.outerRadius 1 = 3 := by
  norm_num [FiniteKinkPorts.outerRadius]

example (ℓ u : ℝ) (hu : u < 1) :
    let D := 2 * (1 - u) * GlobalSelfPlumbing.normalRadius
    let uζ := ℓ - ThreeStageSmoothAtlas.smoothGraph D ℓ
    let ℓ' := (ℓ + ThreeStageSmoothAtlas.smoothGraph D ℓ) / 2
    let τ' := (ℓ' - BoundaryPeriodicLocal.leftParameter true) /
      (BoundaryPeriodicLocal.rightParameter true - BoundaryPeriodicLocal.leftParameter true) / 2
    ThreeStageSmoothAtlas.collarReal true ((τ', ⟨uζ, 0⟩), D) =
      ((u * GlobalSelfPlumbing.normalRadius) • (Circle.exp ℓ : ℂ),
       (u * GlobalSelfPlumbing.normalRadius) • (Circle.exp ℓ : ℂ)) := by
  intro D uζ ℓ' τ'
  have hD : 0 < D := by
    dsimp [D, GlobalSelfPlumbing.normalRadius]
    linarith
  have hw : BoundaryPeriodicLocal.rightParameter true - BoundaryPeriodicLocal.leftParameter true ≠ 0 :=
    (sub_pos.mpr (A9X.generatorParameter_width true)).ne'
  have hline : AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter true)
      (BoundaryPeriodicLocal.rightParameter true) (2 * τ') = ℓ' := by
    rw [AffineMap.lineMap_apply_ring']
    dsimp [τ']
    field_simp [hw]
    ring
  have hsum : ℓ' + uζ / 2 = ℓ := by dsimp [ℓ', uζ]; ring
  have hsg : (ThreeStageSmoothAtlas.smoothGraph D ℓ - ℓ' + uζ / 2) / 2 = 0 := by
    dsimp [ℓ', uζ]; ring
  have hphi : (ThreeStageSmoothAtlas.smoothGraph D ℓ + ℓ' + 3 * uζ / 2) / 2 = ℓ := by
    dsimp [ℓ', uζ]; ring
  have hrad : ThreeStageSmoothAtlas.collarRadius1 D 0 = u * GlobalSelfPlumbing.normalRadius := by
    unfold ThreeStageSmoothAtlas.collarRadius1
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hD.le]
    dsimp [D, GlobalSelfPlumbing.normalRadius]; ring
  have hrad2 : ThreeStageSmoothAtlas.collarRadius2 D 0 = u * GlobalSelfPlumbing.normalRadius := by
    unfold ThreeStageSmoothAtlas.collarRadius2
    simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hD.le]
    dsimp [D, GlobalSelfPlumbing.normalRadius]; ring
  unfold ThreeStageSmoothAtlas.collarReal ThreeStageSmoothAtlas.collarBase ThreeStageSmoothAtlas.collarAngle
  simp only [ite_true, hline, hsum, hsg, hphi, BoundaryPeriodicLocal.epsilon,
    BoundaryPeriodicLocal.phaseConstant, mul_zero, add_zero, neg_neg, one_mul, hrad, hrad2]
