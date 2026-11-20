import A9XRepairContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def compressionSidePoint (u : S1) (t : unitInterval) : CylinderSphere :=
  ⟨(rim u,t),Or.inl (mem_sphere_zero_iff_norm.mp u.property)⟩

def sideModel (β : S1) (q : ℝ × ℝ) : FourSpace :=
  ((Circle.exp q.1 : ℂ),(compressionPhase β q.2 : ℂ))

/-- The preserved side has a smooth rank-two read through the same
relative inward strip used at the two rims. -/
theorem sideModel_regular (β : S1) (p : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (sideModel β) p ∧
      Function.Injective (fderiv ℝ (sideModel β) p) := by
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let g (q : ℝ × ℝ) := D q + (0,(7 / 8 : ℝ))
  let L : FourSpace →L[ℝ] FourSpace :=
    ((8 / 7 : ℝ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have he : sideModel β = L ∘ foldWindowRead β ∘ g := by
    funext q
    apply Prod.ext
    · change (Circle.exp q.1 : ℂ) =
        (8 / 7 : ℝ) • ((7 / 8 : ℝ) • (Circle.exp (q.1 + 0) : ℂ))
      rw [add_zero,smul_smul,show (8 / 7 : ℝ) * (7 / 8) = 1 by norm_num,one_smul]
    · change (β : ℂ) * (Circle.exp (2 * Real.pi * q.2) : ℂ) =
        (β : ℂ) * (Circle.exp ((2 * Real.pi * q.2 + 7 / 8) - 7 / 8) : ℂ)
      rw [add_sub_cancel_right]
  have hg : ContDiff ℝ ∞ g := D.contDiff.add contDiff_const
  have hd : HasFDerivAt g D p := D.hasFDerivAt.add_const _
  have hiD : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    have h₁ : q.1 = 0 := congrArg Prod.fst hq
    have h₂ : (2 * Real.pi) * q.2 = 0 := congrArg Prod.snd hq
    exact Prod.ext h₁
      ((mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (by norm_num) Real.pi_pos.ne'))
  have hiL : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    have h₁ : (8 / 7 : ℝ) • q.1 = 0 := congrArg Prod.fst hq
    have h₂ : q.2 = 0 := congrArg (fun w : FourSpace => w.2) hq
    exact Prod.ext ((smul_eq_zero.mp h₁).resolve_left (by norm_num)) h₂
  rw [he]
  refine ⟨(L.contDiff.comp ((foldWindowRead_smooth β).comp hg)).contDiffAt, ?_⟩
  have hf := ((foldWindowRead_smooth β).differentiable (by simp) (g p)).hasFDerivAt
  have hd' := L.hasFDerivAt.comp p (hf.comp p hd)
  rw [hd'.fderiv]
  exact hiL.comp ((foldWindowRead_rank β (g p)).comp hiD)

/-- This is the literal read of every marked side parameter of any repaired
witness. The source and original torus have the same parameter and phase. -/
theorem markedCompression_side_read {Q : LevelTree} {S : SmoothStage Q 2}
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {a : PortIndex Q 1}
    (P : MarkedOneSidedCompression S R a) (u : S1) (t : unitInterval) :
    P.sphere (compressionSidePoint u t) =
      row3InwardStripMap Q a
        (row3StripTorusPoint u (turn (R.compression a.1 a.2).phase t)) := by
  let p := compressionSidePoint u t
  have hp : p ∈ TorusCompression.piece true := mem_sphere_zero_iff_norm.mp u.property
  have he := (P.fromOriginal.map_one_left p).symm.trans (P.fromOriginal.prop' 1 p hp)
  change P.sphere p = _
  rw [he, compressionSphere_side _ _ hp, row3InwardStrip_torus_read R a]
  rfl

end Poincare4D.A9X
