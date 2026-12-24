import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A half turn of the radial and first normal directions along a donor chord
meridian. Its angular coordinate remains fixed around the entire circle. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped ContDiff Classical

/-- Normal coordinates of a point relative to the chord meridian of radius c.
The fourth component embeds the three-dimensional normal space in the model
of a supported planar rotation. -/
def cdxAstraV3B_meridianNormals (c : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![‖euc4FstCLM z‖-c,z 2,z 3,0]

private abbrev N := cdxAstraV3B_meridianNormals

private def liftRotation (c : ℝ) (φ : SmoothEucDiffeo 4) (z : Euc4) : Euc4 :=
  let y := φ.toEquiv (N c z)
  euc2ProdToEuc4 (((c+y 0)/‖euc4FstCLM z‖) • euc4FstCLM z, WithLp.toLp 2 ![y 1,y 2])

private theorem fixed_of_normal_fixed {c : ℝ} {φ : SmoothEucDiffeo 4} {z : Euc4}
    (he : φ.toEquiv (N c z) = N c z) : liftRotation c φ z = z := by
  have hs : c+(N c z) 0 = ‖euc4FstCLM z‖ := by change c + (‖_‖ - c) = _; ring
  have scal : (‖euc4FstCLM z‖/‖euc4FstCLM z‖) • euc4FstCLM z = euc4FstCLM z := by
    by_cases h : euc4FstCLM z = 0
    · rw [h,smul_zero]
    · rw [div_self (norm_ne_zero_iff.mpr h),one_smul]
  dsimp only [liftRotation]
  rw [he,hs,scal]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private theorem normal_abs (z : Euc4) (i : Fin 4) : |z i| ≤ ‖z‖ :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i)

private theorem lift_inverse {c R : ℝ} (hRc : R < c) (φ : SmoothEucDiffeo 4)
    (hFix : ∀ y : Euc4, R ≤ ‖y‖ → φ.toEquiv y = y)
    (hLast : ∀ y : Euc4, (φ.toEquiv y) 3 = y 3) :
    LeftInverse (liftRotation c φ.symm) (liftRotation c φ) := by
  intro z
  let x := N c z
  let y := φ.toEquiv x
  by_cases h : R ≤ ‖x‖
  · have hx := hFix x h
    rw [fixed_of_normal_fixed (z := z) hx]
    apply fixed_of_normal_fixed
    exact (congrArg φ.toEquiv.symm hx).symm.trans (φ.toEquiv.symm_apply_apply x)
  have hx : ‖x‖ < R := lt_of_not_ge h
  have hy : ‖y‖ < R := by
    by_contra! h'
    have hey : φ.toEquiv y = φ.toEquiv x := hFix y h'
    have eq := φ.toEquiv.injective hey
    exact h (eq ▸ h')
  have hbase : 0 < ‖euc4FstCLM z‖ := by
    have h := (abs_le.mp (normal_abs x 0)).1
    change -‖x‖ ≤ ‖euc4FstCLM z‖ - c at h
    linarith
  have hnew : 0 < c+y 0 := by linarith [(abs_le.mp (normal_abs y 0)).1]
  let a := (c+y 0)/‖euc4FstCLM z‖
  have ha : 0 < a := div_pos hnew hbase
  have fst : euc4FstCLM (liftRotation c φ z) = a • euc4FstCLM z :=
    congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
  have hn : ‖euc4FstCLM (liftRotation c φ z)‖ = c+y 0 := by
    rw [fst,norm_smul,Real.norm_of_nonneg ha.le]
    exact div_mul_cancel₀ _ hbase.ne'
  have coords : N c (liftRotation c φ z) = y := by
    ext i
    fin_cases i
    · change ‖euc4FstCLM (liftRotation c φ z)‖-c = y 0
      rw [hn]; ring
    · rfl
    · rfl
    · exact (hLast x).symm
  have back : φ.symm.toEquiv (N c (liftRotation c φ z)) = x := coords ▸ φ.toEquiv.symm_apply_apply x
  have hback : c+x 0 = ‖euc4FstCLM z‖ := by change c+(‖_‖-c)=_; ring
  change euc2ProdToEuc4 (((c + φ.symm.toEquiv (N c (liftRotation c φ z)) 0) /
      ‖euc4FstCLM (liftRotation c φ z)‖) • euc4FstCLM (liftRotation c φ z),
      WithLp.toLp 2 ![φ.symm.toEquiv (N c (liftRotation c φ z)) 1,φ.symm.toEquiv (N c (liftRotation c φ z)) 2]) = z
  rw [back,hn,fst,hback,smul_smul]
  have hfac : ‖euc4FstCLM z‖ / (c+y 0) * a = 1 := by dsimp [a]; field_simp
  rw [hfac,one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private theorem lift_smooth {c R : ℝ} (hRc : R < c) (φ : SmoothEucDiffeo 4)
    (hFix : ∀ y : Euc4, R ≤ ‖y‖ → φ.toEquiv y = y) :
    ContDiff ℝ ∞ (liftRotation c φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : euc4FstCLM z = 0
  · have hloc : liftRotation c φ =ᶠ[𝓝 z] id := by
      have hn : ‖euc4FstCLM z‖ < c-R := by rw [hz,norm_zero]; linarith
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hn] with w hw
      apply fixed_of_normal_fixed
      apply hFix
      have h := (abs_le.mp (normal_abs (N c w) 0)).1
      change -‖N c w‖ ≤ ‖euc4FstCLM w‖ - c at h
      change ‖euc4FstCLM w‖ < c-R at hw
      linarith
    exact contDiffAt_id.congr_of_eventuallyEq hloc
  have hnorm := euc4FstCLM.contDiff.contDiffAt.norm ℝ hz (n := ∞)
  have hN : ContDiffAt ℝ ∞ (N c) z := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hnorm.sub contDiffAt_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
    · exact contDiffAt_const
  have hp (i : Fin 4) : ContDiffAt ℝ ∞ (fun w => φ.toEquiv (N c w) i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z (φ.contDiff_toFun.contDiffAt.comp z hN)
  have hv : ContDiffAt ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![φ.toEquiv (N c w) 1,φ.toEquiv (N c w) 2] : Euc2)) z := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    apply contDiffAt_pi.mpr
    intro i; fin_cases i
    · exact hp 1
    · exact hp 2
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    ((((contDiffAt_const.add (hp 0)).div hnorm (norm_ne_zero_iff.mpr hz)).smul euc4FstCLM.contDiff.contDiffAt).prodMk hv)

/-- Smooth ambient half turn along the entire circle of radius c. On the
inner tube it exchanges the two radial collar sides and reflects just the
first normal coordinate. Outside the outer tube it fixes each point. -/
theorem cdxAstraV3B_meridian_normal_half_turn {c r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRc : R < c) :
    ∃ Φ : SmoothEucDiffeo 4,
      (∀ z : Euc4, R ≤ ‖cdxAstraV3B_meridianNormals c z‖ → Φ.toEquiv z = z) ∧
      ∀ (s : ℝ) (θ : BoundaryS1) (v : Euc2), 0 < s →
        ‖cdxAstraV3B_meridianNormals c (euc2ProdToEuc4 (s • θ.1,v))‖ ≤ r →
        Φ.toEquiv (euc2ProdToEuc4 (s • θ.1,v)) =
          euc2ProdToEuc4 ((2*c-s) • θ.1,tgReflX2D false v) := by
  let φ := swV3BGlue04_planarRot4D 0 1 (by decide) hr hrR Real.pi
  have fixed : ∀ x : Euc4, R ≤ ‖x‖ → φ.toEquiv x = x :=
    fun _ h => swV3BGlue04_planarRot4D_id_outside _ _ _ _ _ _ h
  have ifixed (x : Euc4) (h : R ≤ ‖x‖) : φ.symm.toEquiv x = x :=
    (congrArg φ.toEquiv.symm (fixed x h)).symm.trans (φ.toEquiv.symm_apply_apply x)
  have hLast (x : Euc4) : φ.toEquiv x 3 = x 3 := rfl
  have ihLast (x : Euc4) : φ.symm.toEquiv x 3 = x 3 := by
    have h := hLast (φ.toEquiv.symm x)
    rw [φ.toEquiv.apply_symm_apply] at h
    exact h.symm
  let Φ : SmoothEucDiffeo 4 := ⟨⟨liftRotation c φ,liftRotation c φ.symm,
    lift_inverse hRc φ fixed hLast,lift_inverse hRc φ.symm ifixed ihLast⟩,
    lift_smooth hRc φ fixed,lift_smooth hRc φ.symm ifixed⟩
  refine ⟨Φ,fun z h => fixed_of_normal_fixed (fixed _ h),?_⟩
  intro s θ v hs hsr
  let z := euc2ProdToEuc4 (s • θ.1,v)
  let x := N c z
  have hfst : euc4FstCLM z = s • θ.1 := congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
  have hn : ‖euc4FstCLM z‖ = s := by
    rw [hfst,norm_smul,Real.norm_of_nonneg hs.le,mem_sphere_zero_iff_norm.mp θ.2,mul_one]
  have hφ := swV3BGlue04_planarRot4D_inner 0 1 (by decide) hr hrR Real.pi hsr
  change φ.toEquiv x = _ at hφ
  have h0 : φ.toEquiv x 0 = -(s-c) := by
    rw [hφ]; change Real.cos Real.pi * (‖euc4FstCLM z‖ - c) - Real.sin Real.pi * x 1 = _
    simp [hn]
  have h1 : φ.toEquiv x 1 = -v 0 := by
    rw [hφ]; change Real.sin Real.pi * x 0 + Real.cos Real.pi * v 0 = _
    simp
  have h2 : φ.toEquiv x 2 = v 1 := by rw [hφ]; rfl
  change euc2ProdToEuc4 (((c+φ.toEquiv x 0)/‖euc4FstCLM z‖) • euc4FstCLM z,
    WithLp.toLp 2 ![φ.toEquiv x 1,φ.toEquiv x 2]) = _
  rw [hn,hfst,h0,h1,h2,smul_smul,div_mul_cancel₀ _ hs.ne',show c + -(s-c) = 2*c-s by ring]
  rfl

#print axioms cdxAstraV3B_meridian_normal_half_turn
end Poincare4DModern.Core
