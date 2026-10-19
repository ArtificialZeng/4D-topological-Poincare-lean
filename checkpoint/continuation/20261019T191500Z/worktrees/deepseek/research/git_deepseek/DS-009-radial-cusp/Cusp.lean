import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DS-009: explicit proper radial cusp (square-root formula)

The actual maps (no chart supplied as a hypothesis):

* `height c lam x = c + lam * Real.exp x.1 + ‖x.2‖ ^ 2`;
* `cusp c lam w x = (height c lam x, w (height c lam x) • unitBall x.2)`.

The radial formula is Mathlib's `Homeomorph.unitBall`, `z ↦ (√(1 + ‖z‖²))⁻¹ • z` (the
square-root option of the contract; recorded in `FORMULA-CHOICE.md`).  The rational
`(1 + ‖z‖)` formula is not used.  (`lam` denotes the contract's `λ`.)
-/

open Set Metric
noncomputable section

namespace DS009RadialCusp

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The first coordinate of the cusp. -/
def height (c lam : ℝ) (x : ℝ × E3) : ℝ :=
  c + lam * Real.exp x.1 + ‖x.2‖ ^ 2

/-- The radial cusp map (square-root radial formula, via Mathlib's unit-ball homeomorphism). -/
def cusp (c lam : ℝ) (w : ℝ → ℝ) (x : ℝ × E3) : ℝ × E3 :=
  (height c lam x, w (height c lam x) • ((Homeomorph.unitBall x.2 : E3)))

/-- The first coordinate exceeds `c`. -/
theorem height_gt (c lam : ℝ) (hlam : 0 < lam) (x : ℝ × E3) : c < height c lam x := by
  have h1 : 0 < lam * Real.exp x.1 := mul_pos hlam (Real.exp_pos x.1)
  have h2 : 0 ≤ ‖x.2‖ ^ 2 := sq_nonneg _
  simp only [height]
  linarith

/-- The first coordinate of the cusp exceeds `c`. -/
theorem cusp_fst_gt (c lam : ℝ) (hlam : 0 < lam) (w : ℝ → ℝ) (x : ℝ × E3) :
    c < (cusp c lam w x).1 :=
  height_gt c lam hlam x

/-- The transverse coordinate is strictly inside the width. -/
theorem cusp_snd_lt (c lam : ℝ) {w : ℝ → ℝ} (hw : ∀ t, 0 < w t) (x : ℝ × E3) :
    ‖(cusp c lam w x).2‖ < w (cusp c lam w x).1 := by
  show ‖w (height c lam x) • ((Homeomorph.unitBall x.2 : E3))‖ < w (height c lam x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw _)]
  have hlt : ‖((Homeomorph.unitBall x.2 : E3))‖ < 1 :=
    mem_ball_zero_iff.mp (Homeomorph.unitBall x.2).2
  calc w (height c lam x) * ‖((Homeomorph.unitBall x.2 : E3))‖
      < w (height c lam x) * 1 := mul_lt_mul_of_pos_left hlt (hw _)
    _ = w (height c lam x) := mul_one _

/-- The exact center: the cusp sends `(1, 0)` to `(c + lam * exp 1, 0)`. -/
theorem cusp_center (c lam : ℝ) (w : ℝ → ℝ) :
    cusp c lam w (1, 0) = (c + lam * Real.exp 1, 0) := by
  have h0 : ((Homeomorph.unitBall (0 : E3) : E3)) = 0 := Homeomorph.coe_unitBall_apply_zero
  have hheight : height c lam (1, 0) = c + lam * Real.exp 1 := by
    simp [height]
  simp only [cusp, hheight, h0, smul_zero]

end DS009RadialCusp

namespace DS009RadialCusp

/-- The shear `x ↦ (height x, x.2)`. -/
def shear (c lam : ℝ) (x : ℝ × E3) : ℝ × E3 :=
  (height c lam x, x.2)

/-- The radial embedding `x ↦ (x.1, unitBall x.2)`. -/
def radial (x : ℝ × E3) : ℝ × E3 :=
  (x.1, ((Homeomorph.unitBall x.2 : E3)))

/-- Fiberwise scaling `(t, u) ↦ (t, w t • u)`. -/
def scaleMap (w : ℝ → ℝ) (p : ℝ × E3) : ℝ × E3 :=
  (p.1, w p.1 • p.2)

/-- Its inverse. -/
def scaleInv (w : ℝ → ℝ) (p : ℝ × E3) : ℝ × E3 :=
  (p.1, (w p.1)⁻¹ • p.2)

/-- The cusp factors as the fiberwise scaling of the radial image of the shear. -/
theorem cusp_eq_comp (c lam : ℝ) (w : ℝ → ℝ) :
    cusp c lam w = scaleMap w ∘ radial ∘ shear c lam := by
  funext x
  rfl

theorem continuous_height (c lam : ℝ) : Continuous (height c lam) := by
  have h1 : Continuous fun x : ℝ × E3 => lam * Real.exp x.1 :=
    continuous_const.mul (Real.continuous_exp.comp continuous_fst)
  have h2 : Continuous fun x : ℝ × E3 => ‖x.2‖ ^ 2 := (continuous_snd.norm).pow 2
  have h3 : Continuous fun x : ℝ × E3 => c + lam * Real.exp x.1 :=
    continuous_const.add h1
  have h4 : Continuous fun x : ℝ × E3 => c + lam * Real.exp x.1 + ‖x.2‖ ^ 2 := h3.add h2
  exact h4

theorem continuous_shear (c lam : ℝ) : Continuous (shear c lam) :=
  Continuous.prodMk (continuous_height c lam) continuous_snd

theorem shear_injective (c lam : ℝ) (hlam : 0 < lam) : Function.Injective (shear c lam) := by
  intro x y hxy
  have h2 : x.2 = y.2 := by
    have h2' : (shear c lam x).2 = (shear c lam y).2 := by rw [hxy]
    simpa [shear] using h2'
  have h1 : height c lam x = height c lam y := by
    have h1' : (shear c lam x).1 = (shear c lam y).1 := by rw [hxy]
    simpa [shear] using h1'
  have hsq : ‖x.2‖ ^ 2 = ‖y.2‖ ^ 2 := by rw [h2]
  have hexp : Real.exp x.1 = Real.exp y.1 := by
    have heq : lam * Real.exp x.1 = lam * Real.exp y.1 := by
      simp only [height] at h1
      linarith [h1, hsq]
    exact mul_left_cancel₀ (ne_of_gt hlam) heq
  exact Prod.ext (Real.exp_injective hexp) h2

/-- The inverse of the shear on its range. -/
def shearInv (c lam : ℝ) (p : ℝ × E3) : ℝ × E3 :=
  (Real.log ((p.1 - c - ‖p.2‖ ^ 2) / lam), p.2)

theorem shearInv_shear (c lam : ℝ) (hlam : 0 < lam) :
    Function.LeftInverse (shearInv c lam) (shear c lam) := by
  intro x
  have harg : (height c lam x - c - ‖x.2‖ ^ 2) / lam = Real.exp x.1 := by
    field_simp [ne_of_gt hlam]
    simp only [height]
    ring
  simp only [shearInv, shear, harg, Real.log_exp]

theorem shear_shearInv (c lam : ℝ) (hlam : 0 < lam) {p : ℝ × E3}
    (hp : c + ‖p.2‖ ^ 2 < p.1) : shear c lam (shearInv c lam p) = p := by
  have hpos : 0 < (p.1 - c - ‖p.2‖ ^ 2) / lam := div_pos (by linarith) hlam
  have hlog : Real.exp (Real.log ((p.1 - c - ‖p.2‖ ^ 2) / lam)) = (p.1 - c - ‖p.2‖ ^ 2) / lam :=
    Real.exp_log hpos
  have h1 : c + lam * Real.exp (Real.log ((p.1 - c - ‖p.2‖ ^ 2) / lam)) + ‖p.2‖ ^ 2 = p.1 := by
    rw [hlog]
    field_simp [ne_of_gt hlam]
    ring
  simp only [shearInv, shear, height, h1]

theorem range_shear (c lam : ℝ) (hlam : 0 < lam) :
    range (shear c lam) = {p : ℝ × E3 | c + ‖p.2‖ ^ 2 < p.1} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have h1 : 0 < lam * Real.exp x.1 := mul_pos hlam (Real.exp_pos x.1)
    show c + ‖x.2‖ ^ 2 < height c lam x
    simp only [height]
    linarith
  · intro hp
    exact ⟨shearInv c lam p, shear_shearInv c lam hlam hp⟩

theorem isOpen_range_shear (c lam : ℝ) (hlam : 0 < lam) : IsOpen (range (shear c lam)) := by
  rw [range_shear c lam hlam]
  have heq : {p : ℝ × E3 | c + ‖p.2‖ ^ 2 < p.1} =
      (fun p : ℝ × E3 => p.1 - c - ‖p.2‖ ^ 2) ⁻¹' Ioi 0 := by
    ext p
    simp only [mem_setOf_eq, mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact isOpen_Ioi.preimage ((continuous_fst.sub continuous_const).sub (continuous_snd.norm.pow 2))

theorem continuousOn_shearInv (c lam : ℝ) (hlam : 0 < lam) :
    ContinuousOn (shearInv c lam) (range (shear c lam)) := by
  have hbase : ContinuousOn (fun p : ℝ × E3 => (p.1 - c - ‖p.2‖ ^ 2) / lam) (range (shear c lam)) :=
    ((continuous_fst.sub continuous_const).sub (continuous_snd.norm.pow 2)).div_const lam |>.continuousOn
  have hne : ∀ p ∈ range (shear c lam), (p.1 - c - ‖p.2‖ ^ 2) / lam ≠ 0 := by
    intro p hp
    have hp' : p ∈ {p : ℝ × E3 | c + ‖p.2‖ ^ 2 < p.1} := by
      rwa [← range_shear c lam hlam]
    have hp'' : c + ‖p.2‖ ^ 2 < p.1 := hp'
    exact ne_of_gt (div_pos (by linarith [hp'']) hlam)
  exact (hbase.log hne).prodMk continuousOn_snd

theorem isOpenMap_shear (c lam : ℝ) (hlam : 0 < lam) : IsOpenMap (shear c lam) := by
  intro U hU
  have heq : shear c lam '' U = range (shear c lam) ∩ (shearInv c lam) ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      show shearInv c lam (shear c lam x) ∈ U
      rw [shearInv_shear c lam hlam x]
      exact hx
    · rintro ⟨⟨x, hx⟩, hpu⟩
      refine ⟨x, ?_, hx⟩
      have hpu' : shearInv c lam p ∈ U := hpu
      rw [← hx] at hpu'
      rwa [shearInv_shear c lam hlam x] at hpu'
  rw [heq]
  exact (continuousOn_shearInv c lam hlam).isOpen_inter_preimage (isOpen_range_shear c lam hlam) hU

theorem isOpenEmbedding_shear (c lam : ℝ) (hlam : 0 < lam) :
    Topology.IsOpenEmbedding (shear c lam) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_shear c lam)
    (shear_injective c lam hlam) (isOpenMap_shear c lam hlam)

theorem isOpenEmbedding_radial : Topology.IsOpenEmbedding radial := by
  have h1 : Topology.IsOpenEmbedding
      (fun q : ℝ × ↑(ball (0 : E3) 1) => (q.1, (q.2 : E3))) :=
    Topology.IsOpenEmbedding.prodMap (Homeomorph.refl ℝ).isOpenEmbedding
      (IsOpen.isOpenEmbedding_subtypeVal isOpen_ball)
  have h2 : Topology.IsOpenEmbedding
      (fun p : ℝ × E3 => (p.1, (Homeomorph.unitBall p.2 : ↑(ball (0 : E3) 1)))) :=
    (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.unitBall)).isOpenEmbedding
  exact h1.comp h2

/-- The fiberwise scaling as a homeomorphism (positive continuous width). -/
def scaleHom (w : ℝ → ℝ) (hw : Continuous w) (hpos : ∀ t, 0 < w t) : (ℝ × E3) ≃ₜ (ℝ × E3) where
  toEquiv :=
    { toFun := scaleMap w
      invFun := scaleInv w
      left_inv := by
        intro p
        show (p.1, (w p.1)⁻¹ • (w p.1 • p.2)) = p
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hpos p.1)), one_smul]
      right_inv := by
        intro p
        show (p.1, w p.1 • ((w p.1)⁻¹ • p.2)) = p
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hpos p.1)), one_smul] }
  continuous_toFun := by
    unfold scaleMap
    exact Continuous.prodMk continuous_fst ((hw.comp continuous_fst).smul continuous_snd)
  continuous_invFun := by
    unfold scaleInv
    exact Continuous.prodMk continuous_fst
      (((hw.comp continuous_fst).inv₀ fun p => ne_of_gt (hpos p.1)).smul continuous_snd)

/-- **Conclusion 1: the cusp is an open embedding.** -/
theorem cusp_isOpenEmbedding (c lam : ℝ) (hlam : 0 < lam)
    {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ t, 0 < w t) :
    Topology.IsOpenEmbedding (cusp c lam w) := by
  rw [cusp_eq_comp]
  exact (scaleHom w hw hpos).isOpenEmbedding.comp
    (isOpenEmbedding_radial.comp (isOpenEmbedding_shear c lam hlam))

end DS009RadialCusp

namespace DS009RadialCusp

theorem continuous_cusp (c lam : ℝ) (hlam : 0 < lam) {w : ℝ → ℝ} (hw : Continuous w)
    (hpos : ∀ t, 0 < w t) : Continuous (cusp c lam w) :=
  (cusp_isOpenEmbedding c lam hlam hw hpos).continuous

/-- **Conclusion 2: the cusp restricted to the WHOLE closed half-space is proper.** -/
theorem cusp_isProperMap (c lam : ℝ) (hlam : 0 < lam) {w : ℝ → ℝ} (hw : Continuous w)
    (hpos : ∀ t, 0 < w t) :
    IsProperMap (fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨?_, ?_⟩
  · exact (continuous_cusp c lam hlam hw hpos).comp continuous_subtype_val
  · intro K hK
    have hemb : Topology.IsEmbedding (Subtype.val : {x : ℝ × E3 // 0 ≤ x.1} → ℝ × E3) :=
      Topology.IsEmbedding.subtypeVal
    have hset : Subtype.val '' ((fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1) ⁻¹' K) =
        {y : ℝ × E3 | 0 ≤ y.1} ∩ (cusp c lam w) ⁻¹' K := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨⟨y, hy1⟩, hy2, rfl⟩
    have hclosed : IsClosed
        (Subtype.val '' ((fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1) ⁻¹' K)) := by
      rw [hset]
      exact (isClosed_le continuous_const continuous_fst).inter
        (hK.isClosed.preimage (continuous_cusp c lam hlam hw hpos))
    have hbdd : Bornology.IsBounded
        (Subtype.val '' ((fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1) ⁻¹' K)) := by
      rw [hset]
      obtain ⟨r, hr⟩ :=
        (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image continuous_fst).isBounded
      have hr' : ∀ t ∈ Prod.fst '' K, |t| ≤ r := by
        intro t ht
        have h := hr ht
        simpa [Real.dist_eq, dist_zero_right] using h
      rw [isBounded_iff_subset_closedBall (0 : ℝ × E3)]
      refine ⟨|Real.log ((r - c) / lam)| + Real.sqrt (r - c) + 1, ?_⟩
      intro y hy
      obtain ⟨hy1, hyK⟩ := hy
      rw [mem_closedBall_zero_iff]
      have hheight_mem : height c lam y ∈ Prod.fst '' K := ⟨cusp c lam w y, hyK, rfl⟩
      have hh : |height c lam y| ≤ r := hr' _ hheight_mem
      have hc_lt_r : c < r :=
        lt_of_lt_of_le (height_gt c lam hlam y) (le_trans (le_abs_self _) hh)
      have hh_le : c + lam * Real.exp y.1 + ‖y.2‖ ^ 2 ≤ r := by
        have h := le_abs_self (height c lam y)
        simp only [height] at hh h ⊢
        linarith
      have hexp_pos : 0 < Real.exp y.1 := Real.exp_pos y.1
      have hlam_exp : 0 < lam * Real.exp y.1 := mul_pos hlam hexp_pos
      have hz_sq : ‖y.2‖ ^ 2 ≤ r - c := by linarith
      have hq : 0 ≤ ‖y.2‖ ^ 2 := sq_nonneg _
      have hexp_le : Real.exp y.1 ≤ (r - c) / lam := by
        rw [le_div_iff₀ hlam, mul_comm]
        linarith
      have hlog_bound : y.1 ≤ Real.log ((r - c) / lam) := by
        have h1 : Real.log (Real.exp y.1) ≤ Real.log ((r - c) / lam) :=
          Real.log_le_log hexp_pos hexp_le
        simpa [Real.log_exp] using h1
      have hz_bound : ‖y.2‖ ≤ Real.sqrt (r - c) := by
        rw [← Real.sqrt_sq (norm_nonneg y.2)]
        exact Real.sqrt_le_sqrt hz_sq
      have hL : |y.1| ≤ |Real.log ((r - c) / lam)| := by
        rw [abs_of_nonneg hy1]
        exact le_trans hlog_bound (le_abs_self _)
      rw [Prod.norm_def, max_le_iff]
      constructor
      · calc ‖y.1‖ = |y.1| := Real.norm_eq_abs y.1
          _ ≤ |Real.log ((r - c) / lam)| := hL
          _ ≤ |Real.log ((r - c) / lam)| + Real.sqrt (r - c) + 1 := by
              linarith [Real.sqrt_nonneg (r - c)]
      · calc ‖y.2‖ ≤ Real.sqrt (r - c) := hz_bound
          _ ≤ |Real.log ((r - c) / lam)| + Real.sqrt (r - c) + 1 := by
              linarith [abs_nonneg (Real.log ((r - c) / lam))]
    have himg : IsCompact
        (Subtype.val '' ((fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1) ⁻¹' K)) :=
      isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
    exact (hemb.isCompact_iff).mpr himg

/-- The four requested outputs bundled (the E3 instance), mirroring CX009's `cusp_E3` shape. -/
theorem cusp_E3_bundle (c lam : ℝ) (hlam : 0 < lam) (w : ℝ → ℝ) (hw : Continuous w)
    (hpos : ∀ t, 0 < w t) :
    Topology.IsOpenEmbedding (cusp c lam w) ∧
    IsProperMap (fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1) ∧
    (∀ x, c < (cusp c lam w x).1 ∧ ‖(cusp c lam w x).2‖ < w ((cusp c lam w x).1)) ∧
    cusp c lam w (1, 0) = (c + lam * Real.exp 1, 0) :=
  ⟨cusp_isOpenEmbedding c lam hlam hw hpos,
   cusp_isProperMap c lam hlam hw hpos,
   fun x => ⟨cusp_fst_gt c lam hlam w x, cusp_snd_lt (w := w) c lam hpos x⟩,
   cusp_center c lam w⟩

end DS009RadialCusp
