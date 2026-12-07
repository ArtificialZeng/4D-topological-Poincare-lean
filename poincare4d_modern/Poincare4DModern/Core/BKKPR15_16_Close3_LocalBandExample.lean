import Poincare4DModern.Core.BKKPR15_16_Close3_ForcedBase

/-!
# A local model with separated protected collars and overlapping fixed bands

This is an explicit Euclidean model of the *local* band geometry. It is
not a witness of the entire prepared Stage 3 record: in particular no
Casson data, genuine Clifford surface family, or canonical puncture
choice is claimed. It demonstrates why individual band injectivity and
foreign protected-collar clearance alone cannot prove fixed-profile
pairwise base separation.

Use product coordinates `(u,v)` in two copies of the Euclidean plane.
The two global smooth injective charts are
`(u,v) ↦ (u,w(u)v)` and `(u,v) ↦ (u,d+w(u)v)`, where
`w(u)=1/(1+‖u‖²)`, `‖d‖=17/10`. Their collars with
`‖u‖≥1/2` are already separated from the entire opposite handle:
both normal radii there are at most `4/5`. At `‖u‖=3/8`,
however, each normal radius is `64/73`, so they overlap.
For band start `1/4`, fixed thinning is the identity at `3/8`,
and the overlap is outside a radius-`1/16` dummy puncture.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def close3LocalUnit : Euc2 := WithLp.toLp 2 ![(1:ℝ),0]

private theorem close3LocalUnit_norm : ‖close3LocalUnit‖ = 1 := by
  have h : ‖close3LocalUnit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [close3LocalUnit, Real.norm_eq_abs]
  nlinarith only [h, norm_nonneg close3LocalUnit]

def close3LocalWidth (u : Euc2) : ℝ := (1 + ‖u‖ ^ 2)⁻¹

def close3LocalShift : Euc2 := (17/10:ℝ) • close3LocalUnit

theorem close3LocalShift_norm : ‖close3LocalShift‖ = 17/10 := by
  rw [close3LocalShift, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num), close3LocalUnit_norm, mul_one]

theorem close3LocalWidth_pos (u : Euc2) : 0 < close3LocalWidth u :=
  inv_pos.mpr (by positivity)

theorem close3LocalWidth_le (u : Euc2) (hu : (1/2:ℝ) ≤ ‖u‖) :
    close3LocalWidth u ≤ 4/5 := by
  unfold close3LocalWidth
  have h : (5/4:ℝ) ≤ 1 + ‖u‖^2 := by
    nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hu) (norm_nonneg u)]
  simpa only [show (5/4:ℝ)⁻¹ = 4/5 by norm_num] using
    (inv_anti₀ (by norm_num : (0:ℝ) < 5/4) h)

/-- Two charts with common tangential coordinates and distinct normal offsets. -/
def close3LocalChart (c : Euc2) (z : Euc2 × Euc2) : Euc2 × Euc2 :=
  (z.1, c + close3LocalWidth z.1 • z.2)

theorem close3LocalChart_injective (c : Euc2) :
    Injective (close3LocalChart c) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  have he : u = u' := congrArg Prod.fst h
  subst u'
  have hv : close3LocalWidth u • v = close3LocalWidth u • v' :=
    add_left_cancel (congrArg Prod.snd h)
  exact Prod.ext rfl (smul_right_injective Euc2 (close3LocalWidth_pos u).ne' hv)

theorem close3LocalChart_smooth (c : Euc2) :
    ContDiff ℝ ∞ (close3LocalChart c) := by
  have hw : ContDiff ℝ ∞ close3LocalWidth := by
    unfold close3LocalWidth
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun u => by positivity)
  exact contDiff_fst.prodMk
    (contDiff_const.add ((hw.comp contDiff_fst).smul contDiff_snd))

/-- A smooth left inverse, so these are regular full-dimensional charts. -/
def close3LocalChartInv (c : Euc2) (z : Euc2 × Euc2) : Euc2 × Euc2 :=
  (z.1, (1 + ‖z.1‖ ^ 2) • (z.2 - c))

theorem close3LocalChartInv_smooth (c : Euc2) :
    ContDiff ℝ ∞ (close3LocalChartInv c) :=
  contDiff_fst.prodMk
    (((contDiff_const.add (contDiff_norm_sq ℝ)).comp contDiff_fst).smul
      (contDiff_snd.sub contDiff_const))

theorem close3LocalChart_leftInverse (c : Euc2) :
    LeftInverse (close3LocalChartInv c) (close3LocalChart c) := by
  rintro ⟨u,v⟩
  have hp : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  change (u, (1 + ‖u‖ ^ 2) • (c + close3LocalWidth u • v - c)) = (u,v)
  rw [add_sub_cancel_left, close3LocalWidth, smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem close3LocalChart_regular (c : Euc2) (z : Euc2 × Euc2) :
    Bijective (fderiv ℝ (close3LocalChart c) z) := by
  have hF : DifferentiableAt ℝ (close3LocalChart c) z :=
    (close3LocalChart_smooth c).differentiable (by simp) z
  have hG : DifferentiableAt ℝ (close3LocalChartInv c) (close3LocalChart c z) :=
    (close3LocalChartInv_smooth c).differentiable (by simp) _
  have hLeft : close3LocalChartInv c ∘ close3LocalChart c = id :=
    funext (close3LocalChart_leftInverse c)
  have h := congrArg (fun f : Euc2 × Euc2 → Euc2 × Euc2 => fderiv ℝ f z) hLeft
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hinj : Injective (fderiv ℝ (close3LocalChart c) z) := by
    intro v w hvw
    have happ (u : Euc2 × Euc2) :
        fderiv ℝ (close3LocalChartInv c) (close3LocalChart c z)
          (fderiv ℝ (close3LocalChart c) z u) = u :=
      congrArg (fun L : (Euc2 × Euc2) →L[ℝ] (Euc2 × Euc2) => L u) h
    rw [← happ v, ← happ w, hvw]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

def close3LocalHandle : Set (Euc2 × Euc2) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1}

def close3LocalCollar : Set (Euc2 × Euc2) :=
  {z | (1/2:ℝ) ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 2 ∧ ‖z.2‖ ≤ 1}

def close3LocalCore : Set (Euc2 × Euc2) :=
  {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0}

/-- The two core discs have disjoint images. -/
theorem close3Local_core_disjoint :
    Disjoint (close3LocalChart 0 '' close3LocalCore)
      (close3LocalChart close3LocalShift '' close3LocalCore) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨u,v⟩,⟨_,hv⟩,rfl⟩ ⟨⟨u',v'⟩,⟨_,hv'⟩,he⟩
  change v = 0 at hv
  change v' = 0 at hv'
  subst v
  subst v'
  have h := congrArg Prod.snd he
  simp only [close3LocalChart, smul_zero, add_zero] at h
  have hn := congrArg norm h
  rw [close3LocalShift_norm, norm_zero] at hn
  norm_num at hn

/-- Clear even the entire foreign collar, a stronger condition than just
clearing its closed outer half. -/
theorem close3Local_handle_collar_disjoint
    (c d : Euc2) (hcd : (8/5:ℝ) < ‖c-d‖) :
    Disjoint (close3LocalChart c '' close3LocalHandle)
      (close3LocalChart d '' close3LocalCollar) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨u,v⟩,⟨_,hv⟩,rfl⟩ ⟨⟨u',v'⟩,⟨hu',_,hv'⟩,he⟩
  have hu : u' = u := congrArg Prod.fst he
  subst u'
  have hs : d + close3LocalWidth u • v' = c + close3LocalWidth u • v :=
    congrArg Prod.snd he
  have heq : c-d = close3LocalWidth u • v' - close3LocalWidth u • v := by
    calc
      c-d = (c + close3LocalWidth u • v) - d - close3LocalWidth u • v := by abel
      _ = (d + close3LocalWidth u • v') - d - close3LocalWidth u • v := by rw [hs]
      _ = _ := by abel
  have hb (x : Euc2) (hx : ‖x‖ ≤ 1) : ‖close3LocalWidth u • x‖ ≤ 4/5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (close3LocalWidth_pos u)]
    exact (mul_le_of_le_one_right (close3LocalWidth_pos u).le hx).trans
      (close3LocalWidth_le u hu')
  have htri := norm_sub_le (close3LocalWidth u • v') (close3LocalWidth u • v)
  rw [← heq] at htri
  linarith only [htri,hb v hv,hb v' hv',hcd]

theorem close3Local_both_foreign_clear :
    Disjoint (close3LocalChart 0 '' close3LocalHandle)
      (close3LocalChart close3LocalShift '' close3LocalCollar) ∧
    Disjoint (close3LocalChart close3LocalShift '' close3LocalHandle)
      (close3LocalChart 0 '' close3LocalCollar) := by
  constructor <;> apply close3Local_handle_collar_disjoint
  · rw [zero_sub, norm_neg, close3LocalShift_norm]; norm_num
  · rw [sub_zero, close3LocalShift_norm]; norm_num

/-- The two images meet at full width after every fixed-profile thinning,
and the collision parameters are strictly outside the model dummy
puncture at the origin. -/
theorem close3Local_fixed_overlap :
    ∃ p q : StandardHandle,
      (1/16:ℝ) < ‖(p.1:Euc2)‖ ∧ (1/16:ℝ) < ‖(q.1:Euc2)‖ ∧
      (∀ ρ, preparedThinMap ρ (1/4) (handleToEuc4 p) = handleToEuc4 p) ∧
      (∀ ρ, preparedThinMap ρ (1/4) (handleToEuc4 q) = handleToEuc4 q) ∧
      close3LocalChart 0 (p.1.1,p.2.1) =
        close3LocalChart close3LocalShift (q.1.1,q.2.1) := by
  let u := (3/8:ℝ) • close3LocalUnit
  have hu : ‖u‖ = 3/8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num),
      close3LocalUnit_norm,mul_one]
  have hw : close3LocalWidth u = 64/73 := by
    rw [close3LocalWidth,hu]
    norm_num
  let v := (1241/1280:ℝ) • close3LocalUnit
  have hv : ‖v‖ = 1241/1280 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num),
      close3LocalUnit_norm,mul_one]
  let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by rw [hu]; norm_num)⟩
  let p : StandardHandle := (x, ⟨v, mem_closedBall_zero_iff.mpr (by rw [hv]; norm_num)⟩)
  let q : StandardHandle := (x, ⟨-v, mem_closedBall_zero_iff.mpr (by rw [norm_neg,hv]; norm_num)⟩)
  have hfix (ρ : ℝ) (a : Euc2) :
      preparedThinMap ρ (1/4) (euc2ProdToEuc4 (u,a)) =
        euc2ProdToEuc4 (u,a) := by
    rw [preparedThinMap_product_eq_v3, hu, thinNormalScale_eq_one (by norm_num) (by norm_num), one_smul]
  refine ⟨p,q,by change (1/16:ℝ)<‖u‖; rw [hu]; norm_num,
    by change (1/16:ℝ)<‖u‖; rw [hu]; norm_num, fun ρ => hfix ρ v,
    fun ρ => hfix ρ (-v), ?_⟩
  change (u, 0 + close3LocalWidth u • v) = (u, close3LocalShift + close3LocalWidth u • (-v))
  apply Prod.ext
  · rfl
  change 0 + close3LocalWidth u • v = close3LocalShift + close3LocalWidth u • (-v)
  rw [hw, close3LocalShift, zero_add, smul_neg, ← sub_eq_add_neg]
  change (64/73:ℝ) • ((1241/1280:ℝ) • close3LocalUnit) =
    (17/10:ℝ) • close3LocalUnit - (64/73:ℝ) • ((1241/1280:ℝ) • close3LocalUnit)
  rw [smul_smul, ← sub_smul]
  norm_num

#print axioms close3LocalChart_smooth
#print axioms close3Local_both_foreign_clear
#print axioms close3Local_fixed_overlap
end Poincare4DModern.Core
