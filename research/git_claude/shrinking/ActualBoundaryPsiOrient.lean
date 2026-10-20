import ActualBoundaryPsiPlanar
import DifferentialGeometry.Topology.LocalDegree.BoundaryTraceOrientation
import DifferentialGeometry.Topology.LocalDegree.CompactSupportOrientation
import DifferentialGeometry.Topology.LocalDegree.HalfSpace
import DifferentialGeometry.Topology.LocalDegree.EmbeddingTranslation

/-!
# E1.3c, orientation part: the two straightened holes have OPPOSITE reflections

Same task. Library local degree only:
* `embeddingOrientationParity_eq_of_boundary_trace` (a planar embedding whose trace on the line is the identity and
  which preserves both half planes has parity zero);
* `euclideanLocalDegree_sub_eq_one_of_eqOn_compl_isCompact` (a compactly supported homeomorphism has degree one);
* composition, congruence and translation of parities.

The coordinates `(s, h)` on the plane are the library product chart `euclideanProductChart 0` (line coordinate `s`,
normal coordinate `h`). Only RELATIVE parities are used, so the orientation of this chart never enters.
-/

noncomputable section
set_option autoImplicit false

open Set Metric Topology Filter Schoenflies
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree

namespace Poincare4D.PlanarOrient

/-! ### The product chart coordinates -/

/-- The library product chart of the plane: line coordinate and normal coordinate. -/
abbrev chart : Plane ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) := euclideanProductChart 0

/-- The line coordinate. -/
def sC (y : Plane) : ℝ := (chart y).1 0

/-- The normal coordinate. -/
def hC (y : Plane) : ℝ := (chart y).2

/-- The point with chart coordinates `(s, h)`. -/
def mk (s h : ℝ) : Plane := chart.symm (EuclideanSpace.single 0 s, h)

theorem single_apply_zero (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace.single 0 (v 0) = v := by
  ext i
  fin_cases i
  simp

theorem mk_sC_hC (y : Plane) : mk (sC y) (hC y) = y := by
  unfold mk sC hC
  rw [single_apply_zero]
  exact chart.symm_apply_apply y

theorem chart_mk (s h : ℝ) : chart (mk s h) = (EuclideanSpace.single 0 s, h) := by
  unfold mk; exact chart.apply_symm_apply _

theorem sC_mk (s h : ℝ) : sC (mk s h) = s := by
  unfold sC; rw [chart_mk]; simp

theorem hC_mk (s h : ℝ) : hC (mk s h) = h := by
  unfold hC; rw [chart_mk]

theorem continuous_sC : Continuous sC := by
  unfold sC
  exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_fst.comp chart.continuous)

theorem continuous_hC : Continuous hC := continuous_snd.comp chart.continuous

theorem single_eq_smul (s : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) s : EuclideanSpace ℝ (Fin 1)) = s • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i; simp

theorem continuous_mk : Continuous (fun p : ℝ × ℝ => mk p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => mk p.1 p.2) =
      fun p => chart.symm (p.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), p.2) := by
    funext p; unfold mk; rw [single_eq_smul]
  rw [h]
  exact chart.symm.continuous.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)

/-! ### The normal reflection has parity one -/

/-- The reflection in the line: `(s, h) ↦ (s, -h)`. -/
def refl₀ (y : Plane) : Plane := chart.symm ((chart y).1, -(chart y).2)

theorem continuous_refl₀ : Continuous refl₀ :=
  chart.symm.continuous.comp ((continuous_fst.comp chart.continuous).prodMk
    (continuous_snd.comp chart.continuous).neg)

theorem refl₀_refl₀ (y : Plane) : refl₀ (refl₀ y) = y := by
  unfold refl₀
  rw [chart.apply_symm_apply]
  simp

theorem injective_refl₀ : Function.Injective refl₀ :=
  Function.LeftInverse.injective refl₀_refl₀

theorem refl₀_zero : refl₀ 0 = 0 := by
  unfold refl₀
  rw [map_zero]
  change chart.symm (0, -0) = 0
  rw [neg_zero, Prod.mk_zero_zero, map_zero]

theorem isolatingRadius_refl₀ : IsolatingRadius refl₀ 0 1 where
  pos := one_pos
  continuousOn := continuous_refl₀.continuousOn
  zero_iff y _ := by
    constructor
    · intro h
      rw [← refl₀_zero] at h
      exact injective_refl₀ h
    · intro h; rw [h, refl₀_zero]

theorem isolatingRadius_id₁ : IsolatingRadius (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 1 where
  pos := one_pos
  continuousOn := continuousOn_id
  zero_iff _ _ := Iff.rfl

/-- **The normal reflection reverses orientation.** -/
theorem parity_refl₀ :
    embeddingOrientationParity isOpen_ball (continuous_refl₀.continuousOn.mono ball_subset_closedBall)
      (injective_refl₀.injOn) ⟨0, mem_ball_self one_pos⟩ = 1 := by
  have h := embeddingOrientationParity_eq_add_one_of_reverses_normal_sides (d := 0)
    isolatingRadius_id₁ isolatingRadius_refl₀ (injOn_id _) injective_refl₀.injOn
    (by
      intro y _ hy
      change chart.symm ((chart y).1, -(chart y).2) = euclideanProductPoint 0 (chart y).1 0
      rw [hy, neg_zero]
      rfl)
    (by
      intro y _ hy
      change 0 < (chart y).2 at hy
      change (chart (chart.symm ((chart y).1, -(chart y).2))).2 < 0
      rw [chart.apply_symm_apply]
      exact neg_neg_of_pos hy)
    (by
      intro y _ hy
      change (chart y).2 < 0 at hy
      change 0 < (chart (chart.symm ((chart y).1, -(chart y).2))).2
      rw [chart.apply_symm_apply]
      exact neg_pos.2 hy)
  rw [h]
  have h0 := embeddingOrientationParity_id (d := 0) (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (ε := 1))
    ⟨0, mem_ball_self one_pos⟩
  rw [show embeddingOrientationParity isOpen_ball (isolatingRadius_id₁.continuousOn.mono ball_subset_closedBall)
      (injOn_id _) ⟨0, mem_ball_self isolatingRadius_id₁.pos⟩ = 0 from h0, zero_add]

/-! ### The polar straightening of a round boundary -/

/-- The complex coordinate of the plane. -/
abbrev rep : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- The unit circle path `s ↦ e^{i(φ₀ + μ s)}`, in the plane. -/
def circlePath (φ₀ μ : ℝ) (s : ℝ) : Plane := rep (Complex.exp (((φ₀ + μ * s : ℝ) : ℂ) * Complex.I))

variable (r : ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) (φ₀ μ : ℝ)

/-- The complex number read by the polar straightening. -/
def polarRead (w : Plane) : ℂ := rep.symm (L w) * Complex.exp (((-φ₀ : ℝ) : ℂ) * Complex.I)

/-- **The polar straightening** of the round boundary `‖w‖ = r` near the direction `L e^{iφ₀}`: line coordinate from
the angle, normal coordinate `‖w‖ / r - 1`. -/
def polar (w : Plane) : Plane := mk (Complex.arg (polarRead L φ₀ w) / μ) (‖w‖ / r - 1)

/-- Where the polar straightening is continuous and injective. -/
def polarDomain : Set Plane := {w | polarRead L φ₀ w ∈ Complex.slitPlane}

theorem continuous_polarRead : Continuous (polarRead L φ₀) := by
  unfold polarRead
  exact (rep.symm.continuous.comp L.continuous).mul continuous_const

theorem isOpen_polarDomain : IsOpen (polarDomain L φ₀) :=
  Complex.isOpen_slitPlane.preimage (continuous_polarRead L φ₀)

theorem norm_polarRead (w : Plane) : ‖polarRead L φ₀ w‖ = ‖w‖ := by
  unfold polarRead
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

theorem continuousOn_polar : ContinuousOn (polar r L φ₀ μ) (polarDomain L φ₀) := by
  have h1 : ContinuousOn (fun w => Complex.arg (polarRead L φ₀ w) / μ) (polarDomain L φ₀) := by
    intro w hw
    exact ((Complex.continuousAt_arg hw).comp (continuous_polarRead L φ₀).continuousAt).continuousWithinAt.div_const _
  have h2 : Continuous (fun w : Plane => ‖w‖ / r - 1) := (continuous_norm.div_const _).sub continuous_const
  have h12 : ContinuousOn (fun w => (Complex.arg (polarRead L φ₀ w) / μ, ‖w‖ / r - 1)) (polarDomain L φ₀) :=
    h1.prodMk h2.continuousOn
  have h3 : ContinuousOn ((fun p : ℝ × ℝ => mk p.1 p.2) ∘
      (fun w => (Complex.arg (polarRead L φ₀ w) / μ, ‖w‖ / r - 1))) (polarDomain L φ₀) :=
    continuous_mk.comp_continuousOn h12
  exact h3

theorem injOn_polar (hr : 0 < r) (hμ : μ ≠ 0) : InjOn (polar r L φ₀ μ) (polarDomain L φ₀) := by
  intro w₁ _ w₂ _ he
  have hs : Complex.arg (polarRead L φ₀ w₁) / μ = Complex.arg (polarRead L φ₀ w₂) / μ := by
    have h := congrArg sC he
    unfold polar at h
    rwa [sC_mk, sC_mk] at h
  have hh : ‖w₁‖ / r - 1 = ‖w₂‖ / r - 1 := by
    have h := congrArg hC he
    unfold polar at h
    rwa [hC_mk, hC_mk] at h
  have harg : Complex.arg (polarRead L φ₀ w₁) = Complex.arg (polarRead L φ₀ w₂) := (div_left_inj' hμ).1 hs
  have hnorm : ‖w₁‖ = ‖w₂‖ := (div_left_inj' hr.ne').1 (sub_left_injective hh)
  have hq : polarRead L φ₀ w₁ = polarRead L φ₀ w₂ := by
    apply Complex.ext_norm_arg
    · rw [norm_polarRead, norm_polarRead, hnorm]
    · exact harg
  have hq' : rep.symm (L w₁) = rep.symm (L w₂) := mul_right_cancel₀ (Complex.exp_ne_zero _) hq
  exact L.injective (rep.symm.injective hq')

theorem toIocMod_self_of_abs_lt {x : ℝ} (hx : |x| < Real.pi) : toIocMod Real.two_pi_pos (-Real.pi) x = x := by
  rw [abs_lt] at hx
  exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩

theorem polarRead_round (hL : ∀ v, L (L v) = v) (a s : ℝ) :
    polarRead L φ₀ (a • L (circlePath φ₀ μ s)) = (a : ℂ) * Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) := by
  unfold polarRead circlePath
  rw [L.map_smul, hL, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul,
    mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem polar_round (hr : 0 < r) (hμ : μ ≠ 0) (hL : ∀ v, L (L v) = v) (s h : ℝ)
    (hs : |μ * s| < Real.pi) (hh : -1 < h) :
    polar r L φ₀ μ ((r * (1 + h)) • L (circlePath φ₀ μ s)) = mk s h := by
  have hpos : 0 < r * (1 + h) := mul_pos hr (by linarith)
  unfold polar
  rw [polarRead_round L φ₀ μ hL, Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I, toIocMod_self_of_abs_lt hs]
  congr 1
  · field_simp
  · rw [norm_smul, LinearIsometryEquiv.norm_map]
    unfold circlePath
    rw [LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hpos.le]
    field_simp
    ring

theorem round_mem_polarDomain (hL : ∀ v, L (L v) = v) {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : |μ * s| < Real.pi) :
    a • L (circlePath φ₀ μ s) ∈ polarDomain L φ₀ := by
  change polarRead L φ₀ _ ∈ Complex.slitPlane
  rw [polarRead_round L φ₀ μ hL]
  apply Complex.mem_slitPlane_iff_arg.2
  rw [Complex.arg_real_mul _ ha, Complex.arg_exp_mul_I, toIocMod_self_of_abs_lt hs]
  refine ⟨?_, ?_⟩
  · rw [abs_lt] at hs; linarith
  · rw [mul_ne_zero_iff]
    exact ⟨by exact_mod_cast ha.ne', Complex.exp_ne_zero _⟩

/-! ### One hole: the parity of a boundary chart is the parity of the polar straightening -/

theorem chart_zero : chart 0 = 0 := map_zero _

theorem sC_zero : sC 0 = 0 := by unfold sC; rw [chart_zero]; rfl

theorem hC_zero : hC 0 = 0 := by unfold hC; rw [chart_zero]; rfl

theorem chart_fst (y : Plane) : (chart y).1 = EuclideanSpace.single 0 (sC y) := (single_apply_zero _).symm

theorem parity_homeo_zero (G : Plane ≃ₜ Plane) {K : Set Plane} (hK : IsCompact K) (hGK : EqOn G id Kᶜ) (x : Plane) :
    embeddingOrientationParity isOpen_univ G.continuous.continuousOn G.injective.injOn ⟨x, mem_univ x⟩ = 0 :=
  (embeddingOrientationParity_eq_zero_iff isOpen_univ _ _ _).2
    (euclideanLocalDegree_sub_eq_one_of_eqOn_compl_isCompact (d := 1) G.continuous G.injective hK hGK x)

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have := eq_neg_of_add_eq_zero_left h
  rw [this, ZMod.neg_eq_self_mod_two]

/-- **The parity of a boundary chart.** If `G ∘ κ` sends the line onto the round boundary `‖z - c‖ = r` along the
circle path, and the two half planes to the two sides, then `κ` has the parity of the polar straightening at the
image point. -/
theorem parity_chart_eq_parity_polar (G : Plane ≃ₜ Plane) {K : Set Plane} (hK : IsCompact K) (hGK : EqOn G id Kᶜ)
    (c : Plane) (hr : 0 < r) (hμ : μ ≠ 0) (hL : ∀ v, L (L v) = v)
    (κ : Plane → Plane) {U : Set Plane} (hU : IsOpen U) (h0U : (0 : Plane) ∈ U)
    (hκ : ContinuousOn κ U) (hκi : InjOn κ U)
    (htrace : ∀ y ∈ U, hC y = 0 → G (κ y) = c + r • L (circlePath φ₀ μ (sC y)))
    (hpos : ∀ y ∈ U, 0 < hC y → r < ‖G (κ y) - c‖)
    (hneg : ∀ y ∈ U, hC y < 0 → ‖G (κ y) - c‖ < r) :
    embeddingOrientationParity hU hκ hκi ⟨0, h0U⟩ =
      embeddingOrientationParity (isOpen_polarDomain L φ₀) (continuousOn_polar r L φ₀ μ) (injOn_polar r L φ₀ μ hr hμ)
        ⟨r • L (circlePath φ₀ μ 0), round_mem_polarDomain L φ₀ μ hL hr (by simp [Real.pi_pos])⟩ := by
  -- the shifted homeomorphism
  let g : Plane → Plane := fun z => G z - c
  have hg : Continuous g := G.continuous.sub continuous_const
  have hgi : Function.Injective g := fun a b h => G.injective (sub_left_injective h)
  have hw₀ : g (κ 0) = r • L (circlePath φ₀ μ 0) := by
    change G (κ 0) - c = _
    rw [htrace 0 h0U hC_zero, sC_zero, add_sub_cancel_left]
  -- the small open set where everything is defined
  let U₁ : Set Plane := U ∩ (fun y => g (κ y)) ⁻¹' polarDomain L φ₀ ∩
    {y | |μ * sC y| < Real.pi} ∩ {y | -1 < hC y}
  have hgκ : ContinuousOn (fun y => g (κ y)) U := hg.comp_continuousOn hκ
  have hU₁ : IsOpen U₁ := by
    refine ((hgκ.isOpen_inter_preimage hU (isOpen_polarDomain L φ₀)).inter ?_).inter ?_
    · exact isOpen_lt ((continuous_const.mul continuous_sC).abs) continuous_const
    · exact isOpen_lt continuous_const continuous_hC
  have h0U₁ : (0 : Plane) ∈ U₁ := by
    refine ⟨⟨⟨h0U, ?_⟩, ?_⟩, ?_⟩
    · change g (κ 0) ∈ polarDomain L φ₀
      rw [hw₀]; exact round_mem_polarDomain L φ₀ μ hL hr (by simp [Real.pi_pos])
    · change |μ * sC 0| < Real.pi; rw [sC_zero, mul_zero, abs_zero]; exact Real.pi_pos
    · change -1 < hC 0; rw [hC_zero]; norm_num
  have hU₁U : U₁ ⊆ U := fun y hy => hy.1.1.1
  have hκ₁ : ContinuousOn κ U₁ := hκ.mono hU₁U
  have hκi₁ : InjOn κ U₁ := hκi.mono hU₁U
  have hmapκ : MapsTo κ U₁ univ := mapsTo_univ _ _
  have hgκ₁ : ContinuousOn (fun y => g (κ y)) U₁ := hgκ.mono hU₁U
  have hgκi₁ : InjOn (fun y => g (κ y)) U₁ := fun a ha b hb h => hκi₁ ha hb (hgi h)
  have hmapgκ : MapsTo (fun y => g (κ y)) U₁ (polarDomain L φ₀) := fun y hy => hy.1.1.2
  -- the straightened map
  let M : Plane → Plane := fun y => polar r L φ₀ μ (g (κ y))
  have hM : ContinuousOn M U₁ := (continuousOn_polar r L φ₀ μ).comp hgκ₁ hmapgκ
  have hMi : InjOn M U₁ := (injOn_polar r L φ₀ μ hr hμ).comp hgκi₁ hmapgκ
  -- its parity is zero by the boundary trace theorem
  have hM0 : embeddingOrientationParity hU₁ hM hMi ⟨0, h0U₁⟩ = 0 := by
    have htr := embeddingOrientationParity_eq_of_boundary_trace (d := 0) (f := id) (F := M) (V := univ)
      isOpen_univ hU₁ continuousOn_id (injOn_id _) hM hMi (mem_univ 0) h0U₁
      (by
        intro y hy hy0
        have hh : hC y = 0 := hy0
        have hgy : g (κ y) = (r * (1 + 0)) • L (circlePath φ₀ μ (sC y)) := by
          change G (κ y) - c = _
          rw [htrace y (hU₁U hy) hh, add_sub_cancel_left, add_zero, mul_one]
        change polar r L φ₀ μ (g (κ y)) = euclideanProductPoint 0 (id (chart y).1) 0
        rw [hgy, polar_round r L φ₀ μ hr hμ hL (sC y) 0 hy.1.2 (by norm_num), id, chart_fst]
        rfl)
      (by
        intro y hy hy0
        have hh : 0 < hC y := hy0
        change 0 < hC (polar r L φ₀ μ (g (κ y)))
        unfold polar
        rw [hC_mk]
        have := hpos y (hU₁U hy) hh
        rw [sub_pos, one_lt_div hr]
        exact this)
      (by
        intro y hy hy0
        have hh : hC y < 0 := hy0
        change hC (polar r L φ₀ μ (g (κ y))) < 0
        unfold polar
        rw [hC_mk]
        have := hneg y (hU₁U hy) hh
        rw [sub_neg, div_lt_one hr]
        exact this)
    rw [htr]
    exact embeddingOrientationParity_id isOpen_univ ⟨0, mem_univ 0⟩
  -- composition
  have hcomp₁ := embeddingOrientationParity_comp hU₁ (isOpen_polarDomain L φ₀) hgκ₁ hgκi₁
    (continuousOn_polar r L φ₀ μ) (injOn_polar r L φ₀ μ hr hμ) hmapgκ ⟨0, h0U₁⟩
  have hcomp₂ := embeddingOrientationParity_comp hU₁ isOpen_univ hκ₁ hκi₁ hg.continuousOn hgi.injOn hmapκ ⟨0, h0U₁⟩
  have hgpar : embeddingOrientationParity isOpen_univ hg.continuousOn hgi.injOn ⟨κ 0, mem_univ _⟩ = 0 := by
    have := embeddingOrientationParity_sub_const isOpen_univ G.continuous.continuousOn G.injective.injOn c
      ⟨κ 0, mem_univ _⟩
    rw [parity_homeo_zero G hK hGK] at this
    exact this
  have hcongr := embeddingOrientationParity_congr hU₁ hU hκ₁ hκi₁ hκ hκi h0U₁ h0U (Filter.EventuallyEq.refl _ _)
  change embeddingOrientationParity hU₁ hM hMi ⟨0, h0U₁⟩ = _ at hcomp₁
  rw [hM0, hcomp₂, hgpar, add_zero, hcongr] at hcomp₁
  have key := zmod2_eq_of_add_eq_zero hcomp₁.symm
  rw [key]
  congr 1
  exact Subtype.ext hw₀

/-! ### Two holes: opposite reflections -/

/-- The reflection through height `a/2`: `(s, h) ↦ (s, a - h)`. -/
def reflAt (a : ℝ) (y : Plane) : Plane := mk (sC y) (a - hC y)

theorem mk_add (s h s' h' : ℝ) : mk s h + mk s' h' = mk (s + s') (h + h') := by
  unfold mk
  rw [← map_add, Prod.mk_add_mk]
  congr 2
  ext i; fin_cases i; simp

theorem reflAt_eq (a : ℝ) (y : Plane) : reflAt a y = refl₀ y - mk 0 (-a) := by
  have h₀ : refl₀ y = mk (sC y) (-hC y) := by
    unfold refl₀ mk; rw [chart_fst]; rfl
  rw [h₀, sub_eq_add_neg]
  have hneg : -mk 0 (-a) = mk 0 a := by
    unfold mk
    rw [← map_neg, Prod.neg_mk]
    congr 2
    · ext i; fin_cases i; simp
    · ring
  rw [hneg, mk_add, add_zero]
  unfold reflAt
  congr 1
  ring

theorem continuous_reflAt (a : ℝ) : Continuous (reflAt a) := by
  have h : reflAt a = fun y => refl₀ y - mk 0 (-a) := funext (reflAt_eq a)
  rw [h]; exact continuous_refl₀.sub continuous_const

theorem injective_reflAt (a : ℝ) : Function.Injective (reflAt a) := by
  intro y z h
  rw [reflAt_eq, reflAt_eq] at h
  exact injective_refl₀ (sub_left_injective h)

theorem reflAt_zero (a : ℝ) : reflAt a 0 = mk 0 a := by
  unfold reflAt; rw [sC_zero, hC_zero, sub_zero]

/-- The reflection through any height reverses orientation. -/
theorem parity_reflAt (a : ℝ) {U : Set Plane} (hU : IsOpen U) (h0U : (0 : Plane) ∈ U) :
    embeddingOrientationParity hU (continuous_reflAt a).continuousOn (injective_reflAt a).injOn ⟨0, h0U⟩ = 1 := by
  have h1 := embeddingOrientationParity_sub_const isOpen_ball (continuous_refl₀.continuousOn.mono ball_subset_closedBall)
    injective_refl₀.injOn (mk 0 (-a)) ⟨0, mem_ball_self one_pos⟩
  rw [parity_refl₀] at h1
  have hfun : (fun y => refl₀ y - mk 0 (-a)) = reflAt a := (funext (reflAt_eq a)).symm
  have hcongr := embeddingOrientationParity_congr hU isOpen_ball (continuous_reflAt a).continuousOn
    (injective_reflAt a).injOn ((continuous_refl₀.continuousOn.mono ball_subset_closedBall).sub continuousOn_const)
    (fun y hy z hz hyz => injective_refl₀.injOn hy hz (sub_left_injective hyz)) h0U (mem_ball_self one_pos)
    (Filter.EventuallyEq.of_eq hfun.symm)
  rw [hcongr]
  exact h1

/-- **The two straightened holes have opposite reflections.** Hole `A` is charted by the chart `κB` of hole `B`
reflected through the height `a/2`; both charts satisfy the boundary hypotheses of `parity_chart_eq_parity_polar` with
the SAME circle path. Then `LA ≠ LB`. -/
theorem reflections_ne (G : Plane ≃ₜ Plane) {K : Set Plane} (hK : IsCompact K) (hGK : EqOn G id Kᶜ)
    (cA cB : Plane) (hr : 0 < r) (hμ : μ ≠ 0) (LA LB : Plane ≃ₗᵢ[ℝ] Plane)
    (hLA : ∀ v, LA (LA v) = v) (hLB : ∀ v, LB (LB v) = v)
    (κB : Plane → Plane) {W : Set Plane} (hW : IsOpen W) (hWc : IsPreconnected W) (a : ℝ)
    (h0W : (0 : Plane) ∈ W) (haW : mk 0 a ∈ W) (hκB : ContinuousOn κB W) (hκBi : InjOn κB W)
    {UA UB : Set Plane} (hUA : IsOpen UA) (h0UA : (0 : Plane) ∈ UA) (hUB : IsOpen UB) (h0UB : (0 : Plane) ∈ UB)
    (hUBW : UB ⊆ W) (hUAW : MapsTo (reflAt a) UA W)
    (htraceA : ∀ y ∈ UA, hC y = 0 → G (κB (reflAt a y)) = cA + r • LA (circlePath φ₀ μ (sC y)))
    (hposA : ∀ y ∈ UA, 0 < hC y → r < ‖G (κB (reflAt a y)) - cA‖)
    (hnegA : ∀ y ∈ UA, hC y < 0 → ‖G (κB (reflAt a y)) - cA‖ < r)
    (htraceB : ∀ y ∈ UB, hC y = 0 → G (κB y) = cB + r • LB (circlePath φ₀ μ (sC y)))
    (hposB : ∀ y ∈ UB, 0 < hC y → r < ‖G (κB y) - cB‖)
    (hnegB : ∀ y ∈ UB, hC y < 0 → ‖G (κB y) - cB‖ < r) :
    LA ≠ LB := by
  intro hAB
  subst hAB
  have hκA : ContinuousOn (fun y => κB (reflAt a y)) UA :=
    hκB.comp (continuous_reflAt a).continuousOn hUAW
  have hκAi : InjOn (fun y => κB (reflAt a y)) UA := hκBi.comp (injective_reflAt a).injOn hUAW
  have hA := parity_chart_eq_parity_polar r LA φ₀ μ G hK hGK cA hr hμ hLA _ hUA h0UA hκA hκAi htraceA hposA hnegA
  have hκB' : ContinuousOn κB UB := hκB.mono hUBW
  have hκBi' : InjOn κB UB := hκBi.mono hUBW
  have hB := parity_chart_eq_parity_polar r LA φ₀ μ G hK hGK cB hr hμ hLB _ hUB h0UB hκB' hκBi' htraceB hposB hnegB
  -- the reflected chart
  have hcomp := embeddingOrientationParity_comp hUA hW (continuous_reflAt a).continuousOn (injective_reflAt a).injOn
    hκB hκBi hUAW ⟨0, h0UA⟩
  rw [parity_reflAt a hUA h0UA] at hcomp
  have hpre := embeddingOrientationParity_eq_of_isPreconnected hW hκB hκBi hWc subset_rfl haW h0W
  have hcongrB := embeddingOrientationParity_congr hW hUB hκB hκBi hκB' hκBi' h0W h0UB (Filter.EventuallyEq.refl _ _)
  change embeddingOrientationParity hUA hκA hκAi ⟨0, h0UA⟩ = _ at hcomp
  rw [hA] at hcomp
  have hpt : (⟨reflAt a 0, hUAW h0UA⟩ : W) = ⟨mk 0 a, haW⟩ := Subtype.ext (reflAt_zero a)
  rw [hpt, hpre, hcongrB, ← hB] at hcomp
  -- p = 1 + p in ZMod 2 is impossible
  have h1 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun x => x - embeddingOrientationParity hUB hκB' hκBi' ⟨0, h0UB⟩) hcomp
    simp only [sub_self, add_sub_cancel_right] at this
    exact this.symm
  exact absurd h1 (by decide)

end Poincare4D.PlanarOrient
