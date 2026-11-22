import TriadR5CylinderCharts
import TriadR5ProductSmooth
import H2NModelBridge
import E1AAtlas

/-! T4(b), short-slab model: smooth manifold-with-boundary structure on the closed
unit 4-ball `Ball4`, and all three `CollaredFace`s on `Ball4 × unitInterval`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open DifferentialGeometry.Topology TriadContractR5
open CompactTriadInterface (Corner5 triadModel CollaredFace)

abbrev Ball4 : Type := Metric.closedBall (0 : Euclidean4) 1
abbrev BallCyl : Type := Ball4 × unitInterval

private structure BallLocalChart (x : Ball4) where
  chart : OpenPartialHomeomorph Ball4 (EuclideanHalfSpace 4)
  center : x ∈ chart.source
  domain : Set Euclidean4
  open_domain : IsOpen domain
  forward : Euclidean4 → Euclidean4
  forward_smooth : ContDiffOn ℝ ∞ forward domain
  source_in : ∀ y ∈ chart.source, y.val ∈ domain
  forward_eq : ∀ y ∈ chart.source, forward y.val = (𝓡∂ 4) (chart y)
  inverse_smooth : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,Euclidean4) ∞ (fun z => (chart.symm z).val) chart.target

private def tailSq (w : Euclidean4) : ℝ := ∑ j : Fin 3, (w j.succ) ^ 2

private theorem norm_sq_eq_head_add_tail (w : Euclidean4) :
    ‖w‖ ^ 2 = (w 0) ^ 2 + tailSq w := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]; simp [tailSq,Real.norm_eq_abs,sq_abs]

private theorem tailSq_contDiff : ContDiff ℝ ∞ tailSq :=
  ContDiff.sum fun j _ => (EuclideanSpace.proj (𝕜 := ℝ) (j.succ : Fin 4)).contDiff.pow 2

private def coordRotLin (k : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) : Euclidean4 ≃ₗ[ℝ] Euclidean4 where
  toFun v := toLp 2 (fun i : Fin 4 => σ * v (Equiv.swap 0 k i))
  invFun v := toLp 2 (fun i : Fin 4 => σ * v (Equiv.swap 0 k i))
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]
  left_inv v := by ext i; dsimp; rw [← mul_assoc,hσ,one_mul,Equiv.swap_apply_self]
  right_inv v := by ext i; dsimp; rw [← mul_assoc,hσ,one_mul,Equiv.swap_apply_self]

private def coordRotL (k : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) : Euclidean4 ≃L[ℝ] Euclidean4 :=
  (coordRotLin k σ hσ).toContinuousLinearEquiv

private theorem coordRotL_apply (k : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) (v : Euclidean4) (i : Fin 4) :
    (coordRotL k σ hσ v) i = σ * v (Equiv.swap 0 k i) := rfl

private theorem coordRotL_invol (k : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) (v : Euclidean4) :
    coordRotL k σ hσ (coordRotL k σ hσ v) = v := (coordRotLin k σ hσ).left_inv v

private theorem coordRotL_norm (k : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) (v : Euclidean4) :
    ‖coordRotL k σ hσ v‖ = ‖v‖ := by
  have hsq : ‖coordRotL k σ hσ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin 4, ‖(coordRotL k σ hσ v) i‖ ^ 2 = ‖v (Equiv.swap 0 k i)‖ ^ 2 := by
      intro i; rw [coordRotL_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,mul_pow]; nlinarith
    simp_rw [h1]; exact Equiv.sum_comp (Equiv.swap 0 k) (fun i => ‖v i‖ ^ 2)
  nlinarith [norm_nonneg (coordRotL k σ hσ v),norm_nonneg v]

private def headVec (a : ℝ) (w : Euclidean4) : Euclidean4 :=
  toLp 2 (Fin.cons a (fun j : Fin 3 => w j.succ))

private theorem headVec_zero (a : ℝ) (w : Euclidean4) : (headVec a w) 0 = a := rfl
private theorem headVec_tailSq (a : ℝ) (w : Euclidean4) : tailSq (headVec a w) = tailSq w := rfl

private theorem headVec_contDiffOn {f : Euclidean4 → ℝ} {g : Euclidean4 → Euclidean4}
    {s : Set Euclidean4} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => headVec (f x) (g x)) s := by
  rw [contDiffOn_piLp]; intro i
  refine Fin.cases hf (fun j => (EuclideanSpace.proj (𝕜 := ℝ) (j.succ : Fin 4)).contDiff.comp_contDiffOn hg) i

private def ballInteriorChart (x : Ball4) (hx : ‖x.val‖ < 1) : BallLocalChart x := by
  let e0 : Euclidean4 := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ∀ v : Euclidean4, ‖v‖ < 1 → 0 ≤ (v + e0) 0 := fun v hv => by
    have h0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
    have h1 : (v + e0) 0 = v 0 + 1 := by simp [e0]
    linarith [(abs_le.1 (h0.trans hv.le)).1]
  let toF : Ball4 → EuclideanHalfSpace 4 := fun y =>
    if h : ‖y.val‖ < 1 then ⟨y.val + e0,he0 y.val h⟩ else ⟨0,le_rfl⟩
  let invF : EuclideanHalfSpace 4 → Ball4 := fun z =>
    if h : ‖z.val - e0‖ ≤ 1 then ⟨z.val - e0,mem_closedBall_zero_iff.2 h⟩ else ⟨0,by simp⟩
  have htoF : ∀ y : Ball4, ‖y.val‖ < 1 → (toF y).val = y.val + e0 := fun y hy => by
    dsimp only [toF]; rw [dite_eq_left hy]
  have hinvF : ∀ z : EuclideanHalfSpace 4, ‖z.val - e0‖ ≤ 1 → (invF z).val = z.val - e0 := fun z hz => by
    dsimp only [invF]; rw [dite_eq_left hz]
  let c : OpenPartialHomeomorph Ball4 (EuclideanHalfSpace 4) :=
    { toFun := toF
      invFun := invF
      source := {y : Ball4 | ‖y.val‖ < 1}
      target := {z : EuclideanHalfSpace 4 | ‖z.val - e0‖ < 1}
      map_source' := fun y hy => by
        change ‖(toF y).val - e0‖ < 1; rw [htoF y hy,add_sub_cancel_right]; exact hy
      map_target' := fun z hz => by
        change ‖(invF z).val‖ < 1; rw [hinvF z (le_of_lt hz)]; exact hz
      left_inv' := fun y hy => by
        apply Subtype.ext; have h1 : ‖(toF y).val - e0‖ ≤ 1 := by rw [htoF y hy,add_sub_cancel_right]; exact le_of_lt hy
        rw [hinvF (toF y) h1,htoF y hy,add_sub_cancel_right]
      right_inv' := fun z hz => by
        apply Subtype.ext; have h1 : ‖(invF z).val‖ < 1 := by rw [hinvF z (le_of_lt hz)]; exact hz
        rw [htoF (invF z) h1,hinvF z (le_of_lt hz),sub_add_cancel]
      open_source := isOpen_lt continuous_subtype_val.norm continuous_const
      open_target := isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
      continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((continuous_subtype_val.add continuous_const).continuousOn.congr fun y hy => htoF y hy)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((continuous_subtype_val.sub continuous_const).continuousOn.congr fun z hz => hinvF z (le_of_lt hz)) }
  exact ⟨c,hx,Metric.ball 0 1,Metric.isOpen_ball,fun v => v + e0,
    (contDiff_id.add contDiff_const).contDiffOn,fun y hy => mem_ball_zero_iff.2 (show ‖y.val‖ < 1 from hy),
    fun y hy => (htoF y hy).symm,
    (((contDiff_id.sub contDiff_const).contMDiff.comp (𝓡∂ 4).contMDiff).contMDiffOn).congr
      fun z hz => hinvF z (le_of_lt hz)⟩

private def ballBoundaryChart (x : Ball4) (hx : ‖x.val‖ = 1) : BallLocalChart x := by
  have hkEx : ∃ k : Fin 4, x.val k ≠ 0 := by
    by_contra! h; have : x.val = 0 := by ext i; exact h i
    simp [this] at hx
  let k := Classical.choose hkEx
  have hk : x.val k ≠ 0 := Classical.choose_spec hkEx
  let σ : ℝ := if 0 < x.val k then 1 else -1
  have hσ : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
  let R := coordRotL k σ hσ
  have hRx : 0 < (R x.val) 0 := by
    rw [coordRotL_apply,Equiv.swap_apply_left]; dsimp [σ]
    split_ifs with h
    · linarith
    · have : x.val k < 0 := lt_of_le_of_ne (not_lt.1 h) hk; linarith
  let fwd : Euclidean4 → Euclidean4 := fun v =>
    headVec (Real.sqrt (1 - tailSq (R v)) - (R v) 0) (R v)
  let invA : Euclidean4 → Euclidean4 := fun z =>
    R (headVec (Real.sqrt (1 - tailSq z) - z 0) z)
  have hmem_src : ∀ y : Ball4, 0 < (R y.val) 0 →
      tailSq (R y.val) < 1 ∧ 0 ≤ (fwd y.val) 0 ∧ (fwd y.val) 0 < Real.sqrt (1 - tailSq (R y.val)) := by
    intro y hy
    have hny : ‖R y.val‖ ≤ 1 := by rw [coordRotL_norm]; exact mem_closedBall_zero_iff.1 y.property
    have hsq := norm_sq_eq_head_add_tail (R y.val)
    have hle1 : (R y.val 0) ^ 2 + tailSq (R y.val) ≤ 1 := by nlinarith [norm_nonneg (R y.val)]
    have ht1 : tailSq (R y.val) < 1 := by nlinarith [sq_pos_of_pos hy]
    have hle_s : (R y.val) 0 ≤ Real.sqrt (1 - tailSq (R y.val)) := by
      rw [← Real.sqrt_sq hy.le]; exact Real.sqrt_le_sqrt (by linarith)
    exact ⟨ht1,by change 0 ≤ Real.sqrt (1 - tailSq (R y.val)) - (R y.val) 0; linarith,
      by change Real.sqrt (1 - tailSq (R y.val)) - (R y.val) 0 < _; linarith⟩
  have hmem_tgt : ∀ z : EuclideanHalfSpace 4, tailSq z.val < 1 → z.val 0 < Real.sqrt (1 - tailSq z.val) →
      ‖invA z.val‖ ≤ 1 ∧ 0 < (R (invA z.val)) 0 := by
    intro z ht hz
    have hRinv : R (invA z.val) = headVec (Real.sqrt (1 - tailSq z.val) - z.val 0) z.val :=
      coordRotL_invol k σ hσ _
    have hw0 : 0 < Real.sqrt (1 - tailSq z.val) - z.val 0 := sub_pos.2 hz
    have hw1 : Real.sqrt (1 - tailSq z.val) - z.val 0 ≤ Real.sqrt (1 - tailSq z.val) :=
      sub_le_self _ z.property
    have hsq : ‖invA z.val‖ ^ 2 ≤ 1 := by
      rw [← coordRotL_norm k σ hσ (invA z.val),hRinv,norm_sq_eq_head_add_tail,headVec_tailSq]
      have hhd : (headVec (Real.sqrt (1 - tailSq z.val) - z.val 0) z.val) 0 =
          Real.sqrt (1 - tailSq z.val) - z.val 0 := rfl
      rw [hhd]
      have h2 : (Real.sqrt (1 - tailSq z.val) - z.val 0) ^ 2 ≤ (Real.sqrt (1 - tailSq z.val)) ^ 2 :=
        sq_le_sq' (by linarith) hw1
      rw [Real.sq_sqrt (by linarith)] at h2; linarith
    refine ⟨by nlinarith [norm_nonneg (invA z.val)],?_⟩
    rw [hRinv]; exact hw0
  let toF : Ball4 → EuclideanHalfSpace 4 := fun y =>
    if h : 0 < (R y.val) 0 then ⟨fwd y.val,(hmem_src y h).2.1⟩ else ⟨0,le_rfl⟩
  let invF : EuclideanHalfSpace 4 → Ball4 := fun z =>
    if h : tailSq z.val < 1 ∧ z.val 0 < Real.sqrt (1 - tailSq z.val) then
      ⟨invA z.val,mem_closedBall_zero_iff.2 (hmem_tgt z h.1 h.2).1⟩ else ⟨0,by simp⟩
  have htoF : ∀ y : Ball4, 0 < (R y.val) 0 → (toF y).val = fwd y.val := fun y hy => by
    dsimp only [toF]; rw [dite_eq_left hy]
  have hinvF : ∀ z : EuclideanHalfSpace 4, tailSq z.val < 1 ∧ z.val 0 < Real.sqrt (1 - tailSq z.val) →
      (invF z).val = invA z.val := fun z hz => by
    dsimp only [invF]; rw [dite_eq_left hz]
  have hsqrt_sm : ∀ s : Set Euclidean4, (∀ v ∈ s, tailSq v < 1) →
      ContDiffOn ℝ ∞ (fun v => Real.sqrt (1 - tailSq v)) s := fun s hs v hv =>
    (ContDiffAt.sqrt (contDiffAt_const.sub tailSq_contDiff.contDiffAt) (by linarith [hs v hv])).contDiffWithinAt
  have hfwd_sm : ContDiffOn ℝ ∞ fwd {v : Euclidean4 | tailSq (R v) < 1} :=
    headVec_contDiffOn (((hsqrt_sm {v | tailSq v < 1} fun _ h => h).comp R.contDiff.contDiffOn
      (fun _ h => h)).sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp R.contDiff).contDiffOn)
      R.contDiff.contDiffOn
  have hinv_sm : ContDiffOn ℝ ∞ invA {v : Euclidean4 | tailSq v < 1} :=
    R.contDiff.comp_contDiffOn (headVec_contDiffOn ((hsqrt_sm _ fun _ h => h).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn) contDiff_id.contDiffOn)
  let c : OpenPartialHomeomorph Ball4 (EuclideanHalfSpace 4) :=
    { toFun := toF
      invFun := invF
      source := {y : Ball4 | 0 < (R y.val) 0}
      target := {z : EuclideanHalfSpace 4 | tailSq z.val < 1 ∧ z.val 0 < Real.sqrt (1 - tailSq z.val)}
      map_source' := fun y hy => by
        have hm := hmem_src y hy; change tailSq (toF y).val < 1 ∧ (toF y).val 0 < Real.sqrt (1 - tailSq (toF y).val)
        rw [htoF y hy]; exact ⟨by simpa [fwd,headVec_tailSq] using hm.1,by simpa [fwd,headVec_tailSq] using hm.2.2⟩
      map_target' := fun z hz => by
        change 0 < (R (invF z).val) 0; rw [hinvF z hz]; exact (hmem_tgt z hz.1 hz.2).2
      left_inv' := fun y hy => by
        have hm := hmem_src y hy; apply Subtype.ext
        have htg : tailSq (toF y).val < 1 ∧ (toF y).val 0 < Real.sqrt (1 - tailSq (toF y).val) := by
          rw [htoF y hy]; exact ⟨by simpa [fwd,headVec_tailSq] using hm.1,by simpa [fwd,headVec_tailSq] using hm.2.2⟩
        rw [hinvF (toF y) htg,htoF y hy]; dsimp only [invA,fwd]; rw [headVec_tailSq,headVec_zero]
        have hhd : headVec (Real.sqrt (1 - tailSq (R y.val)) - (Real.sqrt (1 - tailSq (R y.val)) - (R y.val) 0))
            (headVec (Real.sqrt (1 - tailSq (R y.val)) - (R y.val) 0) (R y.val)) = R y.val := by
          ext i; refine Fin.cases ?_ (fun j => rfl) i
          rw [headVec_zero]; ring
        rw [hhd,coordRotL_invol]
      right_inv' := fun z hz => by
        have hm := hmem_tgt z hz.1 hz.2; apply Subtype.ext
        have htg : 0 < (R (invF z).val) 0 := by rw [hinvF z hz]; exact hm.2
        rw [htoF (invF z) htg,hinvF z hz]; dsimp only [fwd,invA]
        rw [coordRotL_invol,headVec_tailSq,headVec_zero]
        ext i; refine Fin.cases ?_ (fun j => rfl) i
        rw [headVec_zero]; ring
      open_source := isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp R.continuous).comp continuous_subtype_val)
      open_target := (isOpen_lt (tailSq_contDiff.continuous.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val)
          (Real.continuous_sqrt.comp (continuous_const.sub (tailSq_contDiff.continuous.comp continuous_subtype_val))))
      continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((hfwd_sm.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => (hmem_src y hy).1).congr
          fun y hy => htoF y hy)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((hinv_sm.continuousOn.comp continuous_subtype_val.continuousOn fun z hz => hz.1).congr
          fun z hz => hinvF z hz) }
  exact ⟨c,hRx,{v : Euclidean4 | tailSq (R v) < 1},
    isOpen_lt (tailSq_contDiff.continuous.comp R.continuous) continuous_const,
    fwd,hfwd_sm,fun y hy => (hmem_src y hy).1,fun y hy => (htoF y hy).symm,
    (hinv_sm.contMDiffOn.comp (𝓡∂ 4).contMDiff.contMDiffOn (fun z hz => hz.1)).congr fun z hz => hinvF z hz⟩

private def ballChartAt (x : Ball4) : BallLocalChart x :=
  if h : ‖x.val‖ < 1 then ballInteriorChart x h
  else ballBoundaryChart x (le_antisymm (mem_closedBall_zero_iff.1 x.property) (not_lt.1 h))

instance ballChartedSpace : ChartedSpace (EuclideanHalfSpace 4) Ball4 where
  atlas := range fun x => (ballChartAt x).chart
  chartAt x := (ballChartAt x).chart
  mem_chart_source x := (ballChartAt x).center
  chart_mem_atlas x := mem_range_self x

instance ballIsManifold : IsManifold (𝓡∂ 4) ∞ Ball4 := by
  apply isManifold_of_contDiffOn (𝓡∂ 4) ∞ Ball4
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let A := ballChartAt x; let B := ballChartAt y
  have hcomp := B.forward_smooth.contMDiffOn.comp (A.inverse_smooth.mono inter_subset_left)
    (fun z hz => B.source_in (A.chart.symm z) hz.2)
  have hr : MapsTo (B.forward ∘ fun z => (A.chart.symm z).val)
      (A.chart.symm.trans B.chart).source (range (𝓡∂ 4)) := fun z hz => by
    change B.forward (A.chart.symm z).val ∈ range (𝓡∂ 4)
    rw [B.forward_eq (A.chart.symm z) hz.2]; exact mem_range_self _
  exact DifferentialGeometry.Manifold.RegularLevel.contDiffOn_of_contMDiffOn_modelSpace (𝓡∂ 4)
    (((𝓡∂ 4).contMDiffOn_symm.comp hcomp hr).congr fun z hz => by
      change B.chart (A.chart.symm z) = (𝓡∂ 4).symm (B.forward (A.chart.symm z).val)
      rw [B.forward_eq (A.chart.symm z) hz.2]; exact ((𝓡∂ 4).left_inv _).symm)

theorem ballVal_smooth : ContMDiff (𝓡∂ 4) 𝓘(ℝ,Euclidean4) ∞ (Subtype.val : Ball4 → Euclidean4) := by
  intro x
  have he := (contMDiffOn_chart (I := 𝓡∂ 4) (n := ∞) (x := x)).contMDiffAt
    ((ballChartAt x).chart.open_source.mem_nhds (ballChartAt x).center)
  have hi := (ballChartAt x).inverse_smooth.contMDiffAt
    ((ballChartAt x).chart.open_target.mem_nhds ((ballChartAt x).chart.map_source (ballChartAt x).center))
  exact (hi.comp x he).congr_of_eventuallyEq (Filter.mem_of_superset
    ((ballChartAt x).chart.open_source.mem_nhds (ballChartAt x).center)
    fun y hy => congrArg Subtype.val ((ballChartAt x).chart.left_inv hy).symm)

theorem ballVal_tangent (x : Ball4) :
    Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,Euclidean4) (Subtype.val : Ball4 → Euclidean4) x) := by
  let c := ballChartAt x
  have hf := (c.forward_smooth.contDiffAt (c.open_domain.mem_nhds (c.source_in x c.center))).differentiableAt (by simp)
  have hv := (ballVal_smooth x).mdifferentiableAt (by simp)
  have heq : c.forward ∘ (Subtype.val : Ball4 → Euclidean4) =ᶠ[𝓝 x] extChartAt (𝓡∂ 4) x :=
    Filter.mem_of_superset (c.chart.open_source.mem_nhds c.center) fun y hy => c.forward_eq y hy
  have h := mfderiv_comp (I := 𝓡∂ 4) (I' := 𝓘(ℝ,Euclidean4)) (I'' := 𝓘(ℝ,Euclidean4)) x hf.mdifferentiableAt hv
  rw [heq.mfderiv_eq,mfderiv_extChartAt_self] at h
  intro a b hab
  have h' := congrArg (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) c.forward x.val) hab
  change ((mfderiv _ _ c.forward x.val).comp (mfderiv _ _ Subtype.val x)) a =
    ((mfderiv _ _ c.forward x.val).comp (mfderiv _ _ Subtype.val x)) b at h'
  rwa [← h] at h'

theorem ball_contMDiffAt_of_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → Ball4} {m : M} (hc : ContinuousAt f m)
    (hf : ContMDiffAt I 𝓘(ℝ,Euclidean4) ∞ (fun x => (f x).val) m) :
    ContMDiffAt I (𝓡∂ 4) ∞ f m := by
  let c := ballChartAt (f m)
  rw [contMDiffAt_iff_target]
  refine ⟨hc,?_⟩
  have hcf : ContMDiffAt I 𝓘(ℝ,Euclidean4) ∞ (c.forward ∘ fun x => (f x).val) m :=
    (c.forward_smooth.contMDiffOn.contMDiffAt (c.open_domain.mem_nhds (c.source_in _ c.center))).comp m hf
  exact hcf.congr_of_eventuallyEq (Filter.mem_of_superset
    (hc.eventually (c.chart.open_source.mem_nhds c.center)) fun y hy => (c.forward_eq (f y) hy).symm)

end Poincare4D.H2N
