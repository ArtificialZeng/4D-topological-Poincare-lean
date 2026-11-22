import WhiteheadSpanningDisk
import DesignDatum

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

/-- The same original spanning map before quotienting its angle by the period. -/
def liftedSpan (p : ℝ × ℝ) : ℝ × ℂ := (p.1,(p.2 : ℂ) * WI p.1)

def projectLift (x : ℝ × ℂ) : Real.Angle × ℂ := ((x.1 : Real.Angle),x.2)

def shiftPeriod (x : ℝ × ℂ) : ℝ × ℂ := (x.1 + 2 * π,x.2)

theorem projectLift_liftedSpan (p : ℝ × ℝ) : projectLift (liftedSpan p) = spanMap p := rfl

theorem projectLift_shiftPeriod (x : ℝ × ℂ) : projectLift (shiftPeriod x) = projectLift x := by
  apply Prod.ext
  · change ((x.1 + 2 * π : ℝ) : Real.Angle) = (x.1 : Real.Angle)
    rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  · rfl

theorem continuous_liftedSpan : Continuous liftedSpan :=
  continuous_fst.prodMk ((Complex.continuous_ofReal.comp continuous_snd).mul
    (continuous_WI.comp continuous_fst))

/-- The lift is injective on the whole source plane by the exact original
re+im read, so in particular on the original compact capsule. -/
theorem injective_liftedSpan : Function.Injective liftedSpan := by
  intro p q h
  have h1 : p.1 = q.1 := congrArg (fun x : ℝ × ℂ => x.1) h
  have h2 := congrArg (fun x : ℝ × ℂ => x.2.re + x.2.im) h
  change ((p.2 : ℂ) * WI p.1).re + ((p.2 : ℂ) * WI p.1).im =
    ((q.2 : ℂ) * WI q.1).re + ((q.2 : ℂ) * WI q.1).im at h2
  rw [re_add_im_mul_WI, re_add_im_mul_WI] at h2
  exact Prod.ext h1 (by linarith)

theorem isCompact_spanDomain : IsCompact spanDomain := by
  have hc : Continuous spanCap := continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
  have hclosed : IsClosed spanDomain :=
    (isClosed_le continuous_snd.abs continuous_const).inter
      ((isClosed_le (continuous_const.sub (hc.comp continuous_snd)) continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const.add (hc.comp continuous_snd))))
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
  intro p hp
  exact ⟨spanDomain_bounds hp,abs_le.mp (mem_spanDomain.mp hp).1⟩

theorem isClosedEmbedding_liftedSpan_capsule :
    IsClosedEmbedding (fun p : spanDomain => liftedSpan p.val) := by
  let : CompactSpace spanDomain := isCompact_iff_compactSpace.mp isCompact_spanDomain
  exact (continuous_liftedSpan.comp continuous_subtype_val).isClosedEmbedding
    (injective_liftedSpan.comp Subtype.val_injective)

def claspLiftPoint : ℝ × ℂ := (2 * π - 1 / 8,0)

/-- Positive-period adjacency meets the original lifted disk only at the
translated left hook. The other clasp endpoint has the opposite order. -/
theorem liftedSpan_inter_nextEdge :
    (liftedSpan '' spanDomain) ∩ (shiftPeriod '' (liftedSpan '' spanEdge)) =
      {claspLiftPoint} := by
  ext x
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,⟨_,⟨q,hq,rfl⟩,he⟩⟩
    have hf : q.1 + 2 * π = p.1 := congrArg Prod.fst he
    have hm : spanMap p = spanMap q := by
      rw [← projectLift_liftedSpan, ← projectLift_liftedSpan, ← he, projectLift_shiftPeriod]
    rcases (spanMap_eq_iff hp (mem_spanEdge.mp hq).1).mp hm with h | ⟨r, hr, h | h⟩
    · rw [h] at hf
      linarith [Real.pi_pos]
    · rw [h.1,h.2] at hf
      simp only at hf
      linarith [Real.pi_pos]
    · have hqe : (r,(0 : ℝ)) ∈ spanEdge := h.1 ▸ hq
      have hr' := eq_of_clasp_mem_spanEdge hr hqe
      rw [mem_singleton_iff,h.2,hr']
      change ((-(1/8) + 2 * π : ℝ),(0 : ℂ) * WI _) = (2 * π - 1 / 8,0)
      rw [zero_mul]
      exact Prod.ext (by ring) rfl
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    have hl := clasp_lower_end
    let p : ℝ × ℝ := (-(1 / 8) + 2 * π,0)
    let q : ℝ × ℝ := (-(1 / 8),0)
    have he : liftedSpan p = claspLiftPoint := by
      apply Prod.ext
      · change -(1 / 8) + 2 * π = 2 * π - 1 / 8
        ring
      · simp [liftedSpan,p,claspLiftPoint]
    have hs : shiftPeriod (liftedSpan q) = liftedSpan p := by
      simp [shiftPeriod,liftedSpan,p,q]
    exact ⟨⟨p,spanInner_subset hl.2,he⟩,⟨liftedSpan q,⟨q,hl.1,rfl⟩,hs.trans he⟩⟩

/-- A rectangular patch of the actual lifted disk around the clasp lies
in the real plane and uses the full local tangential coordinates. -/
theorem liftedSpan_highSheet (s t : ℝ) (hs : |s - (2 * π - 1 / 8)| < 1 / 32)
    (ht : |t| < 1 / 2) :
    (s,t) ∈ spanInner ∧ liftedSpan (s,t) = (s,((t / 4 : ℝ) : ℂ)) := by
  have hπ := pi_gt'
  have h := abs_lt.mp hs
  have hcap := spanCap_nonneg t
  refine ⟨mem_spanInner.mpr ⟨by linarith, ?_, ?_⟩,?_⟩
  · unfold spanA
    linarith
  · unfold spanB
    linarith
  · change (s,(t : ℂ) * WI s) = (s,((t / 4 : ℝ) : ℂ))
    rw [WI_of_ge (by linarith), lq]
    push_cast
    congr 1
    ring

/-- The actual translated left hook, using the capsule parameter (t). -/
def shiftedLeftHook (t : ℝ) : ℝ × ℂ :=
  shiftPeriod (liftedSpan (spanA - spanCap t,t))

theorem shiftedLeftHook_mem (t : ℝ) (ht : |t| ≤ 1) :
    shiftedLeftHook t ∈ shiftPeriod '' (liftedSpan '' spanEdge) := by
  have hπ := pi_gt'
  have hc := spanCap_nonneg t
  refine ⟨_,⟨_,mem_spanEdge.mpr ⟨mem_spanDomain.mpr ⟨ht,le_rfl,?_⟩,?_⟩,rfl⟩,rfl⟩
  · change spanA - spanCap t ≤ spanB + spanCap t
    unfold spanA spanB
    linarith
  · intro h
    exact (lt_irrefl _) (mem_spanInner.mp h).2.1

theorem shiftedLeftHook_formula (t : ℝ) :
    shiftedLeftHook t = (spanA - spanCap t + 2 * π, ((t / 4 : ℝ) : ℂ) * Complex.I) := by
  have hW : WI (spanA - spanCap t) = liq := by
    apply WI_of_le
    unfold spanA
    linarith [spanCap_nonneg t]
  change (spanA - spanCap t + 2 * π,(t : ℂ) * WI (spanA - spanCap t)) = _
  rw [hW,liq]
  push_cast
  congr 1
  ring

theorem shiftedLeftHook_zero : shiftedLeftHook 0 = claspLiftPoint := by
  rw [shiftedLeftHook_formula,spanCap_zero]
  simp [spanA,spanD,claspLiftPoint]
  ring

theorem shiftedLeftHook_im_derivative :
    HasDerivAt (fun t : ℝ => (shiftedLeftHook t).2.im) (1 / 4) 0 := by
  have h : (fun t : ℝ => (shiftedLeftHook t).2.im) = fun t : ℝ => t / 4 := by
    funext t
    rw [shiftedLeftHook_formula]
    simp [Complex.mul_im]
  rw [h]
  exact (hasDerivAt_id (0 : ℝ)).div_const 4

theorem shiftedLeftHook_original {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    projectLift (shiftedLeftHook (Real.sin (φB σ))) = tubeChart ((σ : Real.Angle),0) := by
  rw [shiftedLeftHook,projectLift_shiftPeriod,projectLift_liftedSpan,tubeChart_zero_hookB h1 h2]

/-- Both signed prototypes use this same core, with disk conjugation for
the mirror; the prescribed zero-framing twist acts trivially at normal zero. -/
theorem projected_liftedEdge_signed (b : Bool) :
    (fun x : ℝ × ℂ => ((x.1 : Real.Angle),if b then (starRingEnd ℂ) x.2 else x.2)) ''
        (liftedSpan '' spanEdge) =
      range (fun u : Real.Angle =>
        let a : Parameters := (u,⟨0,mem_closedBall_self (by norm_num)⟩)
        ((signedTubeParam₀ b a).1,((signedTubeParam₀ b a).2 : ℂ))) := by
  let m : Real.Angle × ℂ → Real.Angle × ℂ :=
    fun x => (x.1,if b then (starRingEnd ℂ) x.2 else x.2)
  change (fun x => m (projectLift x)) '' (liftedSpan '' spanEdge) = _
  rw [← image_image m projectLift, image_image projectLift liftedSpan]
  change m '' (spanMap '' spanEdge) = _
  rw [spanMap_image_spanEdge, ← range_comp]
  congr 1
  funext u
  let a : Parameters := (u,⟨0,mem_closedBall_self (by norm_num)⟩)
  cases b
  · simpa [m,a,Function.comp_def] using (prototypeTube_holds.1 a).symm
  · simpa [m,a,Function.comp_def] using (prototypeTube_holds.2 a).symm

end Poincare4D.ActualDesignDatum
