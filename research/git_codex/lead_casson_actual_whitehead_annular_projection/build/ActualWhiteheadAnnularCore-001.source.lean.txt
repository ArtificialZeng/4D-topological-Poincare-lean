import ActualWhiteheadAnnularProjection
import ActualBoundaryPsi

noncomputable section
set_option autoImplicit false
open Set Function Topology Real Metric

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀ injective_signedTubeParam₀)

/-- With the old parameter retained, conjugation makes the signed mirror.
The diagram is read in the corresponding reflected normal coordinate. -/
def annularMirror (b : Bool) (x : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (x.1,if b then (starRingEnd ℂ) x.2 else x.2)

theorem annularMirror_involutive (b : Bool) : Involutive (annularMirror b) := by
  intro x
  rcases x with ⟨r,z⟩
  cases b <;> simp [annularMirror]

theorem continuous_annularMirror (b : Bool) : Continuous (annularMirror b) := by
  cases b
  · exact continuous_fst.prodMk continuous_snd
  · exact continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)

def annularSignedProjection (b : Bool) : (Real.Angle × ℂ) → Real.Angle × ℝ :=
  annularProjection ∘ annularMirror b

theorem continuous_annularSignedProjection (b : Bool) : Continuous (annularSignedProjection b) :=
  continuous_annularProjection.comp (continuous_annularMirror b)

def annularSignedEdge (b : Bool) : (ℝ × ℝ) → Real.Angle × ℂ := annularMirror b ∘ spanMap

def annularZeroTubeParameter (u : Real.Angle) : Parameters :=
  (u,⟨0,mem_closedBall_self (by norm_num)⟩)

def annularSignedCore (b : Bool) (u : Real.Angle) : Real.Angle × ℂ :=
  let p := signedTubeParam₀ b (annularZeroTubeParameter u)
  (p.1,(p.2 : ℂ))

def annularProjectedCore (b : Bool) : Real.Angle → Real.Angle × ℝ :=
  annularSignedProjection b ∘ annularSignedCore b

theorem annularSignedCore_injective (b : Bool) : Injective (annularSignedCore b) := by
  intro u v h
  have h₁ := congrArg (fun x : Real.Angle × ℂ => x.1) h
  have h₂ := congrArg (fun x : Real.Angle × ℂ => x.2) h
  let a := annularZeroTubeParameter u
  let c := annularZeroTubeParameter v
  change (signedTubeParam₀ b a).1 = (signedTubeParam₀ b c).1 at h₁
  change ((signedTubeParam₀ b a).2 : ℂ) = ((signedTubeParam₀ b c).2 : ℂ) at h₂
  have he : signedTubeParam₀ b a = signedTubeParam₀ b c := Prod.ext h₁ (Subtype.ext h₂)
  have hs : a = c := injective_signedTubeParam₀ b he
  exact congrArg (fun x : Parameters => x.1) hs

theorem continuous_annularSignedCore (b : Bool) : Continuous (annularSignedCore b) := by
  have hP : Continuous (annularZeroTubeParameter : Real.Angle → Parameters) :=
    continuous_id.prodMk continuous_const
  exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).comp
    ((continuous_signedTubeParam₀ b).comp hP)

theorem annular_signedEdge_range (b : Bool) :
    annularSignedEdge b '' spanEdge = range (annularSignedCore b) := by
  have h := projected_liftedEdge_signed b
  change (annularMirror b ∘ projectLift) '' (liftedSpan '' spanEdge) =
      range (annularSignedCore b) at h
  rw [image_image] at h
  exact h

theorem annular_signedEdge_projection (b : Bool) (p : ℝ × ℝ) :
    annularSignedProjection b (annularSignedEdge b p) = annularEdgeRead p := by
  change annularProjection (annularMirror b (annularMirror b (spanMap p))) = annularProjection (spanMap p)
  rw [annularMirror_involutive]

theorem annular_cross_depth_read (b : Bool) (u : ℝ) :
    ((annularSignedEdge b (annularLowSource u)).2).im = (if b then -u else u)/4 ∧
    ((annularSignedEdge b (annularHighSource u)).2).im = 0 := by
  have hLow : WI annularCrossPhase = liq :=
    WI_of_le (by linarith [annularCrossPhase_mem.2])
  have hHigh : WI (annularCrossPhase+2*π) = lq :=
    WI_of_ge (by linarith [annularCrossPhase_mem.1,pi_gt'])
  cases b
  · change (((u:ℂ)*WI annularCrossPhase).im) = u/4 ∧
      ((((u/2:ℝ):ℂ)*WI (annularCrossPhase+2*π)).im) = 0
    rw [hLow,hHigh,Complex.im_ofReal_mul,Complex.im_ofReal_mul,liq_im_eq,lq_im_eq]
    constructor <;> ring
  · change ((starRingEnd ℂ ((u:ℂ)*WI annularCrossPhase)).im) = -u/4 ∧
      ((starRingEnd ℂ ((((u/2:ℝ):ℂ)*WI (annularCrossPhase+2*π)))).im) = 0
    rw [hLow,hHigh,Complex.conj_im,Complex.conj_im,Complex.im_ofReal_mul,
      Complex.im_ofReal_mul,liq_im_eq,lq_im_eq]
    constructor <;> ring

def annularCrossPoint (u : ℝ) : Real.Angle × ℝ := ((annularCrossPhase : Real.Angle),u/8)

/-- The distinct physical preimages and exact original heights at each
projected crossing of the actual signed tube's normal-zero curve. -/
theorem original_annular_core_cross_witness (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    ∃ s t : Real.Angle, s ≠ t ∧
      annularSignedCore b s = annularSignedEdge b (annularLowSource u) ∧
      annularSignedCore b t = annularSignedEdge b (annularHighSource u) ∧
      annularProjectedCore b s = annularCrossPoint u ∧ annularProjectedCore b t = annularCrossPoint u ∧
      ((annularSignedCore b s).2).im = (if b then -u else u)/4 ∧
      ((annularSignedCore b t).2).im = 0 := by
  obtain ⟨hl,hh⟩ := annular_cross_source_mem hu
  obtain ⟨s,hS⟩ := (annular_signedEdge_range b) ▸
    (show annularSignedEdge b (annularLowSource u) ∈ annularSignedEdge b '' spanEdge from ⟨_,hl,rfl⟩)
  obtain ⟨t,hT⟩ := (annular_signedEdge_range b) ▸
    (show annularSignedEdge b (annularHighSource u) ∈ annularSignedEdge b '' spanEdge from ⟨_,hh,rfl⟩)
  obtain ⟨hL,hH⟩ := annular_cross_depth_read b u
  have hsN : s ≠ t := by
    intro h
    have he := congrArg (fun x : Real.Angle × ℂ => x.2.im) (hS.symm.trans ((congrArg (annularSignedCore b) h).trans hT))
    rw [hL,hH] at he
    rcases hu with rfl | rfl <;> cases b <;> norm_num at he
  refine ⟨s,t,hsN,hS,hT,?_,?_,?_,?_⟩
  · change annularSignedProjection b (annularSignedCore b s) = _
    rw [hS,annular_signedEdge_projection]
    exact (annular_cross_point_read u).1
  · change annularSignedProjection b (annularSignedCore b t) = _
    rw [hT,annular_signedEdge_projection]
    exact (annular_cross_point_read u).2
  · rw [hS,hL]
  · rw [hT,hH]

/-- Exactly two projected points have multiple original source phases. -/
theorem original_annular_core_double_points (b : Bool) :
    {x : Real.Angle × ℝ | ∃ s t : Real.Angle, s ≠ t ∧
      annularProjectedCore b s = x ∧ annularProjectedCore b t = x} =
        {annularCrossPoint 1,annularCrossPoint (-1)} := by
  ext x
  constructor
  · rintro ⟨s,t,hst,hs,ht⟩
    have hXs : annularSignedCore b s ∈ annularSignedEdge b '' spanEdge :=
      (annular_signedEdge_range b).symm ▸ mem_range_self s
    have hXt : annularSignedCore b t ∈ annularSignedEdge b '' spanEdge :=
      (annular_signedEdge_range b).symm ▸ mem_range_self t
    obtain ⟨p,hp,hP⟩ := hXs
    obtain ⟨q,hq,hQ⟩ := hXt
    have hpX : annularEdgeRead p = x :=
      (annular_signedEdge_projection b p).symm.trans
        ((congrArg (annularSignedProjection b) hP).trans hs)
    have hqX : annularEdgeRead q = x :=
      (annular_signedEdge_projection b q).symm.trans
        ((congrArg (annularSignedProjection b) hQ).trans ht)
    rcases (original_annular_edge_eq_iff hp hq).mp (hpX.trans hqX.symm) with h | ⟨u,hu,he⟩
    · exact (hst (annularSignedCore_injective b (hP.symm.trans ((congrArg (annularSignedEdge b) h).trans hQ)))).elim
    · have hx : x = annularCrossPoint u := by
        rcases he with ⟨h,_⟩ | ⟨h,_⟩
        · exact hpX.symm.trans ((congrArg annularEdgeRead h).trans (annular_cross_point_read u).1)
        · exact hqX.symm.trans ((congrArg annularEdgeRead h).trans (annular_cross_point_read u).1)
      rcases hu with rfl | rfl <;> simp [hx]
  · intro hx
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · obtain ⟨s,t,h,_,_,hS,hT,_,_⟩ := original_annular_core_cross_witness b (u := 1) (Or.inl rfl)
      exact ⟨s,t,h,hS,hT⟩
    · obtain ⟨s,t,h,_,_,hS,hT,_,_⟩ := original_annular_core_cross_witness b (u := -1) (Or.inr rfl)
      exact ⟨s,t,h,hS,hT⟩

end Poincare4D.ActualDesignDatum
