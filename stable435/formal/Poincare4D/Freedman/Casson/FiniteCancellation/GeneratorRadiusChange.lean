import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideRibbon
import Poincare4D.ExplicitProtectedTube
import Poincare4D.GlobalPlumbingInwardCollar
import Poincare4D.SolidTorusCoordinates
import DifferentialGeometry.Topology.Attachment.Homeomorph
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

/-! Actual relative radius change for the literal generator tube. The
ambient map will be supported in the larger protected inward tube collar,
so every point of the complete retained outer marking is fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorRadiusChange
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GlobalPlumbingBoundaryDefs GlobalPlumbingInwardHeight
open LocalPlumbingInwardCollar (Time zeroTime)

private theorem continuous_stretch {Z : Type*} [TopologicalSpace Z]
    (d c : Z → ℝ) (v : Z → Plane) (hd : Continuous d) (hc : Continuous c)
    (hv : Continuous v) (hp : ∀z,0<d z) :
    Continuous (fun z => radialStretch (d z) (c z) (v z)) := by
  unfold radialStretch
  exact ((hd.add (hc.mul ((hd.max hv.norm).sub hd))).div
    (hd.max hv.norm) (fun z => (lt_of_lt_of_le (hp z) (le_max_left _ _)).ne')).smul hv

private theorem stretch_one {d : ℝ} (hd : 0<d) (z : Plane) : radialStretch d 1 z = z := by
  have hm : max d ‖z‖ ≠ 0 := (lt_of_lt_of_le hd (le_max_left _ _)).ne'
  have he : d+1*(max d ‖z‖-d)=max d ‖z‖ := by ring
  simp only [radialStretch,he,div_self hm,one_smul]

variable {δ S : ℝ}

def ratio (δ : ℝ) (q : Ioo (0 : ℝ) S) : ℝ := (q : ℝ)/δ
def slope (δ : ℝ) (q : Ioo (0 : ℝ) S) : ℝ := (S-(q : ℝ))/(S-δ)

private theorem ratio_pos (hδ : 0<δ) (q : Ioo (0 : ℝ) S) : 0<ratio δ q :=
  div_pos q.property.1 hδ
private theorem slope_pos (hδS : δ<S) (q : Ioo (0 : ℝ) S) : 0<slope δ q :=
  div_pos (sub_pos.mpr q.property.2) (sub_pos.mpr hδS)

/-- The whole-plane radial homeomorphism is linear on the entire delta
ball and is exactly identity outside S; both interpolation corners are
implemented by already proved radial-stretch homeomorphisms. -/
def normalHomeomorph (hδ : 0<δ) (hδS : δ<S) (q : Ioo (0 : ℝ) S) : Plane ≃ₜ Plane :=
  ((Homeomorph.smulOfNeZero (ratio δ q) (ratio_pos hδ q).ne').trans
    (radialStretchHomeomorph (q : ℝ) (slope δ q / ratio δ q) q.property.1
      (div_pos (slope_pos hδS q) (ratio_pos hδ q)))).trans
    (radialStretchHomeomorph S (slope δ q)⁻¹ (hδ.trans hδS) (inv_pos.mpr (slope_pos hδS q)))

theorem normalHomeomorph_inner (hδ : 0<δ) (hδS : δ<S)
    (q : Ioo (0 : ℝ) S) {z : Plane} (hz : ‖z‖≤δ) :
    normalHomeomorph hδ hδS q z = ratio δ q • z := by
  have hn : ‖ratio δ q • z‖≤(q : ℝ) := by
    rw [norm_smul,Real.norm_of_nonneg (ratio_pos hδ q).le]
    have hh := mul_le_mul_of_nonneg_left hz (ratio_pos hδ q).le
    have he : ratio δ q * δ = (q : ℝ) := div_mul_cancel₀ _ hδ.ne'
    exact hh.trans_eq he
  change radialStretch S (slope δ q)⁻¹
    (radialStretch (q : ℝ) (slope δ q / ratio δ q) (ratio δ q • z)) = _
  rw [radialStretch_of_norm_le q.property.1 hn,
    radialStretch_of_norm_le (hδ.trans hδS) (hn.trans q.property.2.le)]

theorem normalHomeomorph_outer (hδ : 0<δ) (hδS : δ<S)
    (q : Ioo (0 : ℝ) S) {z : Plane} (hz : S≤‖z‖) :
    normalHomeomorph hδ hδS q z = z := by
  let c := ratio δ q
  let b := slope δ q
  have hc : 0<c := ratio_pos hδ q
  have hb : 0<b := slope_pos hδS q
  have hS : 0<S := hδ.trans hδS
  have hm : 0<‖z‖ := hS.trans_le hz
  have hcδ : c*δ=(q : ℝ) := div_mul_cancel₀ _ hδ.ne'
  have hbS : b*(S-δ)=S-(q : ℝ) := div_mul_cancel₀ _ (sub_pos.mpr hδS).ne'
  have hn : ‖c • z‖=c*‖z‖ := by rw [norm_smul,Real.norm_of_nonneg hc.le]
  have hnq : (q : ℝ)≤‖c • z‖ := by
    rw [hn,← hcδ]
    exact mul_le_mul_of_nonneg_left (hδS.le.trans hz) hc.le
  let A : ℝ := (q : ℝ)+b*(‖z‖-δ)
  have hAeq : (q : ℝ)+(b/c)*(c*‖z‖-(q : ℝ))=A := by
    dsimp [A]
    rw [← hcδ]
    field_simp
  have hAS : S≤A := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hz δ) hb.le
    dsimp [A]
    linarith [hbS]
  have hA : 0<A := hS.trans_le hAS
  have hnorm : ‖radialStretch (q : ℝ) (b/c) (c • z)‖=A := by
    rw [norm_radialStretch_of_le_norm q.property.1 (div_pos hb hc) hnq,hn,hAeq]
  have hnum : S+b⁻¹*(A-S)=‖z‖ := by
    have he : A-S=b*(‖z‖-S) := by dsimp [A]; nlinarith [hbS]
    rw [he,inv_mul_cancel_left₀ hb.ne']
    ring
  change radialStretch S b⁻¹ (radialStretch (q : ℝ) (b/c) (c • z)) = z
  have hlarge : S≤‖radialStretch (q : ℝ) (b/c) (c • z)‖ := by rw [hnorm]; exact hAS
  rw [radialStretch_of_le_norm hlarge,hnorm,hnum,
    radialStretch_of_le_norm hnq,hn,hAeq,smul_smul,smul_smul]
  have he : (‖z‖/A)*(A/(c*‖z‖))*c=1 := by field_simp
  rw [he,one_smul]

theorem normalHomeomorph_identity (hδ : 0<δ) (hδS : δ<S) :
    normalHomeomorph hδ hδS ⟨δ,hδ,hδS⟩ = Homeomorph.refl Plane := by
  apply Homeomorph.ext
  intro z
  have hc : ratio δ (⟨δ,hδ,hδS⟩ : Ioo (0 : ℝ) S)=1 := div_self hδ.ne'
  have hb : slope δ (⟨δ,hδ,hδS⟩ : Ioo (0 : ℝ) S)=1 := div_self (sub_pos.mpr hδS).ne'
  change radialStretch S (slope δ (⟨δ,hδ,hδS⟩ : Ioo (0 : ℝ) S))⁻¹
    (radialStretch δ (slope δ (⟨δ,hδ,hδS⟩ : Ioo (0 : ℝ) S) /
      ratio δ (⟨δ,hδ,hδS⟩ : Ioo (0 : ℝ) S))
      (ratio δ (⟨δ,hδ,hδS⟩ : Ioo (0 : ℝ) S) • z)) = z
  rw [hc,hb,div_one,inv_one,one_smul,stretch_one hδ,stretch_one (hδ.trans hδS)]

/-- Joint continuity includes the varying radial break point at q. -/
theorem continuous_normalHomeomorph (hδ : 0<δ) (hδS : δ<S) :
    Continuous (fun p : Plane × Ioo (0 : ℝ) S => normalHomeomorph hδ hδS p.2 p.1) := by
  have hq : Continuous (fun p : Plane × Ioo (0 : ℝ) S => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hc : Continuous (fun p : Plane × Ioo (0 : ℝ) S => ratio δ p.2) := hq.div_const δ
  have hb : Continuous (fun p : Plane × Ioo (0 : ℝ) S => slope δ p.2) :=
    (continuous_const.sub hq).div_const (S-δ)
  change Continuous (fun p : Plane × Ioo (0 : ℝ) S => radialStretch S (slope δ p.2)⁻¹
    (radialStretch (p.2 : ℝ) (slope δ p.2/ratio δ p.2) (ratio δ p.2 • p.1)))
  exact continuous_stretch _ _ _ continuous_const
    (hb.inv₀ (fun p => (slope_pos hδS p.2).ne'))
    (continuous_stretch _ _ _ hq (hb.div hc (fun p => (ratio_pos hδ p.2).ne'))
      (hc.smul continuous_fst) (fun p => p.2.property.1))
    (fun _ => hδ.trans hδS)

theorem continuous_normalHomeomorph_symm (hδ : 0<δ) (hδS : δ<S) :
    Continuous (fun p : Plane × Ioo (0 : ℝ) S => (normalHomeomorph hδ hδS p.2).symm p.1) := by
  have hq : Continuous (fun p : Plane × Ioo (0 : ℝ) S => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hc : Continuous (fun p : Plane × Ioo (0 : ℝ) S => ratio δ p.2) := hq.div_const δ
  have hb : Continuous (fun p : Plane × Ioo (0 : ℝ) S => slope δ p.2) :=
    (continuous_const.sub hq).div_const (S-δ)
  change Continuous (fun p : Plane × Ioo (0 : ℝ) S => (ratio δ p.2)⁻¹ •
    radialStretch (p.2 : ℝ) (slope δ p.2/ratio δ p.2)⁻¹
      (radialStretch S ((slope δ p.2)⁻¹)⁻¹ p.1))
  apply (hc.inv₀ (fun p => (ratio_pos hδ p.2).ne')).smul
  apply continuous_stretch _ _ _ hq
    ((hb.div hc (fun p => (ratio_pos hδ p.2).ne')).inv₀
      (fun p => (div_pos (slope_pos hδS p.2) (ratio_pos hδ p.2)).ne'))
    (continuous_stretch _ _ _ continuous_const
      ((hb.inv₀ (fun p => (slope_pos hδS p.2).ne')).inv₀
        (fun p => (inv_pos.mpr (slope_pos hδS p.2)).ne'))
      continuous_fst (fun _ => hδ.trans hδS))
    (fun p => p.2.property.1)


variable {ρ : ℝ}

def timeWeight (t : Time) : ℝ := max 0 (1-2*(t : ℝ))
def timeRadius (δ ρ : ℝ) (t : Time) : ℝ := δ+(ρ-δ)*timeWeight t

private theorem timeWeight_bounds (t : Time) : 0≤timeWeight t ∧ timeWeight t≤1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [t.property.1])⟩

private theorem timeRadius_bounds (_hρ : 0<ρ) (hρδ : ρ≤δ) (t : Time) :
    ρ≤timeRadius δ ρ t ∧ timeRadius δ ρ t≤δ := by
  have hh := timeWeight_bounds t
  dsimp [timeRadius]
  constructor <;> nlinarith

def timeParameter (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S) (t : Time) : Ioo (0 : ℝ) S :=
  ⟨timeRadius δ ρ t,hρ.trans_le (timeRadius_bounds hρ hρδ t).1,
    (timeRadius_bounds hρ hρδ t).2.trans_lt hδS⟩

private theorem continuous_timeParameter (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S) :
    Continuous (timeParameter hρ hρδ hδS) := by
  apply Continuous.subtype_mk
  unfold timeRadius timeWeight
  fun_prop

private theorem timeParameter_zero (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S) :
    (timeParameter hρ hρδ hδS zeroTime : ℝ)=ρ := by
  norm_num [timeParameter,timeRadius,timeWeight,zeroTime]

private theorem timeParameter_late (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (t : Time) (ht : 1/2≤(t : ℝ)) : (timeParameter hρ hρδ hδS t : ℝ)=δ := by
  have hh : max (0 : ℝ) (1-2*(t : ℝ))=0 := max_eq_left (by linarith)
  simp only [timeParameter,timeRadius,timeWeight,hh,mul_zero,add_zero]

private theorem preserves_ball {R : ℝ} (hSR : S<R) (e : Plane ≃ₜ Plane)
    (he : ∀z,S≤‖z‖→e z=z) {z : Plane} (hz : ‖z‖<R) : ‖e z‖<R := by
  by_contra hnot
  have hy : R≤‖e z‖ := le_of_not_gt hnot
  have hfix := he (e z) (hSR.le.trans hy)
  have heq : z=e z := e.injective hfix.symm
  rw [← heq] at hy
  exact (not_le_of_gt hz) hy

abbrev TubeDomain (negative : Bool) := loopCircle × ball (0 : Plane) (ExplicitProtectedTube.radius negative)
abbrev AmbientDomain (negative : Bool) := TubeDomain negative × Time

def tubeSide (negative : Bool) (p : TubeDomain negative) : GlobalPlumbingInwardCollar.Side negative :=
  ⟨(ExplicitProtectedTube.interiorTube negative p : Space negative),
    (ExplicitProtectedTube.interiorTube negative p).property,
    ExplicitProtectedTube.tube_avoids_collar negative
      (p.1,⟨p.2,ball_subset_closedBall p.2.property⟩)⟩

theorem isOpenEmbedding_tubeSide (negative : Bool) : IsOpenEmbedding (tubeSide negative) := by
  have hf := ExplicitProtectedTube.isOpenEmbedding_interiorTube negative
  refine ⟨?_,?_⟩
  · have he : IsEmbedding (fun p : TubeDomain negative =>
        (ExplicitProtectedTube.interiorTube negative p : Space negative)) :=
      (isClosed_boundarySet negative).isClosedEmbedding_subtypeVal.isEmbedding.comp hf.isEmbedding
    exact he.codRestrict (sideBoundary negative) (fun p => (tubeSide negative p).property)
  · let c : GlobalPlumbingInwardCollar.Side negative → BoundarySpace negative :=
      fun p => ⟨p.val,p.property.1⟩
    have hc : Continuous c := continuous_subtype_val.subtype_mk _
    have he : range (tubeSide negative) = c ⁻¹' range (ExplicitProtectedTube.interiorTube negative) := by
      ext p
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨q,rfl⟩
      · rintro ⟨q,hq⟩
        exact ⟨q,Subtype.ext (congrArg (fun x : BoundarySpace negative => (x : Space negative)) hq)⟩
    rw [he]
    exact hf.isOpen_range.preimage hc

/-- A true four-dimensional ambient collar chart, with its entire range
disjoint from the compact outer collar. -/
def ambientTubeChart (negative : Bool) : AmbientDomain negative → Space negative :=
  fun p => GlobalPlumbingInwardCollar.collarToSpace negative (tubeSide negative p.1,p.2)

theorem isOpenEmbedding_ambientTubeChart (negative : Bool) :
    IsOpenEmbedding (ambientTubeChart negative) :=
  (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative).comp
    ((isOpenEmbedding_tubeSide negative).prodMap IsOpenEmbedding.id)

theorem ambientTubeChart_zero (negative : Bool) (p : TubeDomain negative) :
    ambientTubeChart negative (p,zeroTime) = (ExplicitProtectedTube.interiorTube negative p : Space negative) :=
  GlobalPlumbingInwardCollar.collarToSpace_zero negative (tubeSide negative p)

theorem ambientTubeChart_avoids_collar (negative : Bool) (p : AmbientDomain negative) :
    ambientTubeChart negative p ∉ range (GlobalPlumbingCollar.collar negative) := by
  exact fun h => (GlobalPlumbingInwardCollar.collar negative (tubeSide negative p.1,p.2)).property (Or.inr h)

theorem outerMark_not_mem_chart (negative : Bool) (a : OuterTorus) :
    outerMark negative a ∉ range (ambientTubeChart negative) := by
  rintro ⟨p,hp⟩
  have ha : outerMark negative a ∈ range (GlobalPlumbingCollar.collar negative) :=
    ⟨(a,0),GlobalPlumbingCollar.collar_zero negative a⟩
  exact ambientTubeChart_avoids_collar negative p (hp.symm ▸ ha)


def coordinateHomeomorph (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) : AmbientDomain negative ≃ₜ AmbientDomain negative where
  toFun p := ((p.1.1,⟨normalHomeomorph (hρ.trans_le hρδ) hδS
      (timeParameter hρ hρδ hδS p.2) (p.1.2 : Plane),mem_ball_zero_iff.mpr
        (preserves_ball hSR _ (fun z hz => normalHomeomorph_outer (hρ.trans_le hρδ) hδS _ hz)
          (mem_ball_zero_iff.mp p.1.2.property))⟩),p.2)
  invFun p := ((p.1.1,⟨(normalHomeomorph (hρ.trans_le hρδ) hδS
      (timeParameter hρ hρδ hδS p.2)).symm (p.1.2 : Plane),mem_ball_zero_iff.mpr (by
        apply preserves_ball hSR _ ?_ (mem_ball_zero_iff.mp p.1.2.property)
        intro z hz
        apply (normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS p.2)).injective
        rw [Homeomorph.apply_symm_apply,normalHomeomorph_outer (hρ.trans_le hρδ) hδS _ hz])⟩),p.2)
  left_inv p := Prod.ext (Prod.ext rfl (Subtype.ext
    ((normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS p.2)).symm_apply_apply _))) rfl
  right_inv p := Prod.ext (Prod.ext rfl (Subtype.ext
    ((normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS p.2)).apply_symm_apply _))) rfl
  continuous_toFun := by
    let F : AmbientDomain negative → Plane × Ioo (0 : ℝ) S :=
      fun p => ((p.1.2 : Plane),timeParameter hρ hρδ hδS p.2)
    have hF : Continuous F :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_timeParameter hρ hρδ hδS).comp continuous_snd)
    have hc : Continuous (fun p : AmbientDomain negative =>
        normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS p.2) (p.1.2 : Plane)) :=
      Continuous.comp (f := F) (continuous_normalHomeomorph (hρ.trans_le hρδ) hδS) hF
    exact ((continuous_fst.comp continuous_fst).prodMk (hc.subtype_mk _)).prodMk continuous_snd
  continuous_invFun := by
    let F : AmbientDomain negative → Plane × Ioo (0 : ℝ) S :=
      fun p => ((p.1.2 : Plane),timeParameter hρ hρδ hδS p.2)
    have hF : Continuous F :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_timeParameter hρ hρδ hδS).comp continuous_snd)
    have hc : Continuous (fun p : AmbientDomain negative =>
        (normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS p.2)).symm (p.1.2 : Plane)) :=
      Continuous.comp (f := F) (continuous_normalHomeomorph_symm (hρ.trans_le hρδ) hδS) hF
    exact ((continuous_fst.comp continuous_fst).prodMk (hc.subtype_mk _)).prodMk continuous_snd

abbrev SupportParameters (S : ℝ) := (loopCircle × closedBall (0 : Plane) S) × Icc (0 : ℝ) (1/2)

def supportMap (negative : Bool) (hSR : S<ExplicitProtectedTube.radius negative)
    (p : SupportParameters S) : AmbientDomain negative :=
  ((p.1.1,⟨p.1.2,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.1.2.property).trans_lt hSR)⟩),
    ⟨p.2,p.2.property.1,p.2.property.2.trans_lt (by norm_num)⟩)

private theorem continuous_supportMap (negative : Bool) (hSR : S<ExplicitProtectedTube.radius negative) :
    Continuous (supportMap negative hSR) :=
  ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).subtype_mk _)).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

private theorem coordinateHomeomorph_fixed (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (p : AmbientDomain negative)
    (hp : p∉range (supportMap negative hSR)) : coordinateHomeomorph negative hρ hρδ hδS hSR p=p := by
  refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
  change normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS p.2) (p.1.2 : Plane) = _
  by_cases hn : ‖(p.1.2 : Plane)‖≤S
  · have ht : 1/2<(p.2 : ℝ) := by
      by_contra hnot
      have hh : (p.2 : ℝ)≤1/2 := le_of_not_gt hnot
      apply hp
      exact ⟨((p.1.1,⟨p.1.2,mem_closedBall_zero_iff.mpr hn⟩),⟨p.2,p.2.property.1,hh⟩),rfl⟩
    have hq : timeParameter hρ hρδ hδS p.2 =
        (⟨δ,hρ.trans_le hρδ,hδS⟩ : Ioo (0 : ℝ) S) :=
      Subtype.ext (timeParameter_late hρ hρδ hδS p.2 ht.le)
    rw [hq,normalHomeomorph_identity]
    rfl
  · exact normalHomeomorph_outer (hρ.trans_le hρδ) hδS _ (le_of_not_ge hn)

/-- The normal radial change actually extends over the original whole
parent, fixes its ENTIRE outer marking, and retains the whole collar-chart
formula. No ambient-extension or framing conclusion is assumed. -/
theorem exists_parentHomeomorph (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) :
    ∃ H : Space negative ≃ₜ Space negative,
      (∀p : AmbientDomain negative,H (ambientTubeChart negative p) =
        ambientTubeChart negative (coordinateHomeomorph negative hρ hρδ hδS hSR p)) ∧
      (∀a : OuterTorus,H (outerMark negative a)=outerMark negative a) := by
  have hK : IsCompact (range (supportMap negative hSR)) :=
    isCompact_range (continuous_supportMap negative hSR)
  obtain ⟨H,hH,hfix,_⟩ := exists_homeomorph_extension_of_isOpenEmbedding
    (isOpenEmbedding_ambientTubeChart negative)
    (coordinateHomeomorph negative hρ hρδ hδS hSR) hK
    (coordinateHomeomorph_fixed negative hρ hρδ hδS hSR)
  refine ⟨H,hH,?_⟩
  intro a
  apply hfix
  rintro ⟨p,_,hp⟩
  exact outerMark_not_mem_chart negative a ⟨p,hp⟩


def parentHomeomorph (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) : Space negative ≃ₜ Space negative :=
  (exists_parentHomeomorph negative hρ hρδ hδS hSR).choose

theorem parentHomeomorph_chart (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (p : AmbientDomain negative) :
    parentHomeomorph negative hρ hρδ hδS hSR (ambientTubeChart negative p) =
      ambientTubeChart negative (coordinateHomeomorph negative hρ hρδ hδS hSR p) :=
  (exists_parentHomeomorph negative hρ hρδ hδS hSR).choose_spec.1 p

theorem parentHomeomorph_outerMark (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (a : OuterTorus) :
    parentHomeomorph negative hρ hρδ hδS hSR (outerMark negative a)=outerMark negative a :=
  (exists_parentHomeomorph negative hρ hρδ hδS hSR).choose_spec.2 a

/-- The actual literal periodic tube, with its complete normal disk
restricted to r. -/
def restrictedTube (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative)
    (p : loopCircle × closedBall (0 : Plane) r) : Space negative :=
  (ExplicitProtectedTube.tube negative (p.1,Set.inclusion (closedBall_subset_closedBall hr.le) p.2) : Space negative)

/-- Whole solid-torus equality, including both disk boundary and center.
The normal factor is the positive real rho/delta, with no angular twist. -/
theorem parentHomeomorph_tube (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (p : loopCircle × closedBall (0 : Plane) δ) :
    parentHomeomorph negative hρ hρδ hδS hSR (restrictedTube negative (hδS.trans hSR) p) =
      restrictedTube negative ((hρδ.trans_lt hδS).trans hSR)
        (p.1,BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ p.2) := by
  let u : ball (0 : Plane) (ExplicitProtectedTube.radius negative) :=
    ⟨p.2,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.property).trans_lt (hδS.trans hSR))⟩
  let v : ball (0 : Plane) (ExplicitProtectedTube.radius negative) :=
    ⟨BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ p.2,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp
        (BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ p.2).property).trans_lt
          ((hρδ.trans_lt hδS).trans hSR))⟩
  let y : AmbientDomain negative := ((p.1,u),zeroTime)
  have he : coordinateHomeomorph negative hρ hρδ hδS hSR y = ((p.1,v),zeroTime) := by
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
    change normalHomeomorph (hρ.trans_le hρδ) hδS (timeParameter hρ hρδ hδS zeroTime) (p.2 : Plane) =
      (ρ/δ) • (p.2 : Plane)
    rw [normalHomeomorph_inner (hρ.trans_le hρδ) hδS _ (mem_closedBall_zero_iff.mp p.2.property)]
    simp only [ratio,timeParameter_zero]
  calc
    parentHomeomorph negative hρ hρδ hδS hSR (restrictedTube negative (hδS.trans hSR) p) =
        parentHomeomorph negative hρ hρδ hδS hSR (ambientTubeChart negative y) :=
      congrArg _ (ambientTubeChart_zero negative (p.1,u)).symm
    _ = ambientTubeChart negative (coordinateHomeomorph negative hρ hρδ hδS hSR y) :=
      parentHomeomorph_chart negative hρ hρδ hδS hSR y
    _ = ambientTubeChart negative ((p.1,v),zeroTime) := congrArg _ he
    _ = restrictedTube negative ((hρδ.trans_lt hδS).trans hSR)
        (p.1,BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ p.2) :=
      ambientTubeChart_zero negative (p.1,v)

abbrev HandleDisk := closedBall (0 : Plane) 1

def handleAttach (r : ℝ) (p : loopCircle × closedBall (0 : Plane) r) :
    HandleDisk × closedBall (0 : Plane) r :=
  (⟨(AddCircle.homeomorphCircle one_ne_zero p.1 : Circle),by simp⟩,p.2)

abbrev Filled (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) :=
  AdjunctionSpace (handleAttach r) (restrictedTube negative hr)

/-- The SAME actual filling at delta is homeomorphic to the smaller
rho filling. This is a full quotient homeomorphism, not a homotopy or a
comparison of center circles. -/
def filledHomeomorph (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) :
    Filled negative (hδS.trans hSR) ≃ₜ Filled negative ((hρδ.trans_lt hδS).trans hSR) :=
  adjunctionHomeomorph (handleAttach δ) (restrictedTube negative (hδS.trans hSR))
    (handleAttach ρ) (restrictedTube negative ((hρδ.trans_lt hδS).trans hSR))
    ((Equiv.refl loopCircle).prodCongr (BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ).toEquiv)
    ((Homeomorph.refl HandleDisk).prodCongr (BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ))
    (parentHomeomorph negative hρ hρδ hδS hSR) (fun _ => rfl)
    (parentHomeomorph_tube negative hρ hρδ hδS hSR)

theorem filledHomeomorph_child (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (z : HandleDisk) (w : closedBall (0 : Plane) δ) :
    filledHomeomorph negative hρ hρδ hδS hSR
      (adjunctionCell (handleAttach δ) (restrictedTube negative (hδS.trans hSR)) (z,w)) =
      adjunctionCell (handleAttach ρ) (restrictedTube negative ((hρδ.trans_lt hδS).trans hSR))
        (z,BoundaryTubeMarking.diskScale δ ρ (hρ.trans_le hρδ) hρ w) := rfl

theorem filledHomeomorph_parent (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (x : Space negative) :
    filledHomeomorph negative hρ hρδ hδS hSR
      (adjunctionLower (i := handleAttach δ) (restrictedTube negative (hδS.trans hSR)) x) =
      adjunctionLower (i := handleAttach ρ) (restrictedTube negative ((hρδ.trans_lt hδS).trans hSR))
        (parentHomeomorph negative hρ hρδ hδS hSR x) := rfl

/-- Every parameter of the whole original retained outer marking is
unchanged by the complete filling comparison. -/
theorem filledHomeomorph_outerMark (negative : Bool) (hρ : 0<ρ) (hρδ : ρ≤δ) (hδS : δ<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (a : OuterTorus) :
    filledHomeomorph negative hρ hρδ hδS hSR
      (adjunctionLower (i := handleAttach δ) (restrictedTube negative (hδS.trans hSR)) (outerMark negative a)) =
      adjunctionLower (i := handleAttach ρ) (restrictedTube negative ((hρδ.trans_lt hδS).trans hSR))
        (outerMark negative a) := by
  rw [filledHomeomorph_parent,parentHomeomorph_outerMark]


def smallRadius (δ : ℝ) : ℝ := min δ GeneratorOutsideRibbon.radius / 2

theorem smallRadius_pos (hδ : 0<δ) : 0<smallRadius δ :=
  half_pos (lt_min hδ GeneratorOutsideRibbon.radius_pos)

theorem smallRadius_lt (hδ : 0<δ) : smallRadius δ<δ :=
  ((half_lt_self (lt_min hδ GeneratorOutsideRibbon.radius_pos))).trans_le (min_le_left _ _)

theorem smallRadius_lt_ribbon (hδ : 0<δ) : smallRadius δ<GeneratorOutsideRibbon.radius :=
  ((half_lt_self (lt_min hδ GeneratorOutsideRibbon.radius_pos))).trans_le (min_le_right _ _)

/-- Actual application at a rigorously small planar-strip radius. The
original entire outer torus is fixed under the resulting whole-filling
homeomorphism; no equality of a germ and the fixed attaching radius is used. -/
def smallFilledHomeomorph (negative : Bool) (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius negative) :
    Filled negative hδR ≃ₜ Filled negative ((smallRadius_lt hδ).trans hδR) :=
  filledHomeomorph negative (smallRadius_pos hδ) (smallRadius_lt hδ).le
    (show δ<(δ+ExplicitProtectedTube.radius negative)/2 by linarith)
    (show (δ+ExplicitProtectedTube.radius negative)/2<ExplicitProtectedTube.radius negative by linarith)

theorem smallFilledHomeomorph_outerMark (negative : Bool) (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius negative) (a : OuterTorus) :
    smallFilledHomeomorph negative hδ hδR
      (adjunctionLower (i := handleAttach δ) (restrictedTube negative hδR) (outerMark negative a)) =
      adjunctionLower (i := handleAttach (smallRadius δ))
        (restrictedTube negative ((smallRadius_lt hδ).trans hδR)) (outerMark negative a) :=
  filledHomeomorph_outerMark negative (smallRadius_pos hδ) (smallRadius_lt hδ).le
    (show δ<(δ+ExplicitProtectedTube.radius negative)/2 by linarith)
    (show (δ+ExplicitProtectedTube.radius negative)/2<ExplicitProtectedTube.radius negative by linarith) a

end Poincare4D.CoreFramedTubeBridge.GeneratorRadiusChange
