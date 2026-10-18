import Poincare4D.Freedman.Casson.FiniteCancellation.MatchedPageProduct
import Poincare4D.Freedman.Casson.FiniteCancellation.OuterMobius

/-! A non-collapsing transverse strip over the WHOLE original outer
annulus, matching the single parent action at its inner boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorSeifertSurface
open GeneratorOutsideSurface Round7ActualUncutBoundary

abbrev OuterTime := Icc (-1/2:ℝ) (1/2)

def outerAngle (a : OuterTime) : ℝ := 2*Real.arctan (a:ℝ)

def outerStrip (negative : Bool) : C(OuterTime × OuterCircle × unitInterval,BoundarySpace negative) where
  toFun p := outerBoundary negative (p.2.1,⟨normalRadius •
    (outerMobius (p.2.2:ℝ) (p.1:ℝ)*(surfacePhase negative (outerBase p.2.1):Plane)),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
        norm_mul,Circle.norm_coe,mul_one]
      exact mul_le_of_le_one_right (by norm_num : (0:ℝ)≤normalRadius)
        (norm_outerMobius_le_one (abs_le.mpr ⟨by linarith [p.2.2.property.1],p.2.2.property.2⟩)
          (abs_le.mpr ⟨by linarith [p.1.property.1],by linarith [p.1.property.2]⟩))⟩)
  continuous_toFun := by
    apply (outerBoundary negative).continuous.comp
    apply Continuous.prodMk (continuous_fst.comp continuous_snd)
    apply Continuous.subtype_mk
    have hm : Continuous (fun p : OuterTime×OuterCircle×unitInterval =>
        outerMobius (p.2.2:ℝ) (p.1:ℝ)) := continuous_outerMobius.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp continuous_fst))
    have hb : Continuous outerBase :=
      (continuous_outerMarkOutside.comp (continuous_id.prodMk continuous_const)).fst
    exact (hm.mul ((continuous_subtype_val.comp (surfacePhase negative).continuous).comp
      (hb.comp (continuous_fst.comp continuous_snd)))).const_smul normalRadius

theorem boundaryAction_outerBoundary (negative : Bool) (v : ℝ) (p : OuterTorus) :
    boundaryAction negative (v,outerBoundary negative p)=
      outerBoundary negative (p.1,⟨(Circle.exp v:Plane)*(p.2:Plane),by
        simpa only [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul] using p.2.property⟩) := by
  apply Subtype.ext
  exact parentAction_outside negative v (outerMarkOutside p)

theorem outerAnnulus_mem_surfaceSet_iff (negative : Bool) (p : OuterCircle×unitInterval) :
    (outerAnnulus negative p:Space negative)∈surfaceSet negative ↔ p.2=1 := by
  change ((p.2:ℝ) • (normalRadius • (surfacePhase negative (outerBase p.1):Plane))=
    normalRadius • (surfacePhase negative (outerBase p.1):Plane)) ↔ _
  have hn : ‖normalRadius • (surfacePhase negative (outerBase p.1):Plane)‖=normalRadius := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one]
  constructor
  · intro h
    have hnorm:=congrArg norm h
    rw [norm_smul,Real.norm_of_nonneg p.2.property.1,hn] at hnorm
    norm_num [normalRadius] at hnorm
    exact hnorm
  · intro h
    rw [h]
    exact one_smul _ _

theorem outerStrip_zero (negative : Bool) (p : OuterCircle×unitInterval) :
    outerStrip negative (⟨0,by constructor <;> norm_num⟩,p)=outerAnnulus negative p := by
  apply Subtype.ext
  apply congrArg (outerMark negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalRadius • (outerMobius (p.2:ℝ) 0*_)=_
    rw [outerMobius_zero]
    simp only [Complex.real_smul]
    ring

theorem outerStrip_one (negative : Bool) (a : OuterTime) (z : OuterCircle) :
    outerStrip negative (a,z,1)=boundaryAction negative (outerAngle a,outerAnnulus negative (z,1)) := by
  rw [show outerAnnulus negative (z,1)=outerBoundary negative
    (z,⟨normalRadius • (surfacePhase negative (outerBase z):Plane),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
        Circle.norm_coe,mul_one]⟩) from by
      apply Subtype.ext
      apply congrArg (outerMark negative)
      apply Prod.ext
      · rfl
      · apply Subtype.ext; exact one_smul _ _]
  rw [boundaryAction_outerBoundary]
  apply Subtype.ext
  apply congrArg (outerMark negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalRadius • (outerMobius 1 (a:ℝ)*_)=_
    rw [outerMobius_one]
    simp only [outerAngle,Complex.real_smul]
    ring

theorem outerMobius_norm_eq_one_iff {t a : ℝ} (ht : 0≤t) (ht1 : t≤1) (ha : |a|<1) :
    ‖outerMobius t a‖=1 ↔ t=1 := by
  have ha2 : a^2<1 := by nlinarith [abs_lt.mp ha]
  constructor
  · intro h
    have hn:=normSq_outerMobius t a
    rw [Complex.normSq_eq_norm_sq,h,one_pow] at hn
    have hd : 0<1+a^2*t^2 := by positivity
    have he : 1+a^2*t^2=t^2+a^2 := by simpa only [one_mul] using (eq_div_iff hd.ne').mp hn
    have hm : (1-t^2)*(1-a^2)=0 := by nlinarith [he]
    have ht2 : t^2=1 := by
      have hh:1-t^2=0 := (mul_eq_zero.mp hm).resolve_right (by linarith)
      linarith
    nlinarith
  · rintro rfl
    rw [outerMobius_one,Circle.norm_coe]

theorem injective_outerStrip (negative : Bool) : Function.Injective (outerStrip negative) := by
  intro p q he
  have h:=(isClosedEmbedding_outerMark negative).injective
    (congrArg (fun z : BoundarySpace negative=>(z:Space negative)) he)
  have hz : p.2.1=q.2.1 := congrArg (fun z : OuterTorus=>z.1) h
  have hn:=congrArg (fun z : OuterTorus=>(z.2:Plane)) h
  have hp : (surfacePhase negative (outerBase p.2.1):Plane)≠0 :=
    norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  change normalRadius • (outerMobius (p.2.2:ℝ) (p.1:ℝ)*_)=
    normalRadius • (outerMobius (q.2.2:ℝ) (q.1:ℝ)*_) at hn
  rw [←hz] at hn
  have hh:= (smul_right_injective Plane (by norm_num [normalRadius] : normalRadius≠0)) hn
  have hm:=mul_right_cancel₀ hp hh
  have ha (a : OuterTime) : |(a:ℝ)|<1 := by
    rw [abs_lt]; constructor <;> linarith [a.property.1,a.property.2]
  have ht:=outerMobius_injective (ha p.1) (ha q.1) hm
  exact Prod.ext (Subtype.ext ht.2) (Prod.ext hz (Subtype.ext ht.1))

variable {r S : ℝ}
/-- Every whole outer marking is fixed by the supported radius family. -/
theorem boundaryRadius_outer_fixed (negative : Bool) (hSR : S<ExplicitProtectedTube.radius negative)
    (H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative)
    (hfix : ∀q x,x∉ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)→H q x=x)
    (q : Ioo (0:ℝ) S) (p : OuterTorus) : H q (outerBoundary negative p)=outerBoundary negative p := by
  apply hfix
  rintro ⟨w,_,he⟩
  have hh:=congrArg (fun y : BoundarySpace negative=>(y:Space negative)) he
  apply ExplicitProtectedTube.tube_avoids_collar negative
    (w.1,⟨w.2,ball_subset_closedBall w.2.property⟩)
  rw [show (ExplicitProtectedTube.tube negative
      (w.1,⟨w.2,ball_subset_closedBall w.2.property⟩):Space negative)=outerMark negative p from hh]
  exact ⟨(p,0),GlobalPlumbingCollar.collar_zero negative p⟩

end Poincare4D.CassonNormalProduct
