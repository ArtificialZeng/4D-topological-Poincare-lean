import Poincare4D.Freedman.Casson.FiniteCancellation.RotatedRadiusPage

/-! Actual parent-page thickening and its exact ORIGINAL cap seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression
open Round6ActualCapNeighborhood
variable {r S : ℝ}

abbrev PageKept (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :=
  {x : KeptSurface negative hr | (x.val:Space negative)∈GeneratorSeifertSurface.surfaceSet negative}

instance compactPageKept (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    CompactSpace (PageKept negative hr) :=
  isCompact_iff_compactSpace.mp ((GeneratorSeifertSurface.isCompact_surfaceSet negative).isClosed.preimage
    (continuous_subtype_val.comp continuous_subtype_val)).isCompact

section Family
variable (negative : Bool) (hr : 0<r) (hrS : 3*r/2<S)
  (hSR : S<ExplicitProtectedTube.radius negative) (hstrip : S≤GeneratorOutsideRibbon.radius)
  (H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative)
  (hH : ∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
    ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hr (by linarith) hSR q p))
  (hc : Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => H p.1 p.2))
  (hpage : ∀q x,((H q x:BoundarySpace negative):Space negative)∈GeneratorSeifertSurface.surfaceSet negative ↔
    (x:Space negative)∈GeneratorSeifertSurface.surfaceSet negative)

/-- A single jointly continuous map into the original filled space. -/
def pageStrip : C(Transverse r × PageKept negative ((show r<S by linarith).trans hSR),
    Filled negative ((show r<S by linarith).trans hSR)) where
  toFun p := adjunctionLower (i:=handleAttach r) (restrictedTube negative ((show r<S by linarith).trans hSR))
    (boundaryAction negative ((p.1:ℝ),H (chordParameter hr (by linarith) p.1) p.2.val.val)).val
  continuous_toFun := by
    apply (continuous_adjunctionLower _ _).comp
    apply continuous_subtype_val.comp
    apply (boundaryAction negative).continuous.comp
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (hc.comp (((continuous_chordParameter hr (by linarith)).comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))

include hstrip hH hpage in
theorem pageStrip_mem_sphere (p : Transverse r × PageKept negative ((show r<S by linarith).trans hSR)) :
    (GeneratorCompressionSphere.cancellationBall negative hr ((show r<S by linarith).trans hSR)
      (pageStrip negative hr hrS hSR H hc p):StandardKirbyReference.E4)∈sphere 0 1 := by
  apply parent_mem_sphere_of_not_openTube negative hr _
  exact rotatedRadius_page_not_openTube negative hr hrS hSR hstrip H hH hpage p.1 p.2.val p.2.property

include hstrip hpage in
theorem injective_pageStrip : Function.Injective (pageStrip negative hr hrS hSR H hc) := by
  intro p q he
  have hi : Function.Injective (handleAttach r) := by
    intro a b h
    have hθ : a.1=b.1 := by
      apply (AddCircle.homeomorphCircle one_ne_zero).injective
      exact Subtype.ext (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>(p.1:Plane)) h)
    exact Prod.ext hθ (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>p.2) h)
  have h := Manifold.Attachment.adjunctionLower_injective (handleAttach r) (restrictedTube negative _) hi he
  let x : GeneratorSeifertSurface.surfaceSet negative :=
    ⟨(H (chordParameter hr (by linarith) p.1) p.2.val.val).val,(hpage _ _).mpr p.2.property⟩
  let y : GeneratorSeifertSurface.surfaceSet negative :=
    ⟨(H (chordParameter hr (by linarith) q.1) q.2.val.val).val,(hpage _ _).mpr q.2.property⟩
  have hr1 : r<1 := by
    have hgap : BoundaryPeriodicLocal.gap<1 := by
      norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
    exact (show r<S by linarith).trans_le (hstrip.trans
      ((GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_local).trans hgap).le)
  have small (v : Transverse r) : |(v:ℝ)|<1 := by
    rw [abs_lt]
    constructor <;> linarith [v.property.1,v.property.2]
  have hh := parentAction_page_injective negative x y (small p.1) (small q.1) h
  have hv : p.1=q.1 := Subtype.ext hh.1
  apply Prod.ext hv
  apply Subtype.ext
  apply Subtype.ext
  apply (H (chordParameter hr (by linarith) p.1)).injective
  apply Subtype.ext
  simpa only [x,y,hv] using congrArg (fun z : GeneratorSeifertSurface.surfaceSet negative=>(z:Space negative)) hh.2

include hH in
/-- The whole original attaching circle moves to the same chord endpoint
as the actual child cap; its circle parameter is unchanged. -/
theorem rotatedRadius_keptAttach (v : Transverse r) (a : Bool×loopCircle) :
    boundaryAction negative ((v:ℝ),H (chordParameter hr (by linarith) v)
      (keptAttach negative ((show r<S by linarith).trans hSR) hr
        ((show r<S by linarith).le.trans hstrip) a).val)=
      ExplicitProtectedTube.tube negative
        (a.2,Set.inclusion (closedBall_subset_closedBall ((show r<S by linarith).trans hSR).le)
          (edge hr a.1 v)) := by
  let ep : TubeDomain negative :=
    (a.2,⟨endNormal hr a.1,mem_ball_zero_iff.mpr
      ((norm_endNormal hr a.1).trans_lt ((show r<S by linarith).trans hSR))⟩)
  have he : (keptAttach negative ((show r<S by linarith).trans hSR) hr
        ((show r<S by linarith).le.trans hstrip) a).val=ExplicitProtectedTube.interiorTube negative ep := rfl
  rw [he,hH]
  let wp : ball (0:Plane) (ExplicitProtectedTube.radius negative) :=
    ⟨edge hr a.1 v,mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp (edge hr a.1 v).property).trans_lt
        ((show r<S by linarith).trans hSR))⟩
  have hw : (wp:Plane)=⟨((tubeRadiusHomeomorph negative hr (by linarith) hSR
      (chordParameter hr (by linarith) v) ep).2:Plane).re,
      ((tubeRadiusHomeomorph negative hr (by linarith) hSR
      (chordParameter hr (by linarith) v) ep).2:Plane).im+(v:ℝ)⟩ := by
    change (edge hr a.1 v:Plane)=⟨(normalHomeomorph hr (by linarith)
      (chordParameter hr (by linarith) v) (endNormal hr a.1:Plane)).re,
      (normalHomeomorph hr (by linarith) (chordParameter hr (by linarith) v)
        (endNormal hr a.1:Plane)).im+(v:ℝ)⟩
    rw [normalHomeomorph_inner hr (by linarith) _ (norm_endNormal hr _).le]
    cases a.1 <;> apply Complex.ext <;>
      simp only [edge,stripPoint,endNormal,Bool.false_eq_true,↓reduceIte,Complex.ofReal_re,
        Complex.ofReal_im,Complex.smul_re,Complex.smul_im,Icc.coe_zero,mul_zero,
        add_zero,zero_add,one_mul,neg_one_mul,smul_eq_mul,mul_neg]
    all_goals simp only [ratio,chordParameter]; field_simp [hr.ne']
  exact boundaryAction_interiorTube negative (v:ℝ) _ wp hw

end Family
end Poincare4D.CassonNormalProduct
