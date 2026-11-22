import ActualWhiteheadLongitudeWinding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀ mem_tubeChart_source_twist)
open ActualDesignOpenCharts (toPair twistH conjH toPair_signedTube twistH_toPair)

abbrev PrototypeAmbient := Real.Angle × ℂ

/-- The actual exterior of the signed prototype inside its original parent
solid torus. The marked inner torus is retained. -/
def prototypeExterior (b : Bool) : Set Parameters :=
  (interior (range (signedTubeParam₀ b)))ᶜ

def prototypeOpenChart (b : Bool) : OpenPartialHomeomorph PrototypeAmbient PrototypeAmbient :=
  twistH.toOpenPartialHomeomorph.trans (tubeChart.trans (conjH b).toOpenPartialHomeomorph)

theorem prototypeOpenChart_read (b : Bool) (p : Parameters) :
    prototypeOpenChart b (toPair p) = toPair (signedTubeParam₀ b p) := by
  rw [toPair_signedTube,← twistH_toPair]
  rfl

theorem prototypeOpenChart_source (b : Bool) (p : Parameters) :
    toPair p ∈ (prototypeOpenChart b).source := by
  simp only [prototypeOpenChart,OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source,Homeomorph.toOpenPartialHomeomorph_apply,
    preimage_univ,inter_univ,univ_inter,mem_preimage]
  rw [twistH_toPair]
  exact mem_tubeChart_source_twist p

private theorem signedTube_strict (b : Bool) (p : Parameters) :
    ‖((signedTubeParam₀ b p).2 : ℂ)‖ < 2 := by
  let a : Real.Angle × ℂ := (p.1,((p.1.toCircle : Circle) : ℂ) ^ 2 * (p.2 : ℂ))
  have ha : ‖a.2‖ ≤ 2 := by
    change ‖((p.1.toCircle : Circle) : ℂ) ^ 2 * (p.2 : ℂ)‖ ≤ 2
    rw [norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
    exact mem_closedBall_zero_iff.mp p.2.property
  have hc := norm_snd_le_of_mem_levelTube (tubeChart_mem_levelTube ha)
  change ‖if b then (starRingEnd ℂ) (tubeChart a).2 else (tubeChart a).2‖ < 2
  cases b
  · exact hc.trans_lt (by norm_num)
  · simpa only [Bool.true_eq,ite_true,Complex.norm_conj] using hc.trans_lt
      (by norm_num : (1 / 4 + 1 / 64 : ℝ) < 2)

/-- The radius-two source really lands on the inner exterior boundary.
The original open prototype chart extends past the closed radius-two
source, and its whole closed image has strict ambient radius. -/
theorem signedTube_mark_mem_exterior (b : Bool) (p : Parameters) (hp : ‖(p.2 : ℂ)‖ = 2) :
    signedTubeParam₀ b p ∈ prototypeExterior b := by
  let e := prototypeOpenChart b
  let A : Set PrototypeAmbient := {x | ‖x.2‖ < 2}
  have hA : IsOpen A := isOpen_lt continuous_snd.norm continuous_const
  let W := e.source ∩ e ⁻¹' A
  have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hA
  let g : W → Parameters := fun x =>
    ((e x.val).1,⟨(e x.val).2,mem_closedBall_zero_iff.mpr x.property.2.le⟩)
  have hE : Continuous (fun x : W => e x.val) :=
    e.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.1)
  have hg : Continuous g := (continuous_fst.comp hE).prodMk
    ((continuous_snd.comp hE).subtype_mk _)
  let x : W := ⟨toPair p,prototypeOpenChart_source b p,by
    change ‖(prototypeOpenChart b (toPair p)).2‖ < 2
    rw [prototypeOpenChart_read]
    exact signedTube_strict b p⟩
  have hx : g x = signedTubeParam₀ b p := by
    have he := prototypeOpenChart_read b p
    have h1 := congrArg (fun z : PrototypeAmbient => z.1) he
    have h2 := congrArg (fun z : PrototypeAmbient => z.2) he
    exact Prod.ext h1 (Subtype.ext h2)
  intro hn
  let Y : Set W := g ⁻¹' interior (range (signedTubeParam₀ b))
  have hY : IsOpen Y := isOpen_interior.preimage hg
  let V : Set PrototypeAmbient := Subtype.val '' Y
  have hV : IsOpen V := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hY
  have hVsub : V ⊆ (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) 2 := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨q,hq⟩ := interior_subset (show g y ∈ interior (range (signedTubeParam₀ b)) from hy)
    have he : e (toPair q) = e y.val := (prototypeOpenChart_read b q).trans (congrArg toPair hq)
    have heq := e.injOn (prototypeOpenChart_source b q) y.property.1 he
    rw [← heq]
    exact ⟨mem_univ _,q.2.property⟩
  have hVx : toPair p ∈ V := ⟨x,by
    change g x ∈ interior (range (signedTubeParam₀ b))
    rwa [hx],rfl⟩
  have hi := interior_maximal hVsub hV hVx
  rw [interior_prod_eq,interior_closedBall (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)] at hi
  have hlt := mem_ball_zero_iff.mp hi.2
  change ‖(p.2 : ℂ)‖ < 2 at hlt
  rw [hp] at hlt
  exact (lt_irrefl (2 : ℝ)) hlt

def markedExteriorLongitude (b : Bool) (w : LongitudeNormal) : C(Real.Angle,prototypeExterior b) :=
  ⟨fun u => ⟨signedTubeParam₀ b (longitudeParam w u),
      signedTube_mark_mem_exterior b _ (mem_sphere_zero_iff_norm.mp w.property)⟩,
    ((continuous_signedTubeParam₀ b).comp (continuous_longitudeParam w)).subtype_mk _⟩

/-- The literal signed longitude as a closed loop in the actual exterior. -/
def prototypeExteriorLongitudeLoop (b : Bool) (w : LongitudeNormal) :
    Path (markedExteriorLongitude b w (longitudeSource 0)) (markedExteriorLongitude b w (longitudeSource 0)) where
  toFun t := markedExteriorLongitude b w (longitudeSource t)
  continuous_toFun := (markedExteriorLongitude b w).continuous.comp continuous_longitudeSource
  source' := rfl
  target' := by rw [longitudeSource_endpoints]

/-- The closed lift projects pointwise to the entire prescribed longitude
in the actual exterior, with both mirror signs retained. -/
theorem liftedLongitude_projects_to_exterior (b : Bool) (w : LongitudeNormal) (t : unitInterval) :
    projectLift (liftedLongitudeLoop b w t).val =
      toPair (prototypeExteriorLongitudeLoop b w t).val :=
  liftedLongitudeLoop_project b w t

end Poincare4D.ActualDesignDatum
