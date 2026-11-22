import ActualWhiteheadPrototypeExterior

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology
open BingShrinking.Whitehead (spanEdge)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair toPair_mk)

theorem continuous_toPair_parameter : Continuous (toPair : Parameters → PrototypeAmbient) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem injective_toPair_parameter : Function.Injective (toPair : Parameters → PrototypeAmbient) := by
  intro a c e
  exact Prod.ext (congrArg (fun z : PrototypeAmbient => z.1) e)
    (Subtype.ext (congrArg (fun z : PrototypeAmbient => z.2) e))

/-- The exact prototype's strict source section maps to its topological
interior, witnessed in its original open chart past the full torus. -/
theorem signedTube_strict_mem_interior (b : Bool) (a : Parameters)
    (ha : ‖(a.2 : ℂ)‖ < 2) : signedTubeParam₀ b a ∈ interior (range (signedTubeParam₀ b)) := by
  let c := prototypeOpenChart b
  let A : Set PrototypeAmbient := {x | ‖x.2‖ < 2}
  have hA : IsOpen A := isOpen_lt continuous_snd.norm continuous_const
  let W := c '' (c.source ∩ A)
  have hW : IsOpen W := c.isOpen_image_of_subset_source (c.open_source.inter hA) inter_subset_left
  have hs : toPair ⁻¹' W ⊆ range (signedTubeParam₀ b) := by
    intro x hx
    obtain ⟨v,hv,he⟩ := hx
    have hvn : ‖v.2‖ < 2 := hv.2
    let w : Parameters := (v.1,⟨v.2,mem_closedBall_zero_iff.mpr hvn.le⟩)
    have hw : toPair w = v := rfl
    refine ⟨w,injective_toPair_parameter ?_⟩
    rw [← prototypeOpenChart_read,hw]
    exact he
  apply interior_maximal hs (hW.preimage continuous_toPair_parameter)
  exact ⟨toPair a,⟨prototypeOpenChart_source b a,ha⟩,prototypeOpenChart_read b a⟩

theorem signedCore_mem_interior (b : Bool) (u : Real.Angle) :
    signedTubeParam₀ b (zeroTubeParam u) ∈ interior (range (signedTubeParam₀ b)) := by
  apply signedTube_strict_mem_interior
  change ‖(0 : ℂ)‖ < 2
  norm_num

/-- The literal exterior upstairs is the inverse image of the full marked
exterior downstairs. This retains the inner torus, and excludes both
original chosen physical lifts of the deleted core. -/
def prototypeLiftedExterior (b : Bool) : Set (ℝ × ℂ) :=
  projectLift ⁻¹' (toPair '' prototypeExterior b)

theorem liftedExterior_projects (b : Bool) (x : prototypeLiftedExterior b) :
    ∃ y : prototypeExterior b, toPair y.val = projectLift x.val := by
  obtain ⟨p,hp,he⟩ := x.property
  exact ⟨⟨p,hp⟩,he⟩

theorem project_oldCore_read (b : Bool) (x : ℝ × ℂ)
    (hx : x ∈ mirrorLift b '' (liftedSpan '' spanEdge)) :
    ∃ u : Real.Angle, projectLift x = toPair (signedTubeParam₀ b (zeroTubeParam u)) := by
  obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
  let u : Real.Angle := capsuleEdgeCoordinates ⟨p,hp⟩
  have he : shiftPeriod (mirrorLift b (liftedSpan p)) = adjacentSignedCore b u := by
    have hc : (capsuleEdgeCoordinates.symm u).val = p :=
      congrArg Subtype.val (capsuleEdgeCoordinates.symm_apply_apply ⟨p,hp⟩)
    simp only [adjacentSignedCore,adjacentCore,hc]
    cases b <;> rfl
  refine ⟨u,?_⟩
  rw [← projectLift_shiftPeriod,he]
  exact adjacentSignedCore_project b u

theorem liftedExterior_avoids_oldCore (b : Bool) (x : prototypeLiftedExterior b) :
    x.val ∉ mirrorLift b '' (liftedSpan '' spanEdge) := by
  intro hx
  obtain ⟨u,hu⟩ := project_oldCore_read b x.val hx
  obtain ⟨y,hy⟩ := liftedExterior_projects b x
  exact y.property (injective_toPair_parameter (hy.trans hu) ▸ signedCore_mem_interior b u)

theorem liftedExterior_avoids_adjacentCore (b : Bool) (x : prototypeLiftedExterior b) :
    x.val ∉ range (adjacentSignedCore b) := by
  rintro ⟨u,he⟩
  obtain ⟨y,hy⟩ := liftedExterior_projects b x
  have ht := adjacentSignedCore_project b u
  rw [he] at ht
  have hu := hy.trans ht
  have hs := injective_toPair_parameter hu
  exact y.property (hs ▸ signedCore_mem_interior b u)

end Poincare4D.ActualDesignDatum
