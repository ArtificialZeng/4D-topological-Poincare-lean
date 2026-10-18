import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorHopfBand
import Poincare4D.BoundaryPeriodicOutsideInverse

/-! A genuinely embedded planar ribbon for the same actual outside arc,
including both complete port faces. No global planar injectivity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideRibbon
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open BoundaryPeriodicOutside

def fullMap : C(unitInterval × ℝ,Plane) :=
  ⟨fun p => gamma p.1 p.2,continuous_gamma.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

theorem actual_local_injective (t : unitInterval) :
    ∃ U ∈ 𝓝 (t,(0 : ℝ)), InjOn fullMap U := by
  obtain ⟨U,hU,ht,he⟩ := BoundaryPeriodicOutsideInverse.exists_planar_openEmbedding (t : ℝ) t.property
  let E : unitInterval × ℝ → ℝ × ℝ := fun p => ((p.1 : ℝ),p.2)
  have hE : Continuous E := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨E ⁻¹' U,(hU.preimage hE).mem_nhds ht,?_⟩
  intro p hp q hq hpq
  have h := he.injective (a₁ := ⟨E p,hp⟩) (a₂ := ⟨E q,hq⟩) hpq
  have hv : E p = E q := congrArg Subtype.val h
  exact Prod.ext (Subtype.ext (congrArg (fun x : ℝ × ℝ => x.1) hv))
    (congrArg (fun x : ℝ × ℝ => x.2) hv)

theorem core_upper (t : unitInterval) : 0 < (gamma t 0).im := by
  rw [gamma_core_im]
  have hp := hump_nonneg t.property
  norm_num [hump,portRadius] at hp ⊢
  nlinarith

/-- Compact extraction is applied to the actual planar maps and their
proved local inverse charts. Both ends and all nearby transverse values
are included, not merely the interior of the arc. -/
theorem exists_actual_closed_ribbon : ∃ δ : ℝ, 0 < δ ∧ δ < BoundaryPeriodicFamily.width ∧
    IsClosedEmbedding (fun p : unitInterval × closedBall (0 : ℝ) δ => gamma p.1 p.2) ∧
    (∀ p : unitInterval × closedBall (0 : ℝ) δ,
      0 < (gamma p.1 p.2).im ∧ ‖gamma p.1 p.2‖ < 3) := by
  obtain ⟨η,hη,hinj⟩ := CompactCoreTube.exists_uniform_closedBall_injOn fullMap (0 : ℝ)
    injective_core actual_local_injective
  let O : Set (unitInterval × ℝ) := {p | 0 < (fullMap p).im ∧ ‖fullMap p‖ < 3}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp fullMap.continuous)).inter
      (isOpen_lt fullMap.continuous.norm continuous_const)
  have hcore : (univ : Set unitInterval) ×ˢ {0} ⊆ O := by
    rintro ⟨t,u⟩ ⟨_,rfl⟩
    exact ⟨core_upper t,gamma_core_norm_lt t.property⟩
  obtain ⟨A,V,_,hV,hA,h0,hAV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hcore
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton 0))
  let δ : ℝ := min η (min (ε/2) (BoundaryPeriodicFamily.width/2))
  have hδ : 0 < δ := lt_min hη (lt_min (half_pos hε) (half_pos BoundaryPeriodicFamily.width_pos))
  have hδη : δ ≤ η := min_le_left _ _
  have hδε : δ < ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hδw : δ < BoundaryPeriodicFamily.width :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self BoundaryPeriodicFamily.width_pos)
  refine ⟨δ,hδ,hδw,?_,?_⟩
  · apply (continuous_gamma.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).isClosedEmbedding
    intro p q hpq
    have h := hinj (x₁ := (p.1,(p.2 : ℝ))) (x₂ := (q.1,(q.2 : ℝ)))
      ⟨mem_univ _,(closedBall_subset_closedBall hδη) p.2.property⟩
      ⟨mem_univ _,(closedBall_subset_closedBall hδη) q.2.property⟩ hpq
    exact Prod.ext (congrArg (fun x : unitInterval × ℝ => x.1) h)
      (Subtype.ext (congrArg (fun x : unitInterval × ℝ => x.2) h))
  · intro p
    have hp : (p.1,(p.2 : ℝ)) ∈ A ×ˢ V :=
      ⟨hA (mem_univ p.1),hεV ((mem_closedBall.mp p.2.property).trans_lt hδε)⟩
    have ho : (p.1,(p.2 : ℝ)) ∈ O := hAV hp
    change 0 < (gamma p.1 (p.2 : ℝ)).im ∧ ‖gamma p.1 (p.2 : ℝ)‖ < 3 at ho
    exact ho

def radius : ℝ := exists_actual_closed_ribbon.choose

theorem radius_pos : 0 < radius := exists_actual_closed_ribbon.choose_spec.1

theorem radius_lt_width : radius < BoundaryPeriodicFamily.width :=
  exists_actual_closed_ribbon.choose_spec.2.1

abbrev Source := unitInterval × closedBall (0 : ℝ) radius

def ribbon : C(Source,Plane) :=
  ⟨fun p => gamma p.1 p.2,continuous_gamma.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩

theorem isClosedEmbedding_ribbon : IsClosedEmbedding ribbon :=
  exists_actual_closed_ribbon.choose_spec.2.2.1

theorem ribbon_upper (p : Source) : 0 < (ribbon p).im :=
  (exists_actual_closed_ribbon.choose_spec.2.2.2 p).1

theorem ribbon_norm_lt_three (p : Source) : ‖ribbon p‖ < 3 :=
  (exists_actual_closed_ribbon.choose_spec.2.2.2 p).2

end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideRibbon
