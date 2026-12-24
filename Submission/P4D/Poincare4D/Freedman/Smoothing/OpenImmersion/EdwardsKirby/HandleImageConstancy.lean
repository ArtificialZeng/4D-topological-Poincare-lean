import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

noncomputable section

/-! The fixed entire boundary of an actual compact disk isotopy forces
its complete image to be constant. Openness of the parameter/image relation
is proved using the accepted parametric invariance-of-domain theorem. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyFiniteGluing
open Set Topology Function Metric
open scoped ContinuousMap Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ClosedDisk (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0 : E) 1

def diskBoundary : Set (ClosedDisk E) := {x | ‖x.val‖ = 1}

private def diskOpenDomain : Set (unitInterval × E) := univ ×ˢ Metric.ball (0 : E) 1

private def diskMap (F : C(unitInterval × ClosedDisk E, E)) (p : unitInterval × E) : E :=
  if hx : p.2 ∈ Metric.closedBall (0 : E) 1 then F (p.1, ⟨p.2, hx⟩) else 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousOn_diskMap (F : C(unitInterval × ClosedDisk E, E)) :
    ContinuousOn (diskMap F) diskOpenDomain := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun p : diskOpenDomain (E := E) =>
      F (p.val.1, ⟨p.val.2, Metric.ball_subset_closedBall p.property.2⟩)) :=
    F.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  apply hc.congr
  intro p
  change F (p.val.1, ⟨p.val.2, Metric.ball_subset_closedBall p.property.2⟩) = diskMap F p.val
  simp only [diskMap, dite_eq_left (Metric.ball_subset_closedBall p.property.2)]

private theorem isOpen_diskInterior_totalImage (F : C(unitInterval × ClosedDisk E, E))
    (hinj : ∀t, Injective (fun x => F (t,x))) :
    IsOpen ((fun p : unitInterval × E => (p.1, diskMap F p)) '' diskOpenDomain) := by
  apply PunctureSmoothing.Microbundle.isOpen_image_of_fiberwise_injective
    (isOpen_univ.prod Metric.isOpen_ball)
    (continuous_fst.continuousOn.prodMk (continuousOn_diskMap F)) (fun _ _ => rfl)
  intro t x hx y hy he
  have hxc := Metric.ball_subset_closedBall hx.2
  have hyc := Metric.ball_subset_closedBall hy.2
  have he' : F (t, ⟨x,hxc⟩) = F (t, ⟨y,hyc⟩) := by
    simpa only [diskMap, dite_eq_left hxc, dite_eq_left hyc] using he
  exact congrArg Subtype.val (hinj t he')

private theorem isClosed_imageTimes (F : C(unitInterval × ClosedDisk E, E)) (y : E) :
    IsClosed {t | y ∈ range (fun x : ClosedDisk E => F (t,x))} := by
  let : CompactSpace (ClosedDisk E) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)
  have hc : IsCompact {p : unitInterval × ClosedDisk E | F p = y} :=
    (isClosed_eq F.continuous continuous_const).isCompact
  have heq : {t | y ∈ range (fun x : ClosedDisk E => F (t,x))} =
      Prod.fst '' {p : unitInterval × ClosedDisk E | F p = y} := by
    ext t
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(t,x),hx,rfl⟩
    · rintro ⟨⟨u,x⟩,hx,ht⟩
      exact ⟨x, ht ▸ hx⟩
  rw [heq]
  exact (hc.image continuous_fst).isClosed

private theorem isOpen_imageTimes_of_not_boundary
    (F : C(unitInterval × ClosedDisk E, E))
    (hinj : ∀t, Injective (fun x => F (t,x)))
    (hfix : ∀t x, x ∈ diskBoundary → F (t,x) = F (0,x))
    (y : E) (hy : y ∉ (fun x : ClosedDisk E => F (0,x)) '' diskBoundary) :
    IsOpen {t | y ∈ range (fun x : ClosedDisk E => F (t,x))} := by
  have heq : {t | y ∈ range (fun x : ClosedDisk E => F (t,x))} =
      (fun t : unitInterval => (t,y)) ⁻¹'
        ((fun p : unitInterval × E => (p.1,diskMap F p)) '' diskOpenDomain) := by
    ext t
    constructor
    · rintro ⟨x,hx⟩
      have hxi : x.val ∈ Metric.ball (0 : E) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖x.val‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
        apply lt_of_le_of_ne hle
        intro he
        exact hy ⟨x,he,(hfix t x he).symm.trans hx⟩
      refine ⟨(t,x.val),⟨mem_univ _,hxi⟩,?_⟩
      apply Prod.ext
      · rfl
      · change diskMap F (t,x.val) = y
        simpa only [diskMap, dite_eq_left x.property] using hx
    · rintro ⟨⟨u,x⟩,hx,he⟩
      have ht : u = t := congrArg Prod.fst he
      subst u
      refine ⟨⟨x,Metric.ball_subset_closedBall hx.2⟩,?_⟩
      have hv := congrArg Prod.snd he
      simpa only [diskMap, dite_eq_left (Metric.ball_subset_closedBall hx.2)] using hv
  rw [heq]
  exact (isOpen_diskInterior_totalImage F hinj).preimage
    (continuous_id.prodMk continuous_const)

/-- A genuine compact-disk isotopy fixed on its entire boundary cannot
change the complete image. No image equality, onto map or extension is input. -/
theorem range_eq_zero_of_boundary_fixed
    (F : C(unitInterval × ClosedDisk E, E))
    (hinj : ∀t, Injective (fun x => F (t,x)))
    (hfix : ∀t x, x ∈ diskBoundary → F (t,x) = F (0,x))
    (t : unitInterval) :
    range (fun x : ClosedDisk E => F (t,x)) = range (fun x : ClosedDisk E => F (0,x)) := by
  ext y
  by_cases hy : y ∈ (fun x : ClosedDisk E => F (0,x)) '' diskBoundary
  · obtain ⟨x,hx,he⟩ := hy
    exact ⟨fun _ => ⟨x,he⟩, fun _ => ⟨x,(hfix t x hx).trans he⟩⟩
  · have hc : IsClopen {s | y ∈ range (fun x : ClosedDisk E => F (s,x))} :=
      ⟨isClosed_imageTimes F y, isOpen_imageTimes_of_not_boundary F hinj hfix y hy⟩
    constructor
    · intro ht
      have hall := hc.eq_univ ⟨t,ht⟩
      change (0 : unitInterval) ∈ {s | y ∈ range (fun x : ClosedDisk E => F (s,x))}
      rw [hall]
      exact mem_univ _
    · intro h0
      have hall := hc.eq_univ ⟨0,h0⟩
      change t ∈ {s | y ∈ range (fun x : ClosedDisk E => F (s,x))}
      rw [hall]
      exact mem_univ _

end EdwardsKirbyFiniteGluing
