import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCapSquare

/-! Four actually parametrised arcs, not merely their ranges.  This helper
preserves every parameter on all four sides when extending in the plane. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorMarkedQuadrilateral
open Set Metric Topology
open DifferentialGeometry.Topology
abbrev E2 := Schoenflies.Plane

def realPath (f : C(unitInterval,E2)) : ℝ→E2 :=
  fun t=>f (projIcc 0 1 zero_le_one t)

@[simp] theorem realPath_apply (f : C(unitInterval,E2)) (t : unitInterval) :
    realPath f t=f t := by
  unfold realPath
  rw [projIcc_of_mem zero_le_one t.property]

@[simp] theorem realPath_zero (f : C(unitInterval,E2)) : realPath f 0=f 0 :=
  realPath_apply f 0
@[simp] theorem realPath_one (f : C(unitInterval,E2)) : realPath f 1=f 1 :=
  realPath_apply f 1

theorem realPath_image (f : C(unitInterval,E2)) : realPath f '' (Icc (0:ℝ) 1)=range f := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact mem_range_self _
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.property,realPath_apply f t⟩

theorem realPath_injOn (f : C(unitInterval,E2)) (hf : Function.Injective f) :
    InjOn (realPath f) (Icc (0:ℝ) 1) := by
  intro t ht u hu he
  change realPath f (⟨t,ht⟩:unitInterval)=realPath f (⟨u,hu⟩:unitInterval) at he
  rw [realPath_apply,realPath_apply] at he
  exact congrArg Subtype.val (hf he)

def join (f g : C(unitInterval,E2)) (hmid : f 1=g 0) : C(unitInterval,E2) :=
  ⟨fun t=>Schoenflies.concatenate (realPath f) (realPath g) t,
    (Schoenflies.continuousOn_concatenate
      (show ContinuousOn (realPath f) (Icc (0:ℝ) 1) from (f.continuous.comp continuous_projIcc).continuousOn)
      (show ContinuousOn (realPath g) (Icc (0:ℝ) 1) from (g.continuous.comp continuous_projIcc).continuousOn)
      (by simpa only [realPath_zero,realPath_one] using hmid)).domRestrict⟩

@[simp] theorem join_zero (f g : C(unitInterval,E2)) (hm : f 1=g 0) : join f g hm 0=f 0 := by
  change Schoenflies.concatenate _ _ 0=_
  rw [Schoenflies.concatenate_zero,realPath_zero]
@[simp] theorem join_one (f g : C(unitInterval,E2)) (hm : f 1=g 0) : join f g hm 1=g 1 := by
  change Schoenflies.concatenate _ _ 1=_
  rw [Schoenflies.concatenate_one,realPath_one]

theorem join_range (f g : C(unitInterval,E2)) (hm : f 1=g 0) :
    range (join f g hm)=range f ∪range g := by
  have he : range (join f g hm)=Schoenflies.concatenate (realPath f) (realPath g) '' (Icc (0:ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨t,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨⟨t,ht⟩,rfl⟩
  rw [he,Schoenflies.image_concatenate (by simpa only [realPath_zero,realPath_one] using hm),realPath_image,realPath_image]

theorem join_injective (f g : C(unitInterval,E2)) (hm : f 1=g 0)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hmeet : ∀t u : unitInterval,f t=g u→t=1∧u=0) : Function.Injective (join f g hm) := by
  have hi := Schoenflies.injOn_concatenate (realPath_injOn f hf) (realPath_injOn g hg)
    (by simpa only [realPath_zero,realPath_one] using hm) (by
      intro z hz hz'
      rw [realPath_image] at hz hz'
      rcases hz with ⟨t,rfl⟩
      rcases hz' with ⟨u,hu⟩
      rw [show t=1 from (hmeet t u hu.symm).1,realPath_one])
  intro t u he
  exact Subtype.ext (hi t.property u.property he)

def halfTime (t : unitInterval) : unitInterval := ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def lateTime (t : unitInterval) : unitInterval := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem join_left (f g : C(unitInterval,E2)) (hm : f 1=g 0) (t : unitInterval) :
    join f g hm (halfTime t)=f t := by
  change Schoenflies.concatenate _ _ ((t:ℝ)/2)=_
  rw [Schoenflies.concatenate_of_le (by linarith [t.property.2])]
  rw [show 2*((t:ℝ)/2)=(t:ℝ) by ring]
  exact realPath_apply f t

theorem join_right (f g : C(unitInterval,E2)) (hm : f 1=g 0) (t : unitInterval) :
    join f g hm (lateTime t)=g t := by
  change Schoenflies.concatenate _ _ (((t:ℝ)+1)/2)=_
  rw [Schoenflies.concatenate_upperHalf
    (by simpa only [realPath_zero,realPath_one] using hm)
    (show ((t:ℝ)+1)/2∈Schoenflies.upperHalf from ⟨by linarith [t.property.1],by linarith [t.property.2]⟩)]
  rw [show 2*(((t:ℝ)+1)/2)-1=(t:ℝ) by ring]
  exact realPath_apply g t

/-- Exact elementary intersections of the FOUR supplied arcs; no disk or
extension conclusion is part of these data. -/
structure Quad where
  f : C(unitInterval,E2)
  g : C(unitInterval,E2)
  h : C(unitInterval,E2)
  k : C(unitInterval,E2)
  fi : Function.Injective f
  gi : Function.Injective g
  hi : Function.Injective h
  ki : Function.Injective k
  fg : ∀t u : unitInterval,f t=g u↔t=1∧u=0
  gh : ∀t u : unitInterval,g t=h u↔t=1∧u=0
  hk : ∀t u : unitInterval,h t=k u↔t=1∧u=0
  kf : ∀t u : unitInterval,k t=f u↔t=1∧u=0
  fh : ∀t u : unitInterval,f t≠h u
  gk : ∀t u : unitInterval,g t≠k u

namespace Quad
variable (Q : Quad)
def first : C(unitInterval,E2) := join Q.f Q.g ((Q.fg 1 0).mpr ⟨rfl,rfl⟩)
def second : C(unitInterval,E2) := join Q.h Q.k ((Q.hk 1 0).mpr ⟨rfl,rfl⟩)

theorem first_injective : Function.Injective Q.first :=
  join_injective _ _ _ Q.fi Q.gi (fun t u he=>(Q.fg t u).mp he)
theorem second_injective : Function.Injective Q.second :=
  join_injective _ _ _ Q.hi Q.ki (fun t u he=>(Q.hk t u).mp he)

def loop : ℝ→E2 := Schoenflies.concatenate (realPath Q.first) (realPath Q.second)

theorem mid_eq : Q.first 1=Q.second 0 := by
  simp only [first,second,join_one,join_zero]
  exact (Q.gh 1 0).mpr ⟨rfl,rfl⟩
theorem close_eq : Q.second 1=Q.first 0 := by
  simp only [first,second,join_one,join_zero]
  exact (Q.kf 1 0).mpr ⟨rfl,rfl⟩

theorem halves_meet (z : E2) (hz : z∈range Q.first) (hz' : z∈range Q.second) :
    z=Q.first 0∨z=Q.first 1 := by
  rw [first,join_range] at hz
  rw [second,join_range] at hz'
  rcases hz with ⟨t,rfl⟩|⟨t,rfl⟩ <;> rcases hz' with ⟨u,hu⟩|⟨u,hu⟩
  · exact False.elim (Q.fh t u hu.symm)
  · left
    have ht : t=0 := ((Q.kf u t).mp hu).2
    simp only [first,join_zero,ht]
  · right
    have ht : t=1 := ((Q.gh t u).mp hu.symm).1
    simp only [first,join_one,ht]
  · exact False.elim (Q.gk t u hu.symm)

theorem isLoop : Schoenflies.IsLoop Q.loop := by
  apply Schoenflies.IsLoop.concatenate
    (show ContinuousOn (realPath Q.first) (Icc (0:ℝ) 1) from (Q.first.continuous.comp continuous_projIcc).continuousOn) (realPath_injOn _ Q.first_injective)
    (show ContinuousOn (realPath Q.second) (Icc (0:ℝ) 1) from (Q.second.continuous.comp continuous_projIcc).continuousOn) (realPath_injOn _ Q.second_injective)
    (by simpa only [realPath_zero,realPath_one] using Q.mid_eq)
    (by simpa only [realPath_zero,realPath_one] using Q.close_eq)
  intro z hz hz'
  rw [realPath_image] at hz hz'
  simpa only [realPath_zero,realPath_one] using Q.halves_meet z hz hz'

theorem loop_image : Q.loop '' (Icc (0:ℝ) 1)=(range Q.f∪range Q.g)∪(range Q.h∪range Q.k) := by
  rw [loop,Schoenflies.image_concatenate (by simpa only [realPath_zero,realPath_one] using Q.mid_eq),
    realPath_image,realPath_image,first,second,join_range,join_range]

theorem loop_f (t : unitInterval) : Q.loop (halfTime (halfTime t):unitInterval)=Q.f t := by
  change join Q.first Q.second Q.mid_eq (halfTime (halfTime t))=Q.f t
  rw [join_left]
  exact join_left _ _ _ t

theorem loop_g (t : unitInterval) : Q.loop (halfTime (lateTime t):unitInterval)=Q.g t := by
  change join Q.first Q.second Q.mid_eq (halfTime (lateTime t))=Q.g t
  rw [join_left]
  exact join_right _ _ _ t

theorem loop_h (t : unitInterval) : Q.loop (lateTime (halfTime t):unitInterval)=Q.h t := by
  change join Q.first Q.second Q.mid_eq (lateTime (halfTime t))=Q.h t
  rw [join_right]
  exact join_left _ _ _ t

theorem loop_k (t : unitInterval) : Q.loop (lateTime (lateTime t):unitInterval)=Q.k t := by
  change join Q.first Q.second Q.mid_eq (lateTime (lateTime t))=Q.k t
  rw [join_right]
  exact join_right _ _ _ t

/-- All four ORIGINAL parameters are retained by one ambient planar map. -/
theorem exists_ambient (Q' : Quad) : ∃F : E2≃ₜE2,
    (∀t,F (Q.f t)=Q'.f t)∧(∀t,F (Q.g t)=Q'.g t)∧
    (∀t,F (Q.h t)=Q'.h t)∧(∀t,F (Q.k t)=Q'.k t) := by
  obtain ⟨e,he⟩ := Q.isLoop.exists_homeomorph Q'.isLoop
  obtain ⟨F,hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (show Schoenflies.IsJordanCurve (Q.loop '' (Icc (0:ℝ) 1)) from ⟨Q.loop,Q.isLoop,rfl⟩)
    (show Schoenflies.IsJordanCurve (Q'.loop '' (Icc (0:ℝ) 1)) from ⟨Q'.loop,Q'.isLoop,rfl⟩) e
  have hf (t : ℝ) (ht : t∈(Icc (0:ℝ) 1)) : F (Q.loop t)=Q'.loop t :=
    (hF ⟨_,mem_image_of_mem _ ht⟩).trans (he t ht)
  refine ⟨F,?_,?_,?_,?_⟩
  · intro t
    rw [←Q.loop_f t,←Q'.loop_f t]
    exact hf _ (halfTime (halfTime t)).property
  · intro t
    rw [←Q.loop_g t,←Q'.loop_g t]
    exact hf _ (halfTime (lateTime t)).property
  · intro t
    rw [←Q.loop_h t,←Q'.loop_h t]
    exact hf _ (lateTime (halfTime t)).property
  · intro t
    rw [←Q.loop_k t,←Q'.loop_k t]
    exact hf _ (lateTime (lateTime t)).property
end Quad
end Poincare4D.CoreFramedTubeBridge.GeneratorMarkedQuadrilateral
