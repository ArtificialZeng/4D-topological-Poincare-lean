import DifferentialGeometry.Topology.Attachment.MappingCylinder
import Mathlib.Topology.Order.OrderClosed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.ConnellyLocalAdjoinedCollar
open DifferentialGeometry.Topology

abbrev SignedInterval := Icc (-1:ℝ) 1

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {K : Set B}

def positiveClock : C(SignedInterval,unitInterval) where
  toFun t := ⟨max (t:ℝ) 0,le_max_right _ _,max_le t.property.2 (by norm_num)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.max continuous_const

def negativeClock : C(SignedInterval,unitInterval) where
  toFun t := ⟨max (-(t:ℝ)) 0,le_max_right _ _,max_le (by linarith [t.property.1]) (by norm_num)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.neg.max continuous_const

theorem positiveClock_val {t : SignedInterval} (ht : 0≤(t:ℝ)) :
    (positiveClock t:ℝ)=(t:ℝ) := max_eq_left ht

theorem negativeClock_val {t : SignedInterval} (ht : (t:ℝ)≤0) :
    (negativeClock t:ℝ)= -(t:ℝ) := max_eq_left (by linarith)

def negativePoint : C(K×unitInterval,K×SignedInterval) where
  toFun q := (q.1,⟨-(q.2:ℝ),by linarith [q.2.property.2],by linarith [q.2.property.1]⟩)
  continuous_toFun := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).neg

def positivePoint : C(K×unitInterval,K×SignedInterval) where
  toFun q := (q.1,⟨(q.2:ℝ),by linarith [q.2.property.1],q.2.property.2⟩)
  continuous_toFun := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_snd

/-- The existing mapping-cylinder quotient is used literally, with the
adjoined collar on negative time and the supplied collar on positive time. -/
def adjoinedMap (e : C(B,X)) (h : C(K×unitInterval,X))
    (q : K×SignedInterval) : MappingCylinder e :=
  if (q.2:ℝ)≤0 then mappingCylinderProduct e (q.1.val,negativeClock q.2)
  else mappingCylinderOriginal e (h (q.1,positiveClock q.2))

theorem adjoinedMap_nonpos (e : C(B,X)) (h : C(K×unitInterval,X))
    {q : K×SignedInterval} (hq : (q.2:ℝ)≤0) :
    adjoinedMap e h q=mappingCylinderProduct e (q.1.val,negativeClock q.2) :=
  ite_eq_left hq

theorem adjoinedMap_nonneg (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val)
    {q : K×SignedInterval} (hq : 0≤(q.2:ℝ)) :
    adjoinedMap e h q=mappingCylinderOriginal e (h (q.1,positiveClock q.2)) := by
  by_cases ht : (q.2:ℝ)≤0
  · have he : (q.2:ℝ)=0 := le_antisymm ht hq
    have hn : negativeClock q.2=0 := Subtype.ext (by change max (-(q.2:ℝ)) 0=0; simp [he])
    have hp : positiveClock q.2=0 := Subtype.ext (by change max (q.2:ℝ) 0=0; simp [he])
    rw [adjoinedMap_nonpos e h ht,hn,hp,mappingCylinder_seam,hzero]
  · exact ite_eq_right ht

theorem continuous_adjoinedMap (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val) : Continuous (adjoinedMap e h) := by
  have hn : Continuous (fun q : K×SignedInterval=>
      mappingCylinderProduct e (q.1.val,negativeClock q.2)) :=
    (mappingCylinderProduct e).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (negativeClock.continuous.comp continuous_snd))
  have hp : Continuous (fun q : K×SignedInterval=>
      mappingCylinderOriginal e (h (q.1,positiveClock q.2))) :=
    (mappingCylinderOriginal e).continuous.comp (h.continuous.comp
      (continuous_fst.prodMk (positiveClock.continuous.comp continuous_snd)))
  apply hn.if_le hp (continuous_subtype_val.comp continuous_snd) continuous_const
  intro q hq
  change (q.2:ℝ)=0 at hq
  have hn0 : negativeClock q.2=0 := Subtype.ext (by change max (-(q.2:ℝ)) 0=0; simp [hq])
  have hp0 : positiveClock q.2=0 := Subtype.ext (by change max (q.2:ℝ) 0=0; simp [hq])
  rw [hn0,hp0,mappingCylinder_seam,hzero]

def adjoinedCollar (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val) : C(K×SignedInterval,MappingCylinder e) :=
  ⟨adjoinedMap e h,continuous_adjoinedMap e h hzero⟩

theorem adjoinedMap_negativePoint (e : C(B,X)) (h : C(K×unitInterval,X))
    (q : K×unitInterval) :
    adjoinedMap e h (negativePoint q)=mappingCylinderProduct e (q.1.val,q.2) := by
  rw [adjoinedMap_nonpos e h (by change -(q.2:ℝ)≤0; linarith [q.2.property.1])]
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change max (-(-(q.2:ℝ))) 0=(q.2:ℝ)
    simpa using max_eq_left q.2.property.1

theorem adjoinedMap_positivePoint (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val)
    (q : K×unitInterval) :
    adjoinedMap e h (positivePoint q)=mappingCylinderOriginal e (h q) := by
  rw [adjoinedMap_nonneg e h hzero (by exact q.2.property.1)]
  congr 2
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact max_eq_left q.2.property.1

theorem negativePoint_return {q : K×SignedInterval} (hq : (q.2:ℝ)≤0) :
    negativePoint (q.1,negativeClock q.2)=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change -max (-(q.2:ℝ)) 0=(q.2:ℝ)
    rw [max_eq_left (by linarith : 0≤ -(q.2:ℝ))]
    ring

theorem positivePoint_return {q : K×SignedInterval} (hq : 0≤(q.2:ℝ)) :
    positivePoint (q.1,positiveClock q.2)=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact max_eq_left hq

end Poincare4D.ConnellyLocalAdjoinedCollar
