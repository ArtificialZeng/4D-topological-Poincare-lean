import SquareRelativeCollapse
import ActualHalfhandleAdjunctionMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Topology
open scoped unitInterval

namespace Poincare4D.WholeHalfhandleRelativeCollapse
open SquareRelativeCollapse ActualWholeCalibratedHalfhandle

/-- The actual product parameter square, using the native inward clock. -/
def square (u : I) (q : I × I) : I × I :=
  let z := ambient u ((q.1:ℝ),(q.2:ℝ))
  have hz := ambient_mem_square u ((q.1:ℝ),(q.2:ℝ)) ⟨q.1.property,q.2.property⟩
  (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)

theorem continuous_square : Continuous (fun z : I × (I × I) => square z.1 z.2) := by
  unfold square
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (continuous_ambient.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))).fst
  · apply Continuous.subtype_mk
    exact (continuous_ambient.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)))).snd

theorem square_start (q : I × I) : square 0 q = q := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (ambient_start ((q.1:ℝ),(q.2:ℝ)))
  · exact congrArg Prod.snd (ambient_start ((q.1:ℝ),(q.2:ℝ)))

theorem square_fixed (u : I) (q : I × I)
    (h : (q.1:ℝ)=0 ∨ (q.1:ℝ)=1 ∨ (q.2:ℝ)=0) : square u q = q := by
  have he := ambient_fixed u ((q.1:ℝ),(q.2:ℝ)) ⟨q.1.property,q.2.property⟩ h
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem square_finish (q : I × I) :
    ((square 1 q).1:ℝ)=0 ∨ ((square 1 q).1:ℝ)=1 ∨ ((square 1 q).2:ℝ)=0 :=
  ambient_finish ((q.1:ℝ),(q.2:ℝ)) ⟨q.1.property,q.2.property⟩

/-- A genuine deformation of the ENTIRE original closed model. Every normal
label is unchanged; both full feet and the physical zero face are fixed. -/
def collapse {r : ℝ} (u : I) (q : WholeHalfHandleDomain r) : WholeHalfHandleDomain r :=
  let z := square u (q.1.1,q.2)
  ((z.1,q.1.2),z.2)

theorem continuous_collapse {r : ℝ} :
    Continuous (fun z : I × WholeHalfHandleDomain r => collapse z.1 z.2) := by
  unfold collapse
  have hp : Continuous (fun z : I × WholeHalfHandleDomain r =>
      (z.1,(z.2.1.1,z.2.2))) := by fun_prop
  have h := continuous_square.comp hp
  have hn : Continuous (fun z : I × WholeHalfHandleDomain r => z.2.1.2) := by fun_prop
  exact (h.fst.prodMk hn).prodMk h.snd

theorem collapse_start {r : ℝ} (q : WholeHalfHandleDomain r) : collapse 0 q = q := by
  simp [collapse,square_start]

theorem collapse_normal {r : ℝ} (u : I) (q : WholeHalfHandleDomain r) :
    (collapse u q).1.2 = q.1.2 := rfl

theorem collapse_fixed {r : ℝ} (u : I) (q : WholeHalfHandleDomain r)
    (h : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 ∨ (q.2:ℝ)=0) : collapse u q = q := by
  simp [collapse,square_fixed u (q.1.1,q.2) h]

theorem collapse_finish {r : ℝ} (q : WholeHalfHandleDomain r) :
    ((collapse 1 q).1.1:ℝ)=0 ∨ ((collapse 1 q).1.1:ℝ)=1 ∨ ((collapse 1 q).2:ℝ)=0 :=
  square_finish (q.1.1,q.2)

end Poincare4D.WholeHalfhandleRelativeCollapse
