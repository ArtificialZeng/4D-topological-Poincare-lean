import Poincare4D.InteriorCollarCoordinates
import Poincare4D.AttachmentInteriorGluing

/-! Cartesian coordinates on the two half-space pieces of the proved
interior gluing model. No normal-radius inversion is used at disk zero. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentInterior

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates
open LocalPlumbingInwardCollar (Time zeroTime)
open AttachmentInteriorModel (E3 HalfLine zeroPoint InteriorFour)

def tangentHomeomorph : (ℝ × Plane) ≃ₜ E3 where
  toFun p := WithLp.toLp 2 ![p.1,p.2.re,p.2.im]
  invFun q := (q 0,⟨q 1,q 2⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> rfl
  right_inv q := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    exact continuous_pi fun i => by fin_cases i <;> fun_prop
  continuous_invFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous.prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).continuous.prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous))

def tangentCoordinates (a : TangentialSource) : E3 := tangentHomeomorph ((a.1:ℝ),(a.2:Plane))

theorem isOpenEmbedding_tangentCoordinates : IsOpenEmbedding tangentCoordinates :=
  tangentHomeomorph.isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)

def collarModelCoordinates (q : CollarSource) : HalfLine × E3 :=
  (ActualAttachmentEdge.timeHalfLine q.2,tangentCoordinates q.1)

theorem isOpenEmbedding_collarModelCoordinates : IsOpenEmbedding collarModelCoordinates :=
  (ActualAttachmentEdge.isOpenEmbedding_timeHalfLine.prodMap isOpenEmbedding_tangentCoordinates).comp
    (Homeomorph.prodComm _ _).isOpenEmbedding

def modelTrace : Unit × E3 → HalfLine × E3 := Prod.map zeroPoint id

def modelMark (a : TangentialSource) : Unit × E3 := ((),tangentCoordinates a)

theorem injective_modelTrace : Function.Injective modelTrace := by
  intro a b h
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact congrArg (fun p : HalfLine × E3 => p.2) h

theorem collarModelCoordinates_trace (a : TangentialSource) :
    collarModelCoordinates (trace a) = modelTrace (modelMark a) := rfl

theorem lift_model_trace (a : Unit × E3) (q : CollarSource)
    (h : modelTrace a = collarModelCoordinates q) :
    ∃ a₀ : TangentialSource, trace a₀ = q ∧ modelMark a₀ = a := by
  have ht : zeroTime = q.2 := Subtype.ext
    (congrArg (fun p : HalfLine × E3 => (p.1:ℝ)) h)
  have hq : trace q.1 = q := Prod.ext rfl ht
  refine ⟨q.1,hq,injective_modelTrace ?_⟩
  exact (collarModelCoordinates_trace q.1).symm.trans ((congrArg collarModelCoordinates hq).trans h.symm)

end Poincare4D.ActualAttachmentInterior
