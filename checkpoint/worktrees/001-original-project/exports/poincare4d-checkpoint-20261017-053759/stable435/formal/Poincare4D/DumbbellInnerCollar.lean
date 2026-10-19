import Poincare4D.DumbbellBoundary
import DifferentialGeometry.Topology.ClosedBall.AnnulusHomeomorph

/-! A genuine global inward collar of the actual marked dumbbell ball.
This uses the already proved intrinsic closed-ball parameterization and
does not assume or construct an exterior collar. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellInnerCollar
open Set Metric Topology
open DifferentialGeometry.Topology
abbrev E3 := CocoreBall.E3
abbrev S3 := CocoreSphereChart.S3
abbrev Boundary := sphere (0 : E3) 1
abbrev Time := Icc (0 : ℝ) (1/2)

def timeRadius : Time ≃ₜ Icc (1/2 : ℝ) 1 where
  toFun t := ⟨1-(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
  invFun r := ⟨1-(r:ℝ),by constructor <;> linarith [r.property.1,r.property.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv r := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.sub continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.sub continuous_subtype_val

def annulusParameters : Boundary × Time ≃ₜ {x : E3 | ‖x‖ ∈ Icc (1/2 : ℝ) 1} :=
  ((Homeomorph.refl Boundary).prodCongr timeRadius).trans
    (sphereProdIccHomeomorphAnnulus (1/2) 1 (by norm_num))

theorem annulusParameters_value (p : Boundary × Time) :
    (annulusParameters p : E3) = (1-(p.2:ℝ)) • (p.1:E3) := rfl

def ballParameters (p : Boundary × Time) : closedBall (0 : E3) 1 :=
  ⟨annulusParameters p,mem_closedBall_zero_iff.mpr (annulusParameters p).property.2⟩

theorem continuous_ballParameters : Continuous ballParameters :=
  (continuous_subtype_val.comp annulusParameters.continuous).subtype_mk _

theorem injective_ballParameters : Function.Injective ballParameters := by
  intro p q hpq
  exact annulusParameters.injective (Subtype.ext
    (congrArg (fun q : closedBall (0:E3) 1 => (q:E3)) hpq))

theorem norm_ballParameters (p : Boundary × Time) :
    ‖(ballParameters p : E3)‖ = 1-(p.2:ℝ) := by
  change ‖(1-(p.2:ℝ)) • (p.1:E3)‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by linarith [p.2.property.2]),
    mem_sphere_zero_iff_norm.mp p.1.property,mul_one]

def tube (negative : Bool) : C(Boundary × Time,S3) :=
  (CutDumbbell.sphereBall negative).comp ⟨ballParameters,continuous_ballParameters⟩

theorem isClosedEmbedding_tube (negative : Bool) : IsClosedEmbedding (tube negative) :=
  (tube negative).continuous.isClosedEmbedding
    ((CutDumbbell.isClosedEmbedding_sphereBall negative).injective.comp injective_ballParameters)

theorem tube_zero (negative : Bool) (p : Boundary) :
    tube negative (p,⟨0,by norm_num⟩) = CutDumbbell.sphereBoundary negative p := by
  change CutDumbbell.sphereBall negative (ballParameters (p,⟨0,by norm_num⟩)) =
    CutDumbbell.sphereBall negative ⟨p.val,sphere_subset_closedBall p.property⟩
  apply congrArg (CutDumbbell.sphereBall negative)
  apply Subtype.ext
  change (1-(0:ℝ)) • (p:E3) = (p:E3)
  simp

theorem tube_mem_ball (negative : Bool) (p : Boundary × Time) :
    tube negative p ∈ range (CutDumbbell.sphereBall negative) :=
  mem_range_self (ballParameters p)

theorem tube_mem_boundary_iff (negative : Bool) (p : Boundary × Time) :
    tube negative p ∈ range (CutDumbbell.sphereBoundary negative) ↔ (p.2:ℝ) = 0 := by
  rw [CutDumbbell.range_sphereBoundary]
  change CutDumbbell.sphereBall negative (ballParameters p) ∈
    frontier (range (CutDumbbell.sphereBall negative)) ↔ _
  rw [CutDumbbell.sphereBall_mem_frontier_iff,mem_sphere_zero_iff_norm,norm_ballParameters]
  constructor <;> intro h <;> linarith

theorem tube_mem_interior_iff (negative : Bool) (p : Boundary × Time) :
    tube negative p ∈ interior (range (CutDumbbell.sphereBall negative)) ↔ 0 < (p.2:ℝ) := by
  change CutDumbbell.sphereBall negative (ballParameters p) ∈
    interior (range (CutDumbbell.sphereBall negative)) ↔ _
  rw [CutDumbbell.sphereBall_mem_interior_iff,mem_ball_zero_iff,norm_ballParameters]
  constructor <;> intro h <;> linarith

def initialTimes : Set (Boundary × Time) := {p | (p.2:ℝ) < 1/2}

theorem image_ballParameters_initialTimes :
    ballParameters '' initialTimes =
      {q : closedBall (0:E3) 1 | (1/2:ℝ) < ‖(q:E3)‖} := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change (1/2:ℝ) < ‖(ballParameters p:E3)‖
    rw [norm_ballParameters]
    change (p.2:ℝ) < 1/2 at hp
    linarith
  · intro hq
    change (1/2:ℝ) < ‖(q:E3)‖ at hq
    let a : {x : E3 | ‖x‖ ∈ Icc (1/2:ℝ) 1} :=
      ⟨q.val,hq.le,mem_closedBall_zero_iff.mp q.property⟩
    let p := annulusParameters.symm a
    have he : ballParameters p = q :=
      Subtype.ext (congrArg (fun z : {x : E3 | ‖x‖ ∈ Icc (1/2:ℝ) 1} => (z:E3))
        (annulusParameters.apply_symm_apply a))
    refine ⟨p,?_,he⟩
    have hn := norm_ballParameters p
    rw [he] at hn
    change (p.2:ℝ) < 1/2
    linarith

def ballHomeomorph (negative : Bool) :
    closedBall (0:E3) 1 ≃ₜ range (CutDumbbell.sphereBall negative) :=
  (CutDumbbell.isClosedEmbedding_sphereBall negative).isEmbedding.toHomeomorph

def tubeInBall (negative : Bool) (p : Boundary × Time) :
    range (CutDumbbell.sphereBall negative) := ballHomeomorph negative (ballParameters p)

theorem tubeInBall_value (negative : Bool) (p : Boundary × Time) :
    (tubeInBall negative p:S3) = tube negative p := rfl

/-- The initial strip is genuinely open relative to the whole closed
ball, including its marked boundary, rather than only in its own image. -/
theorem isOpen_initialStrip (negative : Bool) :
    IsOpen (tubeInBall negative '' initialTimes) := by
  change IsOpen ((ballHomeomorph negative ∘ ballParameters) '' initialTimes)
  rw [image_comp,image_ballParameters_initialTimes]
  exact (ballHomeomorph negative).isOpenMap _
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))

def boundaryInBall (negative : Bool) (p : Boundary) : range (CutDumbbell.sphereBall negative) :=
  ballHomeomorph negative ⟨p.val,sphere_subset_closedBall p.property⟩

theorem boundaryInBall_value (negative : Bool) (p : Boundary) :
    (boundaryInBall negative p:S3) = CutDumbbell.sphereBoundary negative p := rfl

theorem boundary_mem_initialStrip (negative : Bool) (p : Boundary) :
    boundaryInBall negative p ∈ tubeInBall negative '' initialTimes := by
  refine ⟨(p,⟨0,by norm_num⟩),by norm_num [initialTimes],?_⟩
  apply Subtype.ext
  exact tube_zero negative p

end Poincare4D.DumbbellInnerCollar
