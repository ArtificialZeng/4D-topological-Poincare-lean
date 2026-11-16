import SBA5R4ParentOutsideFace
import SBA5R4ModelNeighborhood
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem common_outside_from_centered_record (P : ParentCollarR2 sign k N) (τ : ℝ)
    (q : Ambient) (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e)
    (U : Set (SBase.Block sign)) (hU : IsOpen U) (hxU : P.G q ∈ U)
    (A : SBase.OutsideCoordinates sign ((rawParentChart P q.1.re).restr U)) : HasCommonBoundaryChart P τ e (P.G q) := by
  apply common_boundary_from_centered_phase P τ e q hq
  let c := (rawParentChart P q.1.re).restr U
  refine ⟨c,?_,compat_restr_right (compat_self _) U hU,?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hU]
    exact ⟨parent_center_source P q hq,hxU⟩
  · apply outside_coordinates_compat_shape c e A _ he
    intro o ho
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at ho
    exact parent_raw_outside_base_lt P q.1.re o ho.1

theorem boundaryOutsideCaseTargetR4_of_records
    (hCone : BoundaryConeCaseTargetR4)
    (hrecords : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
      ParentJunctionCertified P → ∀ q : Ambient,
      q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε → q.1.im = 0 →
      (1/2 : ℝ) < q.1.re → q.1.re < 1 →
      ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
        Nonempty (SBase.OutsideCoordinates sign ((rawParentChart P q.1.re).restr U))) : BoundaryOutsideCaseTargetR4 := by
  apply boundaryOutsideCaseTargetR4_of_interior_and_cone ?_ hCone
  intro n sign k N P hP τ e he q hq hz hl hr hs ht
  obtain ⟨U,hU,hxU,⟨A⟩⟩ := hrecords n sign k N P hP q hq hz hl hr
  exact common_outside_from_centered_record P τ q hq e he U hU hxU A
end Poincare4D.SBA5.R4
