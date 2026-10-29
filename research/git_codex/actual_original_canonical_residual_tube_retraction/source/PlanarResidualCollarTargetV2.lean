import PlanarResidualCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval

/-- Corrected literal sum of radial DISPLACEMENTS. The parentheses are essential:
V1 parsed subtraction OUTSIDE the sum and fails already with EMPTY holes.
V1 source remains immutable for provenance; no V1 producer is accepted. -/
def radialRetractionV2 {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (z : ℂ) : ℂ := by
  let : Finite ι := P.finite_index
  letI : Fintype ι := Fintype.ofFinite ι
  exact outerProjection outer z + ∑ i,(holeProjection P i z-z)

/-- Same mathematical contract as V1 with the corrected literal radial formula.
No hypothesis strengthened, no all-time/empty-index/marking requirement dropped. -/
structure PlanarStrongCollarV2 {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (W : Set ℂ) where
  delta : ℝ
  delta_pos : 0<delta
  delta_outer : delta<outer/2
  delta_holes : ∀ i,delta<P.radius i
  residual_compact : IsCompact (planarResidual P)
  base_open : IsOpen (planarCollar P delta)
  residual_in : planarResidual P⊆planarCollar P delta
  base_in : planarCollar P delta⊆W
  retract : planarCollar P delta → planarResidual P
  retract_continuous : Continuous retract
  retract_value : ∀ z,(retract z).val=radialRetractionV2 P z.val
  retract_fixed : ∀ z : planarResidual P,(retract ⟨z.val,residual_in z.property⟩).val=z.val
  homotopy : I × planarCollar P delta → planarCollar P delta
  homotopy_continuous : Continuous homotopy
  homotopy_line : ∀ p,(homotopy p).val=
    (1-(p.1:ℝ)) • p.2.val+(p.1:ℝ) • (retract p.2).val
  homotopy_zero : ∀ z,homotopy (0,z)=z
  homotopy_one : ∀ z,(homotopy (1,z)).val=(retract z).val
  homotopy_fixed : ∀ (t : I) (z : planarResidual P),
    (homotopy (t,⟨z.val,residual_in z.property⟩)).val=z.val

def planarStrongCollarTargetV2 : Prop :=
  ∀ (outer : ℝ) (ι : Type) (P : PlanarHoles outer ι) (W : Set ℂ),
    IsOpen W → planarResidual P⊆W → Nonempty (PlanarStrongCollarV2 P W)

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.planarStrongCollarTargetV2
