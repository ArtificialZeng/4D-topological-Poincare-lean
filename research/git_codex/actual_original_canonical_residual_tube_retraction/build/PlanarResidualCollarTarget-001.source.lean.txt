import OriginalFiniteSourceForget
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval

/-- Original finite positive closed source feet, strictly inside the original
outer disk and pairwise disjoint, including the possible EMPTY index. -/
structure PlanarHoles (outer : ℝ) (ι : Type) where
  finite_index : Finite ι
  outer_pos : 0<outer
  center : ι → ℂ
  radius : ι → ℝ
  radius_pos : ∀ i,0<radius i
  closed_disjoint : Pairwise (fun i j => Disjoint (closedBall (center i) (radius i))
    (closedBall (center j) (radius j)))
  closed_inside : ∀ i,closedBall (center i) (radius i)⊆ball (0:ℂ) outer

def planarResidual {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) : Set ℂ :=
  closedBall (0:ℂ) outer \ ⋃ i,ball (P.center i) (P.radius i)

def planarCollar {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (delta : ℝ) : Set ℂ :=
  ball (0:ℂ) (outer+delta) \ ⋃ i,closedBall (P.center i) (P.radius i-delta)

def outerProjection (outer : ℝ) (z : ℂ) : ℂ :=
  (outer/max outer ‖z‖) • z

def holeProjection {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (i : ι) (z : ℂ) : ℂ :=
  P.center i + (max (P.radius i) ‖z-P.center i‖ / ‖z-P.center i‖) • (z-P.center i)

/-- Finite sum of actual radial displacements. At most one inner displacement
is nonzero; boundary formulas match identity. No successful retraction input. -/
def radialRetraction {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (z : ℂ) : ℂ := by
  let : Finite ι := P.finite_index
  letI : Fintype ι := Fintype.ofFinite ι
  exact outerProjection outer z + ∑ i,holeProjection P i z-z

/-- Actual normalized collar in caller OPEN and genuine pointwise-fixed
continuous strong deformation, with literal radial/source parameter formulas. -/
structure PlanarStrongCollar {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (W : Set ℂ) where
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
  retract_value : ∀ z,(retract z).val=radialRetraction P z.val
  retract_fixed : ∀ z : planarResidual P,(retract ⟨z.val,residual_in z.property⟩).val=z.val
  homotopy : I × planarCollar P delta → planarCollar P delta
  homotopy_continuous : Continuous homotopy
  homotopy_line : ∀ p,(homotopy p).val=
    (1-(p.1:ℝ)) • p.2.val+(p.1:ℝ) • (retract p.2).val
  homotopy_zero : ∀ z,homotopy (0,z)=z
  homotopy_one : ∀ z,(homotopy (1,z)).val=(retract z).val
  homotopy_fixed : ∀ (t : I) (z : planarResidual P),
    (homotopy (t,⟨z.val,residual_in z.property⟩)).val=z.val

def planarStrongCollarTarget : Prop :=
  ∀ (outer : ℝ) (ι : Type) (P : PlanarHoles outer ι) (W : Set ℂ),
    IsOpen W → planarResidual P⊆W → Nonempty (PlanarStrongCollar P W)

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.planarStrongCollarTarget
