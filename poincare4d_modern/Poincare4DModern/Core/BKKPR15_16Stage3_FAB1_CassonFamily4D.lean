import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_CassonArcsPackage4D
import Poincare4DModern.Core.BKKPR15_16Stage3SelectedMixedWhitneyFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D

/-! ## FAB1 — the selected family at the prepared Casson radius

### What this file settles

The owner's paste step `Stage3ActualMasterLocalOutput.
exists_next_balanced_state` is stated at **the radius of the state it is
instantiated with**, so the selected family `T` and the arcs `D` it is built
from have to live at the radius at which the master runs.

`T`'s own scale parameter `δW = p1aPreparedMixedWhitneyRadius η` is
*independent* of the state's radius: every field of
`Stage3SelectedMixedWhitneyFamily` is either a field of the framed discs
`T.framed k` (which live at `δW`) or one of `D.image`, `D.orientedDiscStripMap`,
`D.sphereStripMap` — and the last three are *literally* unchanged by
`weakenForCasson`, because every field of `Stage3MixedWhitneyArcs` mentions
the state only through `F₁`, `G₁`, `diag_dual_pt`, `discCrossBad` and
`sphereCrossBad`, all of which the weakening leaves literally unchanged.

So the *family* transports.  This file records that transport as a compiled
term and proves the four facts about it that the master consumes: the
supports, the framing, the collar, and the guide equations.

### Why the transport is a term and never a comparison

At a concrete radius, comparing two `Stage3MixedWhitneyArcs` structures — or
two `Stage3SelectedMixedWhitneyFamily` structures — forces the unifier to
unfold the weakened state, and the `isDefEq` search does not terminate
(measured: 8 000 000 heartbeats, failing tactic `isDefEq`).  The way round
is to **never ask for the comparison**: the transported family is a *term* of
the right type, and every fact needed downstream is stated about the
*original* arcs `D` and the *original* state `S`.

The label-indexed facts about the transported *arcs* are stated at an
*abstract* radius in `Core/BKKPR15_16Stage3_FAB1_TransportObstruction4D.lean`;
at the concrete prepared Casson radius only the *state-level* facts are
available (the file above).  This is a genuine, compiled restriction, not an
elaborator artefact: it is the reason the master is run at the **balanced**
radius on the original arcs, and the resulting state is then weakened to the
prepared Casson radius. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Transport
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-- **The mixed Whitney arcs transported to the prepared Casson radius.**

This is the term that appears in the `D` slot of the owner's actual-master
producer when the master is run at the prepared Casson radius.  It is a
*term*, so no comparison of two arc structures is ever requested. -/
def P1AFAB1_cassonArcsOf (D : Stage3MixedWhitneyArcs S) :
    Stage3MixedWhitneyArcs (S.weakenForCasson (δ' := p1aPreparedCassonRadius η)
      (h := P1AFAB1_casson_weakening_hypothesis η)) :=
  P1AFAB1_transportArcs (δ' := p1aPreparedCassonRadius η)
    (h := P1AFAB1_casson_weakening_hypothesis η) D

/-- **The selected family transported to the prepared Casson radius.**

The supports, the framing, the collar, the flip and the radius are carried
over verbatim; only the arcs in the `D` slot are the transported ones. -/
def P1AFAB1_cassonFamilyOf (T : Stage3SelectedMixedWhitneyFamily D
    (p1aPreparedMixedWhitneyRadius η)) :
    Stage3SelectedMixedWhitneyFamily (P1AFAB1_cassonArcsOf D)
      (p1aPreparedMixedWhitneyRadius η) where
  N := T.N
  N_cpt := T.N_cpt
  image_sub := fun k => by
    rw [P1AFAB1_transportArcs_image (P1AFAB1_casson_weakening_hypothesis η) _ k]
    exact T.image_sub k
  N_avoid := T.N_avoid
  N_pw := T.N_pw
  N_lf := T.N_lf
  N_small := T.N_small
  flip := T.flip
  radius := T.radius
  collar := T.collar
  framed := T.framed
  radius_pos := T.radius_pos
  radius_lt := T.radius_lt
  collar_smooth := T.collar_smooth
  collar_inj := T.collar_inj
  collar_regular := T.collar_regular
  collar_sub := T.collar_sub
  disc_eq := fun k s t h1 h2 => by
    rw [P1AFAB1_transportArcs_orientedDiscStripMap
      (P1AFAB1_casson_weakening_hypothesis η) _ k (T.flip k)]
    exact T.disc_eq k s t h1 h2
  sphere_eq := fun k t s h1 h2 => by
    rw [P1AFAB1_transportArcs_sphereStripMap
      (P1AFAB1_casson_weakening_hypothesis η) _ k]
    exact T.sphere_eq k t s h1 h2

/-- **The transported family's supports are the original supports.** -/
theorem P1AFAB1_cassonFamily_N (k : D.κ) :
    (P1AFAB1_cassonFamilyOf T).N k = T.N k := rfl

/-- **The transported family's framed discs are the original framed discs.** -/
theorem P1AFAB1_cassonFamily_framed (k : D.κ) :
    (P1AFAB1_cassonFamilyOf T).framed k = T.framed k := rfl

/-- **The transported family's collar is the original collar.** -/
theorem P1AFAB1_cassonFamily_collar (k : D.κ) :
    (P1AFAB1_cassonFamilyOf T).collar k = T.collar k := rfl

/-- **The transported family's radius is the original radius.** -/
theorem P1AFAB1_cassonFamily_radius (k : D.κ) :
    (P1AFAB1_cassonFamilyOf T).radius k = T.radius k := rfl

end Transport

#print axioms P1AFAB1_cassonFamily_N
#print axioms P1AFAB1_cassonFamily_framed
#print axioms P1AFAB1_cassonFamily_collar
#print axioms P1AFAB1_cassonFamily_radius

end Poincare4DModern.Core
