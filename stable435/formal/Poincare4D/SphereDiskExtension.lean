import Poincare4D.StereographicCompactification
import DifferentialGeometry.Topology.Homeomorph.PlanarExtension
import DifferentialGeometry.Topology.Homeomorph.SphereExtension

/-! Extend an actual marked spherical disk using the same stereographic
coordinates before and after planar extension. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SphereDiskExtension
open Set Metric Topology
open DifferentialGeometry.Topology

def planarMap (p:S2) (e:OpenPartialHomeomorph Plane S2) :
    OpenPartialHomeomorph Plane Plane := e.trans (chart p)

theorem closedBall_subset_planarMap_source (p:S2) (e:OpenPartialHomeomorph Plane S2)
    {r:ℝ} (hs:closedBall (0:Plane) r ⊆ e.source)
    (hp:∀x∈closedBall (0:Plane) r, e x ≠ p) :
    closedBall (0:Plane) r ⊆ (planarMap p e).source := by
  intro x hx
  exact ⟨hs hx,by simpa using hp x hx⟩

/-- Pointwise spherical extension on the entire closed disk. Its domain disk
uses the prescribed source pole q; the target uses the actual omitted pole p. -/
theorem exists_sphere_homeomorph (p q:S2) (e:OpenPartialHomeomorph Plane S2)
    {r:ℝ} (hr:0<r) (hs:closedBall (0:Plane) r ⊆ e.source)
    (hp:∀x∈closedBall (0:Plane) r, e x ≠ p) :
    ∃J:S2 ≃ₜ S2, J q = p ∧
      ∀x∈closedBall (0:Plane) r, J ((chart q).symm x) = e x := by
  obtain ⟨F,hF⟩ := (planarMap p e).exists_homeomorph_eqOn_closedBall 0 hr
    (closedBall_subset_planarMap_source p e hs hp)
  refine ⟨transport p q F,transport_pole p q F,?_⟩
  intro x hx
  rw [transport_inverse,hF hx]
  change (chart p).symm (chart p (e x)) = e x
  exact (chart p).left_inv (by simpa using hp x hx)

/-- Alexander extension retains the entire same marked disk on the boundary
of the genuine closed three-ball, in both directions. -/
theorem exists_ball_homeomorph (p q:S2) (e:OpenPartialHomeomorph Plane S2)
    {r:ℝ} (hr:0<r) (hs:closedBall (0:Plane) r ⊆ e.source)
    (hp:∀x∈closedBall (0:Plane) r, e x ≠ p) :
    ∃J:closedBall (0:E3) 1 ≃ₜ closedBall (0:E3) 1,
      (∀x∈closedBall (0:Plane) r,
        J ⟨(chart q).symm x,sphere_subset_closedBall ((chart q).symm x).property⟩ =
          ⟨e x,sphere_subset_closedBall (e x).property⟩) ∧
      (∀x∈closedBall (0:Plane) r,
        J.symm ⟨e x,sphere_subset_closedBall (e x).property⟩ =
          ⟨(chart q).symm x,sphere_subset_closedBall ((chart q).symm x).property⟩) := by
  obtain ⟨F,_,hF⟩ := exists_sphere_homeomorph p q e hr hs hp
  let J := closedBallHomeomorphExtension F
  have hj : ∀x∈closedBall (0:Plane) r,
      J ⟨(chart q).symm x,sphere_subset_closedBall ((chart q).symm x).property⟩ =
        ⟨e x,sphere_subset_closedBall (e x).property⟩ := by
    intro x hx
    dsimp only [J]
    rw [closedBallHomeomorphExtension_apply_sphere]
    exact Subtype.ext (congrArg (fun y:S2 => (y:E3)) (hF x hx))
  refine ⟨J,hj,?_⟩
  intro x hx
  apply J.injective
  rw [J.apply_symm_apply,hj x hx]

/-- Two genuine spherical disk charts with the same closed-disk parameters
are compared by a homeomorphism of the whole closed three-ball. -/
theorem exists_ball_homeomorph_between_charts (p q:S2)
    (e f:OpenPartialHomeomorph Plane S2) {r:ℝ} (hr:0<r)
    (he:closedBall (0:Plane) r ⊆ e.source)
    (hf:closedBall (0:Plane) r ⊆ f.source)
    (hp:∀x∈closedBall (0:Plane) r, e x ≠ p)
    (hq:∀x∈closedBall (0:Plane) r, f x ≠ q) :
    ∃J:closedBall (0:E3) 1 ≃ₜ closedBall (0:E3) 1,
      (∀x∈closedBall (0:Plane) r,
        J ⟨e x,sphere_subset_closedBall (e x).property⟩ =
          ⟨f x,sphere_subset_closedBall (f x).property⟩) ∧
      (∀x∈closedBall (0:Plane) r,
        J.symm ⟨f x,sphere_subset_closedBall (f x).property⟩ =
          ⟨e x,sphere_subset_closedBall (e x).property⟩) := by
  obtain ⟨E,_,hE⟩ := exists_ball_homeomorph p p e hr he hp
  obtain ⟨F,hF,_⟩ := exists_ball_homeomorph q p f hr hf hq
  let J := E.symm.trans F
  have hj : ∀x∈closedBall (0:Plane) r,
      J ⟨e x,sphere_subset_closedBall (e x).property⟩ =
        ⟨f x,sphere_subset_closedBall (f x).property⟩ := by
    intro x hx
    change F (E.symm _) = _
    rw [hE x hx,hF x hx]
  refine ⟨J,hj,?_⟩
  intro x hx
  apply J.injective
  rw [J.apply_symm_apply,hj x hx]

end Poincare4D.SphereDiskExtension
