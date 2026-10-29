import JointCellInteriorTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalFootCell

lemma interior_closed_polydisk {r : ℝ} (hr : 0<r) :
    interior (closedPolydisk r)=openPolydisk r := by
  rw [closedPolydisk,interior_prod_eq,interior_closedBall (0:ℂ) hr.ne']
  rfl

lemma closure_open_polydisk {r : ℝ} (hr : 0<r) :
    closure (openPolydisk r)=closedPolydisk r := by
  rw [openPolydisk,closure_prod_eq,closure_ball (0:ℂ) hr.ne']

lemma open_polydisk_subset_closed (r : ℝ) : openPolydisk r⊆closedPolydisk r :=
  fun _ h => ⟨ball_subset_closedBall h.1,ball_subset_closedBall h.2⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : ℂ → X} {S C : Set ℂ} {x y : ℂ} {q : X}

omit [T2Space X] in
lemma mixed_interior_isImage (P : IsolatedMixedPlumbing f g S C x y q) :
    P.plumbing.normalForm.chart.toOpenPartialHomeomorph.IsImage
      (interior (mixedCell P)) (openPolydisk P.plumbing.radius) := by
  simpa only [interior_closed_polydisk P.plumbing.radius_pos] using
    (original_cell_isImage P).interior

omit [T2Space X] in
lemma mixed_interior_chart_source (P : IsolatedMixedPlumbing f g S C x y q) :
    interior (mixedCell P)⊆P.plumbing.normalForm.chart.source :=
  interior_subset.trans (mixedCell_chart_source P)

omit [T2Space X] in
lemma mixed_interior_chart (P : IsolatedMixedPlumbing f g S C x y q) :
    interior (mixedCell P)=P.plumbing.normalForm.chart.source ∩
      P.plumbing.normalForm.chart ⁻¹' openPolydisk P.plumbing.radius := by
  ext z
  constructor
  · intro hz
    exact ⟨mixed_interior_chart_source P hz,
      (mixed_interior_isImage P (mixed_interior_chart_source P hz)).mpr hz⟩
  · rintro ⟨hz,hv⟩
    exact (mixed_interior_isImage P hz).mp hv

omit [T2Space X] in
lemma mixed_interior_chart_maps (P : IsolatedMixedPlumbing f g S C x y q) :
    MapsTo P.plumbing.normalForm.chart (interior (mixedCell P))
      (openPolydisk P.plumbing.radius) := fun _ hz =>
  (mixed_interior_isImage P (mixed_interior_chart_source P hz)).mpr hz

omit [T2Space X] in
lemma mixed_interior_inverse_maps (P : IsolatedMixedPlumbing f g S C x y q) :
    MapsTo (H0 P.plumbing.normalForm) (openPolydisk P.plumbing.radius)
      (interior (mixedCell P)) := by
  intro u hu
  have ht := P.plumbing.closed_target (open_polydisk_subset_closed _ hu)
  have hs := P.plumbing.normalForm.chart.toOpenPartialHomeomorph.map_target ht
  apply (mixed_interior_isImage P hs).mp
  change P.plumbing.normalForm.chart (P.plumbing.normalForm.chart.symm u)∈_
  have heq : P.plumbing.normalForm.chart (P.plumbing.normalForm.chart.symm u)=u :=
    P.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv ht
  rwa [heq]

omit [T2Space X] in
/-- Literal old native chart and inverse on the ACTUAL ambient interior. -/
def mixedInteriorHomeomorph (P : IsolatedMixedPlumbing f g S C x y q) :
    {z : X // z∈interior (mixedCell P)} ≃ₜ
      {u : ℂ × ℂ // u∈openPolydisk P.plumbing.radius} where
  toFun z := ⟨P.plumbing.normalForm.chart z.val,mixed_interior_chart_maps P z.property⟩
  invFun u := ⟨H0 P.plumbing.normalForm u.val,mixed_interior_inverse_maps P u.property⟩
  left_inv z := Subtype.ext (P.plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv
    (mixed_interior_chart_source P z.property))
  right_inv u := Subtype.ext (P.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
    (P.plumbing.closed_target (open_polydisk_subset_closed _ u.property)))
  continuous_toFun := (P.plumbing.normalForm.chart.contMDiffOn.continuousOn.mono
    (mixed_interior_chart_source P)).domRestrict.subtype_mk _
  continuous_invFun := (P.plumbing.normalForm.chart.symm.contMDiffOn.continuousOn.mono
    (fun _ hu => P.plumbing.closed_target (open_polydisk_subset_closed _ hu))).domRestrict.subtype_mk _

/-- True strict-box density and actual chart image, with no extra chart-boundary
points because the original entire closed cell is compact/closed in X. -/
lemma closure_mixed_interior (P : IsolatedMixedPlumbing f g S C x y q) :
    closure (interior (mixedCell P))=mixedCell P := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset (mixedCell_isCompact P).isClosed
  · intro z hz
    have h := (mixed_interior_isImage P).closure (mixedCell_chart_source P hz)
    rw [closure_open_polydisk P.plumbing.radius_pos] at h
    exact h.mp (mixedCell_chart_mapsTo P hz)

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.mixedInteriorHomeomorph
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.closure_mixed_interior
