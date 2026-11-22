import GPLUpdate

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
  {M : IntersectionAmbient X} {f : C(A, X)} (S : ImmersedSurface M f) (D : Geometry M)

private theorem source_transition_at (p a : A) (hp : a ∈ (S.source.chart p).source)
    (ha : a ∈ (S.source.chart a).source) :
    ContDiffAt ℝ ∞ (S.source.chart a ∘ (S.source.chart p).symm) (S.source.chart p a) := by
  let u := S.source.chart p
  let v := S.source.chart a
  apply (S.source.smooth_transition p a).contDiffAt
    ((u.symm.trans v).open_source.mem_nhds ?_)
  refine ⟨u.map_source hp, ?_⟩
  change u.symm (u a) ∈ v.source
  rwa [u.left_inv hp]

/-- The literal read in a fixed source chart and a fixed ambient atlas slot
is smooth on their entire common open domain. -/
theorem literalPieceRead_smooth (p : A) (i : Fin D.atlas.count) :
    ContDiffOn ℝ ∞
      (M.charts.chart (D.atlas.anchor i) ∘ M.into ∘ f ∘ (S.source.chart p).symm)
      ((S.source.chart p).target ∩
        (M.into ∘ f ∘ (S.source.chart p).symm) ⁻¹' (M.charts.chart (D.atlas.anchor i)).source) := by
  intro z hz
  let u := S.source.chart p
  let a := u.symm z
  let x := M.into (f a)
  let v := S.source.chart a
  let c := M.charts.chart x
  let e := M.charts.chart (D.atlas.anchor i)
  let read := M.into ∘ f ∘ u.symm
  have hzu : z ∈ u.target := hz.1
  have hau : a ∈ u.source := u.map_target hzu
  have ha := S.source.source_subset p hau
  have hav : a ∈ v.source := S.source.mem_source a ha
  have hxc : x ∈ c.source := M.charts.mem_source x (S.image_regular a ha)
  have hxe : x ∈ e.source := hz.2
  have huaz : u a = z := u.right_inv hzu
  have hA := source_transition_at S p a hau hav
  rw [huaz] at hA
  have hB := transition_smooth_at M.charts x (D.atlas.anchor i) x hxc hxe
  let F := sheetCoordinates M S.source f a (f a)
  have hF : ContDiffAt ℝ ∞ F ((v ∘ u.symm) z) := S.smooth a ha
  have hFval : (F ∘ (v ∘ u.symm)) z = c x := by
    change c (M.into (f (v.symm (v a)))) = c x
    rw [v.left_inv hav]
  rw [← hFval] at hB
  have hbare : ContinuousAt read z :=
    (M.into.continuous.comp f.continuous).continuousAt.comp (u.symm.continuousAt hzu)
  have heq : e ∘ read =ᶠ[nhds z] (e ∘ c.symm) ∘ (F ∘ (v ∘ u.symm)) := by
    filter_upwards [(u.symm.continuousAt hzu).eventually (v.open_source.mem_nhds hav),
      hbare.eventually (c.open_source.mem_nhds hxc)] with w hw hc
    change e (read w) = e (c.symm (c (M.into (f (v.symm (v (u.symm w)))))))
    rw [v.left_inv hw]
    change e (read w) = e (c.symm (c (read w)))
    rw [c.left_inv hc]
  exact ((hB.comp z (hF.comp z hA)).congr_of_eventuallyEq heq).contDiffWithinAt

/-- A regular point lies in the interior of a genuine compact source piece,
using its own source chart and one original finite atlas slot. -/
theorem pieceAtRegular (a : A) (ha : a ∈ S.source.regular) :
    ∃ p : Piece D S, p.center = a ∧ a ∈ interior p.compactSet := by
  let u := S.source.chart a
  have hua : a ∈ u.source := S.source.mem_source a ha
  obtain ⟨i, hi⟩ := D.atlas.cover _ (S.image_regular a ha)
  let e := M.charts.chart (D.atlas.anchor i)
  let read := M.into ∘ f ∘ u.symm
  let U := u.target ∩ read ⁻¹' e.source
  have hread : ContinuousOn read u.target :=
    (M.into.continuous.comp f.continuous).comp_continuousOn u.continuousOn_symm
  have hU : IsOpen U := hread.isOpen_inter_preimage u.open_target e.open_source
  have hza : u a ∈ U := by
    refine ⟨u.map_source hua, ?_⟩
    change M.into (f (u.symm (u a))) ∈ e.source
    rwa [u.left_inv hua]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU (u a) hza
  let L := closedBall (u a) (r / 2)
  have hLU : L ⊆ U := fun z hz => hrU
    (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hr)))
  have hLt : L ⊆ u.target := fun _ hz => (hLU hz).1
  have hcL : IsCompact L := isCompact_closedBall _ _
  obtain ⟨F, hF, heq⟩ := extend_near_compact hcL hU hLU (e ∘ read) (literalPieceRead_smooth S D a i)
  let V := U ∩ interior {z | F z = e (read z)}
  have hLV : L ⊆ V := fun z hz =>
    ⟨hLU hz, mem_interior_iff_mem_nhds.mpr (heq z hz)⟩
  let K := u.symm '' L
  let p : Piece D S :=
    { center := a
      compactSet := K
      compact := hcL.image_of_continuousOn (u.continuousOn_symm.mono hLt)
      in_source := by
        rintro _ ⟨z, hz, rfl⟩
        exact u.map_target (hLt hz)
      slot := i
      parameterOpen := V
      open_parameter := hU.inter isOpen_interior
      in_target := fun _ hz => hz.1.1
      parameter_cover := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [u.right_inv (hLt hz)]
        exact hLV hz
      image_in_chart := fun _ hz => hz.1.2
      extension := F
      smooth_extension := hF
      coordinates := by
        intro z hz
        have he : z ∈ {w | F w = e (read w)} := interior_subset hz.2
        exact he }
  refine ⟨p, rfl, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset
    (((u.continuousOn.isOpen_inter_preimage u.open_source isOpen_ball).mem_nhds
      ⟨hua, mem_ball_self (half_pos hr)⟩) :
      u.source ∩ u ⁻¹' ball (u a) (r / 2) ∈ nhds a)
  intro y hy
  exact ⟨u y, ball_subset_closedBall hy.2, u.left_inv hy.1⟩

/-- Every literal compact subset of the original regular source has a finite
GPL window. The packet also applies to the empty compact set. -/
theorem compactWindow_holds (K : Set A) (hK : IsCompact K) (hr : K ⊆ S.source.regular) :
    ∃ W : Window D S, W.window = K := by
  classical
  choose p _ hp using fun a : K => pieceAtRegular S D a.val (hr a.property)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun a => interior (p a).compactSet)
    (fun _ => isOpen_interior) (fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, hp ⟨a, ha⟩⟩)
  let e := Fintype.equivFin ↥s
  refine ⟨⟨K, hK, hr, Fintype.card ↥s, fun i => p (e.symm i).val, ?_⟩, rfl⟩
  intro a ha
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.mp (hs ha)
  exact mem_iUnion.mpr ⟨e ⟨x, hx⟩, by simpa only [Equiv.symm_apply_apply] using hax⟩

end Poincare4D.GPL.Global
