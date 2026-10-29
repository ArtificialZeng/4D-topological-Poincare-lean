import FullFootNormalTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualImmersedNormalThickening ActualEmbeddedNormalNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Whole-foot injection and chart control are actual geometric inputs. The
SAME full family supplies a new subcore tube, including the foot CENTER. -/
theorem full_foot_room {d : ℂ → X} {S : Set ℂ} (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (hN : IsOpen N) (hNe : N⊆e.source)
    (c : ℂ) (r R : ℝ) (right : Bool) (hr : 0<r) (hrR : r<R)
    (hFoot : closedBall c r⊆S) (hInjective : InjOn d (closedBall c r))
    (hImage : MapsTo d (closedBall c r) N)
    (hAxis : ∀ z∈ball c R,e (d z)=axisValue right (z-c)) :
    Nonempty (FullFootRoom F e N c r R right) := by
  obtain ⟨T⟩ := sameFamilySubcoreTubeTarget_holds X d S F (closedBall c r)
    (isCompact_closedBall c r) hFoot hInjective N hN (by
      rintro _ ⟨z,hz,rfl⟩;exact hImage hz)
  let O := T.base∩ball c R
  have hO : IsOpen O := T.base_open.inter isOpen_ball
  have hKO : closedBall c r⊆O := fun z hz =>
    ⟨T.source_contains hz, (closedBall_subset_ball hrR) hz⟩
  let eta := T.radius/2
  have hEta : 0<eta := half_pos T.radius_pos
  have hEtaLt : eta<T.radius := half_lt_self T.radius_pos
  have hIn : O ×ˢ ball (0:ℂ) eta⊆T.base ×ˢ ball (0:ℂ) T.radius :=
    fun _ hp => ⟨hp.1.1,ball_subset_ball hEtaLt.le hp.2⟩
  have hMapsN : MapsTo F.H (O ×ˢ ball (0:ℂ) eta) N := fun _ hp => T.image_in (hIn hp)
  have hMapsE : MapsTo F.H (O ×ˢ ball (0:ℂ) eta) e.source := fun _ hp => hNe (hMapsN hp)
  have hLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) ICoord ∞ (e ∘ F.H)
      (O ×ˢ ball (0:ℂ) eta) := by
    intro p
    have he : IsLocalDiffeomorphAt JFour ICoord ∞ e (F.H p.val) :=
      ⟨e,hMapsE p.property,fun _ _ => rfl⟩
    exact IsLocalDiffeomorphAt.comp ICoord (ℂ × ℂ)
      (T.local_diffeomorph ⟨p.val,hIn p.property⟩) he
  have hInjH : InjOn F.H (T.base ×ˢ ball (0:ℂ) T.radius) :=
    injOn_iff_injective.mpr T.open_embedding.injective
  have hInj : InjOn (e ∘ F.H) (O ×ˢ ball (0:ℂ) eta) := by
    intro p hp q hq heq
    exact hInjH (hIn hp) (hIn hq)
      (e.toOpenPartialHomeomorph.injOn (hMapsE hp) (hMapsE hq) heq)
  refine ⟨{
    radius_pos := hr
    footTube := T
    base := O
    base_open := hO
    foot_inside := hKO
    base_tube := fun _ hz => hz.1
    base_coordinate := fun _ hz => hz.2
    normalRadius := eta
    normalRadius_pos := hEta
    normalRadius_lt := hEtaLt
    product_in_tube := hIn
    image_neighborhood := hMapsN
    image_chart := hMapsE
    smooth_transition := hLocal.contMDiffOn
    local_diffeomorph := hLocal
    open_embedding := open_embedding_of_local_homeomorph_on (e ∘ F.H) _
      (hO.prod isOpen_ball) hLocal.isLocalHomeomorphOn hInj
    zero_formula := ?_ }⟩
  intro z hz
  rw [T.zero z hz.1]
  exact hAxis z hz.2

/-- Source-wide normal-form axis law supplies TRUE branch injection on the
whole closed foot; not just the annulus and not a postulated self-branch interior. -/
theorem full_foot_room_from_plumbing
    (f g : ℂ → X) (A B : Set ℂ) (x y : ℂ) (q : X)
    (P : IsolatedMixedPlumbing f g A B x y q) (S : Set ℂ) (right : Bool)
    (F : FullDiskNormalFamily (if right then g else f) S)
    (hFoot : closedBall (if right then y else x) P.plumbing.radius⊆S) :
    Nonempty (FullFootRoom F P.plumbing.normalForm.chart P.neighborhood
      (if right then y else x) P.plumbing.radius P.plumbing.normalForm.radius right) := by
  have hAxisL : ∀ z∈ball x P.plumbing.normalForm.radius,
      P.plumbing.normalForm.chart (f z)=axisValue false (z-x) := by
    intro z hz
    have hu : z-x∈ball (0:ℂ) P.plumbing.normalForm.radius := by
      simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hz
    have heq : x+(z-x)=z := by abel
    simpa only [heq,axisValue,Bool.false_eq_true,ite_false] using P.plumbing.normalForm.left_axis (z-x) hu
  have hAxisR : ∀ z∈ball y P.plumbing.normalForm.radius,
      P.plumbing.normalForm.chart (g z)=axisValue true (z-y) := by
    intro z hz
    have hu : z-y∈ball (0:ℂ) P.plumbing.normalForm.radius := by
      simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hz
    have heq : y+(z-y)=z := by abel
    simpa only [heq,axisValue,ite_true] using P.plumbing.normalForm.right_axis (z-y) hu
  cases right
  · apply full_foot_room F P.plumbing.normalForm.chart P.neighborhood
      P.neighborhood_open P.neighborhood_chart x P.plumbing.radius P.plumbing.normalForm.radius false
      P.plumbing.radius_pos P.plumbing.radius_lt hFoot
    · intro z hz w hw heq
      have h := congrArg P.plumbing.normalForm.chart heq
      change P.plumbing.normalForm.chart (f z)=P.plumbing.normalForm.chart (f w) at h
      rw [hAxisL z (closedBall_subset_ball P.plumbing.radius_lt hz),
        hAxisL w (closedBall_subset_ball P.plumbing.radius_lt hw)] at h
      have hfst := congrArg Prod.fst h
      change z-x=w-x at hfst
      simpa only [sub_add_cancel] using congrArg (fun t : ℂ => t+x) hfst
    · exact left_source_mapsTo P
    · exact hAxisL
  · apply full_foot_room F P.plumbing.normalForm.chart P.neighborhood
      P.neighborhood_open P.neighborhood_chart y P.plumbing.radius P.plumbing.normalForm.radius true
      P.plumbing.radius_pos P.plumbing.radius_lt hFoot
    · intro z hz w hw heq
      have h := congrArg P.plumbing.normalForm.chart heq
      change P.plumbing.normalForm.chart (g z)=P.plumbing.normalForm.chart (g w) at h
      rw [hAxisR z (closedBall_subset_ball P.plumbing.radius_lt hz),
        hAxisR w (closedBall_subset_ball P.plumbing.radius_lt hw)] at h
      have hsnd := congrArg Prod.snd h
      change z-y=w-y at hsnd
      simpa only [sub_add_cancel] using congrArg (fun t : ℂ => t+y) hsnd
    · exact right_source_mapsTo P
    · exact hAxisR

end Poincare4D.ActualOriginalPlumbingNormalLoop
