import H2KSlabGeometry

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

namespace CoordinateFootprint

variable {D : Type} [TopologicalSpace D] [ChartedSpace Euclidean4 D]

theorem mark_footprint_source (B : H2L.CoordinateFootprint D) :
    B.carrier ⊆ (chartAt Euclidean4 B.centre).source := by
  rintro _ ⟨z,hz,rfl⟩
  exact (chartAt Euclidean4 B.centre).map_target (B.target hz)

theorem mark_footprint_image (B : H2L.CoordinateFootprint D) :
    chartAt Euclidean4 B.centre '' B.carrier =
      Metric.closedBall (chartAt Euclidean4 B.centre B.centre) B.radius := by
  let e := chartAt Euclidean4 B.centre
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change e (e.symm z) ∈ Metric.closedBall (e B.centre) B.radius
    rwa [e.right_inv (B.target hz)]
  · exact fun z hz => ⟨e.symm z,mem_image_of_mem _ hz,e.right_inv (B.target hz)⟩

theorem mark_footprint_interior_image (B : H2L.CoordinateFootprint D) :
    chartAt Euclidean4 B.centre '' interior B.carrier ⊆
      Metric.ball (chartAt Euclidean4 B.centre B.centre) B.radius := by
  rw [← interior_closedBall _ B.positive.ne']
  apply interior_maximal
  · rw [← mark_footprint_image B]
    exact image_mono interior_subset
  · exact (chartAt Euclidean4 B.centre).isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans (mark_footprint_source B))

/-- Two allowed coordinate footprints can be externally tangent. Their
contact is proper in one boundary sphere. They fit inside any nonempty
open choice window on the actual end. -/
theorem mark_touching_footprints {V : Set D} (hV : IsOpen V) (h : V.Nonempty) :
    ∃ A B : H2L.CoordinateFootprint D, A.carrier ⊆ V ∧ B.carrier ⊆ V ∧
      (A.carrier ∩ B.carrier).Nonempty ∧ Disjoint A.carrier (interior B.carrier) ∧
      (frontier B.carrier \ A.carrier).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨K,hK,Ksub⟩ := H2L.CoordinateFootprint.within hV hx
  let e := chartAt Euclidean4 K.centre
  let c := e K.centre
  let G := Metric.ball c K.radius ∩ {z : Euclidean4 | c 0 < z 0}
  have hG : IsOpen G :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  have hGt : G ⊆ e.target := fun _ hz => K.target (Metric.ball_subset_closedBall hz.1)
  let v := c + EuclideanSpace.single 0 (K.radius/2)
  have hv : v ∈ G := by
    constructor
    · change dist v c < K.radius
      rw [dist_eq_norm]
      simpa [v,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos K.positive] using
        (half_lt_self K.positive)
    · change c 0 < v 0
      simp [v,PiLp.add_apply,K.positive]
  let W := e.symm '' G
  have hW : IsOpen W := e.isOpen_image_symm_of_subset_target hG hGt
  obtain ⟨A,_,hA⟩ := H2L.CoordinateFootprint.within hW (mem_image_of_mem _ hv)
  have hAV : A.carrier ⊆ V := hA.trans ((image_mono (fun _ hz => Metric.ball_subset_closedBall hz.1)).trans Ksub)
  have hAs : A.carrier ⊆ e.source := hA.trans (fun y ⟨z,hz,he⟩ => he ▸ e.map_target (hGt hz))
  have hAe : e '' A.carrier ⊆ G := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,rfl⟩ := hA hp
    simpa only [e.right_inv (hGt hq)] using hq
  have hAec := A.compact.image_of_continuousOn (e.continuousOn.mono hAs)
  have hAne := A.contains.mono (interior_subset : interior A.carrier ⊆ A.carrier)
  obtain ⟨z,hz,hzmin⟩ := hAec.exists_isMinOn (hAne.image e)
    ((continuous_id.dist continuous_const).continuousOn : ContinuousOn (fun a => dist a c) _)
  let r := dist z c
  have hr : 0 < r := dist_pos.mpr (fun hzc => (lt_irrefl (c 0)) (by simpa [hzc] using (hAe hz).2))
  have hrK : r < K.radius := (hAe hz).1
  have hBsub : Metric.closedBall c r ⊆ Metric.closedBall c K.radius := Metric.closedBall_subset_closedBall hrK.le
  have hBt := hBsub.trans K.target
  let B : H2L.CoordinateFootprint D :=
    ⟨K.centre,r,hr,hBt,by
      apply (interior_maximal (image_mono Metric.ball_subset_closedBall)
        (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
          (Metric.ball_subset_closedBall.trans hBt)))
      exact ⟨c,Metric.mem_ball_self hr,e.left_inv (mem_chart_source _ _)⟩⟩
  have hBv : B.carrier ⊆ V := (image_mono hBsub).trans Ksub
  have hzA : e.symm z ∈ A.carrier := by
    obtain ⟨y,hy,rfl⟩ := hz
    simpa only [e.left_inv (hAs hy)] using hy
  have hzB : e.symm z ∈ B.carrier :=
    mem_image_of_mem _ (Metric.mem_closedBall.2 (show dist z c ≤ r from le_rfl))
  refine ⟨A,B,hAV,hBv,⟨e.symm z,hzA,hzB⟩,?_,?_⟩
  · refine disjoint_left.2 (fun y hy hB => ?_)
    have he : dist (e y) c < r := mark_footprint_interior_image B (mem_image_of_mem _ hB)
    exact (not_lt_of_ge (hzmin (mem_image_of_mem e hy))) he
  · let z' := c + (c-z)
    have hd : dist z' c = r := by
      change dist (c+(c-z)) c = dist z c
      rw [dist_eq_norm,show c+(c-z)-c = c-z by abel,← dist_eq_norm,dist_comm]
    have hz't : z' ∈ e.target := hBt (hd.le)
    have hz'B : e.symm z' ∈ B.carrier := mem_image_of_mem _ (show z' ∈ Metric.closedBall c r from hd.le)
    refine ⟨e.symm z',⟨subset_closure hz'B,?_⟩,?_⟩
    · intro hi
      have h := mark_footprint_interior_image B (mem_image_of_mem _ hi)
      change dist (e (e.symm z')) c < r at h
      rw [e.right_inv hz't,hd] at h
      exact (lt_irrefl _) h
    · intro ha
      have hp := (hAe (mem_image_of_mem _ ha)).2
      rw [e.right_inv hz't] at hp
      change c 0 < z' 0 at hp
      have hzp := (hAe hz).2
      change c 0 < z 0 at hzp
      simp only [z',PiLp.add_apply,PiLp.sub_apply] at hp
      linarith

end CoordinateFootprint
end Poincare4D.H2K
