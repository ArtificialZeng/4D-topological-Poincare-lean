import JoinRank

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {last : Bool} {η : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {γ : ℝ→CellBoundary 3} {u v : E2}
  {P : IntervalBridgeRibbon O T a γ u v} {hwidth : η≤P.width}
  {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {ν : E2}

/-- Ambient source domain of the constructed join, without changing its
actual source coordinates or its map on that domain. -/
def joinOpen (J : ActualTubeJoin last η O T a γ P hwidth K params f ν) : Opens Plane :=
  ⟨(Subtype.val : cornerJoinDomain last η→Plane) '' (J.domain:Set (cornerJoinDomain last η)),
    (cornerJoinDomain last η).isOpen.isOpenMap_subtype_val _ J.domain.isOpen⟩

def joinExtension (J : ActualTubeJoin last η O T a γ P hwidth K params f ν) (d : X) : Plane→X :=
  extendOpen (cornerJoinDomain last η)
    (extendOpen J.domain (fun z=>(J.map z).val) d) d

theorem join_extension_apply (J : ActualTubeJoin last η O T a γ P hwidth K params f ν)
    (d : X) (z : J.domain) : joinExtension J d z.val.val=(J.map z).val := by
  unfold joinExtension
  rw [extend_open_apply,extend_open_apply]

theorem join_extension_smooth (J : ActualTubeJoin last η O T a γ P hwidth K params f ν)
    (d : X) : ContMDiffOn planeModel (𝓡∂ 4) ∞ (joinExtension J d) (joinOpen J) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_subtype_iff (x:=z)).mp
  have he : (fun y : cornerJoinDomain last η=>joinExtension J d y.val)=
      extendOpen J.domain (fun z=>(J.map z).val) d :=
    funext (extend_open_apply (cornerJoinDomain last η) _ d)
  rw [he]
  exact ((extend_open_smooth J.domain (fun z=>(J.map z).val) d
    ((contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp J.smooth)) z hz).contMDiffAt
      (J.domain.isOpen.mem_nhds hz)

theorem join_axis_in (J : ActualTubeJoin last η O T a γ P hwidth K params f ν)
    {t : ℝ} (ht : cornerTime last t∈Ioo (-η) η) : (0,t)∈joinOpen J :=
  ⟨⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩,J.axis_in t ht,rfl⟩

theorem join_extension_edge (J : ActualTubeJoin last η O T a γ P hwidth K params f ν)
    (d : X) {t : ℝ} (ht : cornerTime last t∈Ioo (-η) η) :
    joinExtension J d (0,t)=normalSlice O T a (γ t) :=
  (join_extension_apply J d ⟨⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩,J.axis_in t ht⟩).trans (J.edge t ht)

/-- For the ACTUALLY constructed join, its full normal-coordinate formula
implies the nonzero inward derivative. Both real input germs have the same
normal velocity; the coefficient depends only on the old edge time. -/
theorem actual_join_normal_derivative
    (J : ActualTubeJoin last η O T a γ P hwidth K params f ν) (d : X)
    (hf : HasDerivAt f ν 0) (hf0 : f 0=0)
    {t : ℝ} (ht : cornerTime last t∈Ioo (-η) η) :
    HasDerivAt (fun σ=>ambientNormal O T (joinExtension J d (σ,t))) ν 0 := by
  let θ := joinCoefficient last η (0,t)
  have hi : Continuous (fun σ : ℝ=>(σ,t)) := by fun_prop
  have hneigh : ∀ᶠ σ in 𝓝 (0:ℝ),(σ,t)∈joinOpen J :=
    hi.continuousAt.eventually ((joinOpen J).isOpen.mem_nhds (join_axis_in J ht))
  have heq : (fun σ=>ambientNormal O T (joinExtension J d (σ,t))) =ᶠ[𝓝 (0:ℝ)]
      (fun σ=>a.val+(1-θ) • f σ+θ • (σ • ν)) := by
    filter_upwards [hneigh] with σ hσ
    obtain ⟨q,hq,hqval⟩ := hσ
    let z : J.domain := ⟨q,hq⟩
    have hz : z.val.val=(σ,t) := hqval
    have hF : joinExtension J d (σ,t)=(J.map z).val := by
      rw [←hz]
      exact join_extension_apply J d z
    rw [hF,ambientNormal_apply,J.normal,hz]
    rfl
  have hb : HasDerivAt (fun σ : ℝ=>σ • ν) ν 0 := by
    have H : HasDerivAt (fun σ : ℝ=>σ • ν) ((1:ℝ) • ν) 0 := (hasDerivAt_id (0:ℝ)).smul_const ν
    rw [one_smul] at H
    exact H
  have H := normal_blend_derivative f (fun σ : ℝ=>σ • ν) (fun _=>θ) hf hb
    (hasDerivAt_const (0:ℝ) θ) (by simpa only [zero_smul] using hf0)
  apply heq.hasDerivAt_iff.mpr
  simpa only [add_assoc] using H.const_add a.val

/-- Actual rank at EVERY local closed-join-edge point follows from the
computed normal derivative and the old regular arc, with no supplied rank
of this blended map. -/
theorem actual_join_axis_rank
    (J : ActualTubeJoin last η O T a γ P hwidth K params f ν) (d : X)
    (hf : HasDerivAt f ν 0) (hf0 : f 0=0) (hν : ν≠0)
    {t : ℝ} (ht : cornerTime last t∈Ioo (-η) η)
    (hαr : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun q=>normalSlice O T a (γ q)) t 1≠0) :
    Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)) := by
  have hlocal : ∀ᶠ q in 𝓝 t,cornerTime last q∈Ioo (-η) η :=
    (corner_time_smooth last).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  have hα : (fun q=>joinExtension J d (0,q)) =ᶠ[𝓝 t] (fun q=>normalSlice O T a (γ q)) := by
    filter_upwards [hlocal] with q hq
    exact join_extension_edge J d hq
  have hτ : (fun q=>ambientNormal O T (joinExtension J d (0,q))) =ᶠ[𝓝 t] (fun _=>a.val) := by
    filter_upwards [hlocal] with q hq
    rw [join_extension_edge J d hq]
    exact ambientNormal_wholeTube O T (a,γ q)
  have hF := ((join_extension_smooth J d) (0,t) (join_axis_in J ht)).contMDiffAt
    ((joinOpen J).isOpen.mem_nhds (join_axis_in J ht))
  have hG : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (ambientNormal O T) (joinExtension J d (0,t)) := by
    apply ambientNormal_smoothAt O T
    rw [join_extension_edge J d ht]
    exact (T (a,γ t)).property
  exact rank_of_actual_axis_normal (joinExtension J d) (ambientNormal O T)
    (fun q=>normalSlice O T a (γ q)) t hF hG hα hαr hν
      (actual_join_normal_derivative J d hf hf0 ht) hτ

end Poincare4D.ActualMatchedWhitneyCollar
