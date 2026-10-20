import CurveNormalReading
import AmbientTransverseParallelSlices

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.CurveAvoidingParallelBelt
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTubeParallelAmbientIsotopy ActualMorseSphereNormalFraming

variable {X Y:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace Y] [ChartedSpace ℝ Y]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r:ℝ} (O:Opens X)
  (T:NormalSphereProduct r≃ₘ⟮NormalProductModel,𝓡∂ 4⟯O)
  (f:Y→X) (hf:ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ f)

/-- Real tangent derivative at EVERY original curve-domain point fails
surjectivity. The model dimension of each genuine tangent fiber is used directly. -/
theorem curveNormalReading_not_surjective (v:curveNormalDomain O f hf):
    ¬Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (curveNormalReading O T f hf) v) := by
  intro h
  have hh:=LinearMap.finrank_le_finrank_of_surjective
    (f:=(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (curveNormalReading O T f hf) v).toLinearMap) h
  have hsource:Module.finrank ℝ (TangentSpace 𝓘(ℝ,ℝ) v)=1:=by
    change Module.finrank ℝ ℝ=1
    simp
  have htarget:Module.finrank ℝ (TangentSpace 𝓘(ℝ,E2) (curveNormalReading O T f hf v))=2:=by
    change Module.finrank ℝ E2=2
    simp [E2]
  rw [htarget,hsource] at hh
  omega


variable [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,ℝ) ∞ Y]
  {ι:Type} [Fintype ι]

/-- ONE common small normal value for ALL original finite smooth curves,
selected by actual finite-union Sard on actual compact normal cores. -/
theorem exists_small_common_curve_regular_normal_value (hr:0<r)
    (F:ι→Y→X) (hF:∀j,ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (F j))
    {ε:ℝ} (hε:0<ε):
    ∃a:NormalBall r,‖a.val‖<ε ∧
      ∀j (v:curveNormalDomain O (F j) (hF j)),
        curveNormalReading O T (F j) (hF j) v=a.val→
        Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (curveNormalReading O T (F j) (hF j)) v) := by
  let δ:=r/2
  have hδ:0<δ:=half_pos hr
  have hδr:δ<r:=half_lt_self hr
  let bad:ι→Set E2:=fun j=>
    (curveNormalReading O T (F j) (hF j)) ''
      {v|v∈curveNormalReadingCore O T (F j) (hF j) δ∧
        ¬Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (curveNormalReading O T (F j) (hF j)) v)}
  have hbad:∀j,volume (bad j)=0:=fun j=>
    (curveNormalReading_smooth O T (F j) (hF j)).sard_of_isCompact
      (curveNormalReadingCore_compact O T (F j) (hF j) hδr) volume
  have hunion:volume (⋃j,bad j)=0:=by
    rw [measure_iUnion_null_iff]
    exact hbad
  have hae:∀ᵐa ∂volume,a∉⋃j,bad j:=(measure_eq_zero_iff_ae_notMem).mp hunion
  have hmin:0<min ε δ:=lt_min hε hδ
  obtain ⟨a,ha,hgood⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:E2) hmin).ne' (ae_restrict_of_ae hae)
  have han:‖a‖<min ε δ:=by simpa only [mem_ball,dist_zero_right] using ha
  have har:‖a‖<r:=(han.trans_le (min_le_right _ _)).trans hδr
  refine ⟨⟨a,har⟩,han.trans_le (min_le_left _ _),?_⟩
  intro j v hv
  by_contra hcrit
  apply hgood
  refine mem_iUnion.mpr ⟨j,⟨v,⟨?_,hcrit⟩,hv⟩⟩
  change ‖curveNormalReading O T (F j) (hF j) v‖≤δ
  rw [hv]
  exact (han.trans_le (min_le_right _ _)).le

/-- The ENTIRE one parallel original S2 really avoids EVERY original curve.
No curve normal frame, rank, Sard-null, or desired disjointness is an input. -/
theorem exists_small_curve_avoiding_parallel_belt (hr:0<r)
    (F:ι→Y→X) (hF:∀j,ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (F j))
    {ε:ℝ} (hε:0<ε):
    ∃a:NormalBall r,‖a.val‖<ε ∧ ‖a.val‖<r/4 ∧
      ∀j,Disjoint (range (normalSlice O T a)) (range (F j)) := by
  obtain ⟨a,ha,hreg⟩:=exists_small_common_curve_regular_normal_value O T hr F hF
    (lt_min hε (by linarith : 0<r/4))
  refine ⟨a,ha.trans_le (min_le_left _ _),ha.trans_le (min_le_right _ _),?_⟩
  intro j
  apply disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  have hvo:F j v∈O:=hv ▸ (T (a,u)).property
  let v':curveNormalDomain O (F j) (hF j):=⟨v,hvo⟩
  have hl:curveNormalLift O (F j) (hF j) v'=T (a,u):=Subtype.ext hv
  have hread:curveNormalReading O T (F j) (hF j) v'=a.val:=by
    change (T.symm (curveNormalLift O (F j) (hF j) v')).1.val=a.val
    rw [hl,T.symm_apply_apply]
  exact curveNormalReading_not_surjective O T (F j) (hF j) v' (hreg j v' hread)

/-- The SAME genuine compact ambient endpoint moves the WHOLE original belt
sphere to that common curve-avoiding slice. Dynamics are reused, not assumed. -/
theorem exists_actual_ambient_curve_avoiding_belt (hr:0<r)
    (F:ι→Y→X) (hF:∀j,ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (F j))
    {ε:ℝ} (hε:0<ε):
    ∃a:NormalBall r,‖a.val‖<ε ∧ ‖a.val‖<r/4 ∧
      (∀u,actualTubeAmbientDiffeomorph O T hr a.val 1 (tubeZeroSphere hr O T u)=normalSlice O T a u) ∧
      (∀j,Disjoint (range (fun u=>actualTubeAmbientDiffeomorph O T hr a.val 1
        (tubeZeroSphere hr O T u))) (range (F j))) ∧
      IsCompact (tubeCore O T) ∧
      (∀τ x,x∉tubeCore O T→actualTubeAmbientDiffeomorph O T hr a.val τ x=x) ∧
      ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
        (fun z:X×ℝ=>actualTubeAmbientDiffeomorph O T hr a.val z.2 z.1) := by
  obtain ⟨a,ha,har,havoid⟩:=exists_small_curve_avoiding_parallel_belt O T hr F hF hε
  have hpoint:=actualTubeAmbientDiffeomorph_one_zero O T hr a har
  refine ⟨a,ha,har,hpoint,?_,tubeCore_compact O T hr,
    fun τ x hx=>actualTubeAmbientDiffeomorph_stationary O T hr a.val x hx τ,
    actualTubeAmbientDiffeomorph_joint_smooth O T hr a.val⟩
  intro j
  have heq:(fun u=>actualTubeAmbientDiffeomorph O T hr a.val 1 (tubeZeroSphere hr O T u))=
      normalSlice O T a:=funext hpoint
  rw [heq]
  exact havoid j

end Poincare4D.CurveAvoidingParallelBelt
