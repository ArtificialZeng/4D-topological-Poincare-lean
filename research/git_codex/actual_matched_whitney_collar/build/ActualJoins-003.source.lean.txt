import IntervalBridgeRibbon

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch

/-- Local old corner time, reversed only at the actual second vertex. -/
def cornerTime (last : Bool) (t : ℝ) : ℝ := if last then 1-t else t

def lowerJoinParameters (last : Bool) (z : Plane) : Plane := (cornerTime last z.2-z.1,z.1)
def upperJoinParameters (last : Bool) (z : Plane) : Plane := (z.1,cornerTime last z.2-z.1)

theorem corner_time_smooth (last : Bool) : ContDiff ℝ ∞ (cornerTime last) := by
  cases last <;> unfold cornerTime <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

def cornerJoinDomain (last : Bool) (η : ℝ) : Opens Plane :=
  ⟨Ioo (-η) η ×ˢ (cornerTime last ⁻¹' Ioo (-η) η),
    isOpen_Ioo.prod (isOpen_Ioo.preimage (corner_time_smooth last).continuous)⟩

def joinCoefficient (last : Bool) (η : ℝ) (z : Plane) : ℝ :=
  Real.smoothTransition ((cornerTime last z.2-η/4)/(η/4))

theorem join_coefficient_smooth (last : Bool) (η : ℝ) : ContDiff ℝ ∞ (joinCoefficient last η) := by
  have ht := corner_time_smooth last
  unfold joinCoefficient
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem join_coefficient_start (last : Bool) {η : ℝ} (hη : 0<η) {z : Plane}
    (ht : cornerTime last z.2≤η/4) : joinCoefficient last η z=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem join_coefficient_finish (last : Bool) {η : ℝ} (hη : 0<η) {z : Plane}
    (ht : η/2≤cornerTime last z.2) : joinCoefficient last η z=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0<η/4)).mpr (by linarith))

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The SAME real middle ribbon restricted to a true corner join domain. -/
def restrictedBridge {r : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) (last : Bool) {η : ℝ} (hle : η≤P.width)
    (z : cornerJoinDomain last η) : O :=
  P.map ⟨z.val,⟨⟨by linarith [z.property.1.1],by linarith [z.property.1.2]⟩,trivial⟩⟩

theorem restricted_bridge_smooth {r : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) (last : Bool) {η : ℝ} (hle : η≤P.width) :
    ContMDiff planeModel (𝓡∂ 4) ∞ (restrictedBridge P last hle) := by
  apply P.smooth.comp
  apply (ContMDiff.subtypeVal_comp_iff (normalRibbonStrip P.width) _).mp
  exact contMDiff_subtype_val

/-- A real full-map join, on a produced OPEN domain containing the whole
local edge. The old nonlinear corner and actual middle ribbon appear in
literal plateau equations. The normal formula is retained for edge rank. -/
structure ActualTubeJoin {r : ℝ} (last : Bool) (η : ℝ)
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) (hwidth : η≤P.width)
    (K : Plane→X) (params : Plane→Plane) (f : ℝ→E2) (ν : E2) where
  domain : Opens (cornerJoinDomain last η)
  map : domain→O
  smooth : ContMDiff planeModel (𝓡∂ 4) ∞ map
  axis_in : ∀ t (ht : cornerTime last t∈Ioo (-η) η),
    (⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩ : cornerJoinDomain last η)∈domain
  edge : ∀ t (ht : cornerTime last t∈Ioo (-η) η),
    (map ⟨⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩,axis_in t ht⟩).val=
      normalSlice O T a (γ t)
  corner : ∀ z : domain,cornerTime last z.val.val.2≤η/4 → (map z).val=K (params z.val.val)
  middle : ∀ z : domain,η/2≤cornerTime last z.val.val.2 → map z=restrictedBridge P last hwidth z.val
  normal : ∀ z : domain,(T.symm (map z)).1.val=
    a.val+(1-joinCoefficient last η z.val.val) • f z.val.val.1+
      joinCoefficient last η z.val.val • (z.val.val.1 • ν)

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Construct BOTH real joins at one old corner by actually calling the
proved full-map original-tube interpolation. At the final vertex the old
curves already carry the literal reversal. No overlap/rank/collar success
certificate is an input. -/
theorem actual_two_joins_at_corner {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (last : Bool) {η : ℝ} (hη : 0<η) (hηC : η≤C.width/4) (hsmall : η≤1/12)
    {γL γR : ℝ→CellBoundary 3} {u v w y : E2}
    (P : IntervalBridgeRibbon O T a γL u v)
    (V : IntervalBridgeRibbon Q S b γR w y)
    (hP : η≤P.width) (hV : η≤V.width)
    (hPmatch : (if last then v else u)=cornerLowerNormal O T Q S a b C)
    (hVmatch : (if last then y else w)=cornerUpperNormal O T Q S a b C)
    (hA : ∀ t,A (cornerTime last t)=normalSlice O T a (γL t))
    (hB : ∀ t,B (cornerTime last t)=normalSlice Q S b (γR t)) :
    Nonempty (ActualTubeJoin last η O T a γL P hP C.map (lowerJoinParameters last)
      (fun σ=>(C.chart.chart (B σ)).1) (cornerLowerNormal O T Q S a b C)) ∧
    Nonempty (ActualTubeJoin last η Q S b γR V hV C.map (upperJoinParameters last)
      (fun σ=>(C.chart.chart (A σ)).2) (cornerUpperNormal O T Q S a b C)) := by
  let D := cornerJoinDomain last η
  have hlmem (z : D) : lowerJoinParameters last z.val∈openSquare C.radius := by
    change cornerTime last z.val.2-z.val.1∈Ioo (-2*C.radius) (2*C.radius) ∧ z.val.1∈Ioo (-2*C.radius) (2*C.radius)
    constructor <;> constructor <;> linarith [z.property.1.1,z.property.1.2,z.property.2.1,z.property.2.2,C.width_le_radius,C.radius_pos]
  have humem (z : D) : upperJoinParameters last z.val∈openSquare C.radius := by
    change z.val.1∈Ioo (-2*C.radius) (2*C.radius) ∧ cornerTime last z.val.2-z.val.1∈Ioo (-2*C.radius) (2*C.radius)
    constructor <;> constructor <;> linarith [z.property.1.1,z.property.1.2,z.property.2.1,z.property.2.2,C.width_le_radius,C.radius_pos]
  let KL : D→O := fun z=>⟨C.map (lowerJoinParameters last z.val),(C.patch.image_tubes _ (hlmem z)).1⟩
  let KR : D→Q := fun z=>⟨C.map (upperJoinParameters last z.val),(C.patch.image_tubes _ (humem z)).2⟩
  have hls : ContDiff ℝ ∞ (lowerJoinParameters last) := by
    have ht := corner_time_smooth last
    unfold lowerJoinParameters
    fun_prop
  have hus : ContDiff ℝ ∞ (upperJoinParameters last) := by
    have ht := corner_time_smooth last
    unfold upperJoinParameters
    fun_prop
  have hKL : ContMDiff planeModel (𝓡∂ 4) ∞ KL := by
    apply (ContMDiff.subtypeVal_comp_iff O KL).mp
    change ContMDiff planeModel (𝓡∂ 4) ∞ (fun z : D=>C.map (lowerJoinParameters last z.val))
    intro z
    exact (((C.patch.smooth_open _ (hlmem z)).contMDiffAt
      ((show IsOpen (openSquare C.radius) from isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hlmem z))).comp z
      (hls.contMDiff.comp (contMDiff_subtype_val (U:=D))).contMDiffAt)
  have hKR : ContMDiff planeModel (𝓡∂ 4) ∞ KR := by
    apply (ContMDiff.subtypeVal_comp_iff Q KR).mp
    change ContMDiff planeModel (𝓡∂ 4) ∞ (fun z : D=>C.map (upperJoinParameters last z.val))
    intro z
    exact (((C.patch.smooth_open _ (humem z)).contMDiffAt
      ((show IsOpen (openSquare C.radius) from isOpen_Ioo.prod isOpen_Ioo).mem_nhds (humem z))).comp z
      (hus.contMDiff.comp (contMDiff_subtype_val (U:=D))).contMDiffAt)
  let PL : D→NormalSphereProduct r := T.symm ∘ KL
  let PR : D→NormalSphereProduct s := S.symm ∘ KR
  let ML : D→NormalSphereProduct r := T.symm ∘ restrictedBridge P last hP
  let MR : D→NormalSphereProduct s := S.symm ∘ restrictedBridge V last hV
  have hPL : ContMDiff planeModel NormalProductModel ∞ PL := T.symm.contMDiff.comp hKL
  have hPR : ContMDiff planeModel NormalProductModel ∞ PR := S.symm.contMDiff.comp hKR
  have hML : ContMDiff planeModel NormalProductModel ∞ ML :=
    T.symm.contMDiff.comp (restricted_bridge_smooth P last hP)
  have hMR : ContMDiff planeModel NormalProductModel ∞ MR :=
    S.symm.contMDiff.comp (restricted_bridge_smooth V last hV)
  let θ : D→ℝ := joinCoefficient last η ∘ Subtype.val
  have hθ : ContMDiff planeModel 𝓘(ℝ,ℝ) ∞ θ :=
    (join_coefficient_smooth last η).contMDiff.comp contMDiff_subtype_val
  have hθI : ∀ z,θ z∈Icc (0:ℝ) 1 := fun z=>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  obtain ⟨UL,FL,_,hLeq,hLs,hLn,_,hLcommon,hLcorner,hLmiddle⟩ :=
    actual_tube_map_interpolation planeModel O T PL ML hPL hML θ hθ hθI
  obtain ⟨UR,FR,_,hReq,hRs,hRn,_,hRcommon,hRcorner,hRmiddle⟩ :=
    actual_tube_map_interpolation planeModel Q S PR MR hPR hMR θ hθ hθI
  have htimebound {t : ℝ} (ht : cornerTime last t∈Ioo (-η) η) : |cornerTime last t|≤C.radius := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,C.width_le_radius,C.radius_pos]
  have hLaxis (t : ℝ) (ht : cornerTime last t∈Ioo (-η) η) :
      PL ⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩=
        ML ⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩ := by
    apply congrArg T.symm
    apply Subtype.ext
    change C.map (cornerTime last t-0,0)=_
    rw [sub_zero,C.patch.first_edge _ (htimebound ht),hA]
    exact (P.edge t).symm
  have hRaxis (t : ℝ) (ht : cornerTime last t∈Ioo (-η) η) :
      PR ⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩=
        MR ⟨(0,t),⟨by constructor <;> linarith [ht.1,ht.2],ht⟩⟩ := by
    apply congrArg S.symm
    apply Subtype.ext
    change C.map (0,cornerTime last t-0)=_
    rw [sub_zero,C.patch.second_edge _ (htimebound ht),hB]
    exact (V.edge t).symm
  have hPLnormal (z : D) : (PL z).1.val=a.val+(C.chart.chart (B z.val.1)).1 := by
    change (T.symm (KL z)).1.val=_
    rw [←ActualTransverseSphereCornerChart.ambientNormal_apply O T (KL z)]
    exact (corner_patch_normal_coordinates O T Q S a b C (hlmem z)).1
  have hPRnormal (z : D) : (PR z).1.val=b.val+(C.chart.chart (A z.val.1)).2 := by
    change (S.symm (KR z)).1.val=_
    rw [←ActualTransverseSphereCornerChart.ambientNormal_apply Q S (KR z)]
    exact (corner_patch_normal_coordinates O T Q S a b C (humem z)).2
  have hNlocal {u' v' : E2} {r' : ℝ} {O' : Opens X}
      {T' : NormalSphereProduct r' ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O'}
      {a' : NormalBall r'} {γ' : ℝ→CellBoundary 3}
      (W : IntervalBridgeRibbon O' T' a' γ' u' v') (z : D) :
      W.normal z.val.2=(if last then v' else u') := by
    cases last
    · exact W.start _ (by have hz := z.property.2.2; change z.val.2<η at hz; linarith)
    · exact W.finish _ (by have hz := z.property.2.2; change 1-z.val.2<η at hz; linarith)
  refine ⟨⟨{
    domain := UL
    map := FL
    smooth := hLs
    axis_in := fun t ht=>hLeq _ (hLaxis t ht)
    edge := ?_
    corner := ?_
    middle := ?_
    normal := ?_ }⟩,⟨{
    domain := UR
    map := FR
    smooth := hRs
    axis_in := fun t ht=>hReq _ (hRaxis t ht)
    edge := ?_
    corner := ?_
    middle := ?_
    normal := ?_ }⟩⟩
  · intro t ht
    rw [hLcommon _ (hLaxis t ht)]
    change (T (T.symm (KL _))).val=_
    rw [T.apply_symm_apply]
    change C.map (cornerTime last t-0,0)=_
    rw [sub_zero,C.patch.first_edge _ (htimebound ht),hA]
  · intro z hz
    rw [hLcorner z (join_coefficient_start last hη hz)]
    change (T (T.symm (KL z.val))).val=_
    rw [T.apply_symm_apply]
  · intro z hz
    rw [hLmiddle z (join_coefficient_finish last hη hz)]
    exact T.apply_symm_apply _
  · intro z
    rw [hLn]
    change (1-θ z.val) • (PL z.val).1.val+θ z.val • (ML z.val).1.val=_
    rw [hPLnormal]
    have hmid : (ML z.val).1.val=a.val+z.val.val.1 • P.normal z.val.val.2 := P.normal_eq _
    rw [hmid,hNlocal P z.val,hPmatch]
    change (1-θ z.val) • (a.val+(C.chart.chart (B z.val.val.1)).1)+
      θ z.val • (a.val+z.val.val.1 • cornerLowerNormal O T Q S a b C)=_
    dsimp [θ]
    module
  · intro t ht
    rw [hRcommon _ (hRaxis t ht)]
    change (S (S.symm (KR _))).val=_
    rw [S.apply_symm_apply]
    change C.map (0,cornerTime last t-0)=_
    rw [sub_zero,C.patch.second_edge _ (htimebound ht),hB]
  · intro z hz
    rw [hRcorner z (join_coefficient_start last hη hz)]
    change (S (S.symm (KR z.val))).val=_
    rw [S.apply_symm_apply]
  · intro z hz
    rw [hRmiddle z (join_coefficient_finish last hη hz)]
    exact S.apply_symm_apply _
  · intro z
    rw [hRn]
    change (1-θ z.val) • (PR z.val).1.val+θ z.val • (MR z.val).1.val=_
    rw [hPRnormal]
    have hmid : (MR z.val).1.val=b.val+z.val.val.1 • V.normal z.val.val.2 := V.normal_eq _
    rw [hmid,hNlocal V z.val,hVmatch]
    dsimp [θ]
    module

end Poincare4D.ActualMatchedWhitneyCollar
