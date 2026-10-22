import WholeBoundaryMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

theorem native_cast_continuous {Y : Type*} [TopologicalSpace Y]
    (f g : Y → X) (hfg : ∀ y, f y=g y) (v : ∀ y, TangentSpace JFour (f y))
    (hv : Continuous (fun y => (⟨f y,v y⟩ : TangentBundle JFour X))) :
    Continuous (fun y => (⟨g y,tangentSpaceCast JFour (f y) (g y) (v y)⟩ : TangentBundle JFour X)) := by
  convert hv using 1
  funext y
  apply Bundle.TotalSpace.ext (hfg y).symm
  exact HEq.rfl

def edgeBase (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) (side : Bool) (t : ℝ) : X :=
  if side then normalSlice Q S b (γR t) else normalSlice O T a (γL t)

def middleNative (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ)
    (side : Bool) (t : ℝ) : TangentSpace JFour (edgeBase E side t) := by
  cases side
  · exact ε • lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t
  · exact tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))

theorem middleNative_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) : Continuous (fun t : ℝ =>
      (⟨edgeBase E side t,middleNative E ε side t⟩ : TangentBundle JFour X)) := by
  cases side
  · have hv := actual_lower_native_lift_continuous O T a γL _
      (CanonicalSphereArcNormal.canonicalNativeNormal_continuous γL (actual_ribbon_curve_smooth E.edges.F.P))
    have hh := native_linear_combination_continuous _ _ _ (fun _ => ε) (fun _ => (0:ℝ))
      hv hv continuous_const continuous_const
    change Continuous (fun t : ℝ => (⟨normalSlice O T a (γL t),
      ε • lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t⟩ : TangentBundle JFour X))
    simpa only [zero_smul,add_zero] using hh
  · exact actual_ribbon_quarter_lift_continuous E.edges.F.V

theorem corner_radius_bound (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (q : CornerRoom E) : |(q:ℝ)| ≤ E.edges.F.C₀.radius ∧ |(q:ℝ)| ≤ E.edges.F.C₁.radius := by
  rw [abs_of_nonneg q.property.1]
  have he := endpointRoom_lt_eighth E
  constructor <;> linarith [q.property.2,E.edges.F.width_zero,E.edges.F.width_one,
    E.edges.F.C₀.width_le_radius,E.edges.F.C₁.width_le_radius,E.edges.F.C₀.width_pos,E.edges.F.C₁.width_pos]

theorem zeroCorner_base (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) :
    E.edges.F.C₀.map (cornerAxis side q) = edgeBase E side q := by
  cases side
  · exact (E.edges.F.C₀.patch.first_edge q (corner_radius_bound E q).1).trans (E.edges.F.left_arc q).symm
  · exact (E.edges.F.C₀.patch.second_edge q (corner_radius_bound E q).1).trans (E.edges.F.right_arc q).symm

theorem oneCorner_base (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) :
    E.edges.F.C₁.map (cornerAxis side q) = edgeBase E side (1-q) := by
  cases side
  · exact (E.edges.F.C₁.patch.first_edge q (corner_radius_bound E q).2).trans (E.edges.F.left_arc (1-q)).symm
  · exact (E.edges.F.C₁.patch.second_edge q (corner_radius_bound E q).2).trans (E.edges.F.right_arc (1-q)).symm

def zeroNativeOnEdge (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) : TangentSpace JFour (edgeBase E side q) :=
  tangentSpaceCast JFour _ _ (zeroCornerNative E side q)
def oneNativeOnEdge (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) (q : CornerRoom E) : TangentSpace JFour (edgeBase E side (1-q)) :=
  tangentSpaceCast JFour _ _ (oneCornerNative E side q)

theorem zeroNativeOnEdge_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) : Continuous (fun q : CornerRoom E =>
      (⟨edgeBase E side q,zeroNativeOnEdge E side q⟩ : TangentBundle JFour X)) :=
  native_cast_continuous _ _ (zeroCorner_base E side) _ (zeroCornerNative_continuous E side)
theorem oneNativeOnEdge_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (side : Bool) : Continuous (fun q : CornerRoom E =>
      (⟨edgeBase E side (1-q),oneNativeOnEdge E side q⟩ : TangentBundle JFour X)) :=
  native_cast_continuous _ _ (oneCorner_base E side) _ (oneCornerNative_continuous E side)

def clippedCornerTime (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : unitInterval) : CornerRoom E :=
  ⟨min (t:ℝ) (endpointRoom E/2),le_min t.property.1 (by linarith [endpointRoom_pos E]),
    le_trans (min_le_right _ _) (by linarith [endpointRoom_pos E])⟩
theorem clippedCornerTime_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    Continuous (clippedCornerTime E) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

def zeroBlendCurve (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ)
    (side : Bool) (t : unitInterval) : TangentBundle JFour X :=
  let q := clippedCornerTime E t
  let u := cornerCutoff (endpointRoom E) q
  ⟨edgeBase E side q,(1-u) • zeroNativeOnEdge E side q + u • middleNative E ε side q⟩
def oneBlendCurve (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ)
    (side : Bool) (t : unitInterval) : TangentBundle JFour X :=
  let q := clippedCornerTime E t
  let u := cornerCutoff (endpointRoom E) q
  ⟨edgeBase E side (1-q),(1-u) • oneNativeOnEdge E side q + u • middleNative E ε side (1-q)⟩

theorem zeroBlendCurve_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) : Continuous (zeroBlendCurve E ε side) := by
  have hv := (zeroNativeOnEdge_continuous E side).comp (clippedCornerTime_continuous E)
  have hw := (middleNative_continuous E ε side).comp
    (continuous_subtype_val.comp (clippedCornerTime_continuous E))
  have hu := (cornerCutoff_continuous (endpointRoom E)).comp
    (continuous_subtype_val.comp (clippedCornerTime_continuous E))
  exact native_linear_combination_continuous _ _ _ _ _ hv hw (continuous_const.sub hu) hu

theorem oneBlendCurve_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) : Continuous (oneBlendCurve E ε side) := by
  have hv := (oneNativeOnEdge_continuous E side).comp (clippedCornerTime_continuous E)
  have ht : Continuous (fun t : unitInterval => (1:ℝ)-(clippedCornerTime E t).val) :=
    continuous_const.sub (continuous_subtype_val.comp (clippedCornerTime_continuous E))
  have hw := (middleNative_continuous E ε side).comp ht
  have hu := (cornerCutoff_continuous (endpointRoom E)).comp
    (continuous_subtype_val.comp (clippedCornerTime_continuous E))
  exact native_linear_combination_continuous _ _ _ _ _ hv hw (continuous_const.sub hu) hu

def reverseTime (t : unitInterval) : unitInterval :=
  ⟨1-(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem reverseTime_continuous : Continuous reverseTime :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- A continuous actual native edge curve, with original corner columns near
both ends and EXACT prescribed middle lift. All pasting is bundle-valued. -/
def edgeCurve (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ)
    (side : Bool) (t : unitInterval) : TangentBundle JFour X :=
  if (t:ℝ) ≤ endpointRoom E/2 then zeroBlendCurve E ε side t
  else if 1-endpointRoom E/2 ≤ (t:ℝ) then oneBlendCurve E ε side (reverseTime t)
  else ⟨edgeBase E side t,middleNative E ε side t⟩

theorem zeroBlend_at_cut (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) (t : unitInterval) (ht : (t:ℝ)=endpointRoom E/2) :
    zeroBlendCurve E ε side t = ⟨edgeBase E side t,middleNative E ε side t⟩ := by
  have hq : (clippedCornerTime E t).val=(t:ℝ) := min_eq_left ht.le
  have hu : cornerCutoff (endpointRoom E) (clippedCornerTime E t)=1 :=
    cornerCutoff_one (endpointRoom_pos E) (by rw [hq,ht])
  unfold zeroBlendCurve
  dsimp only
  rw [hu]
  simp only [sub_self,zero_smul,one_smul,zero_add]
  rw [hq]

theorem oneBlend_at_cut (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) (t : unitInterval) (ht : (t:ℝ)=endpointRoom E/2) :
    oneBlendCurve E ε side t = ⟨edgeBase E side (1-(t:ℝ)),middleNative E ε side (1-(t:ℝ))⟩ := by
  have hq : (clippedCornerTime E t).val=(t:ℝ) := min_eq_left ht.le
  have hu : cornerCutoff (endpointRoom E) (clippedCornerTime E t)=1 :=
    cornerCutoff_one (endpointRoom_pos E) (by rw [hq,ht])
  unfold oneBlendCurve
  dsimp only
  rw [hu]
  simp only [sub_self,zero_smul,one_smul,zero_add]
  rw [hq]

theorem edgeCurve_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) : Continuous (edgeCurve E ε side) := by
  have hm : Continuous (fun t : unitInterval =>
      (⟨edgeBase E side t,middleNative E ε side t⟩ : TangentBundle JFour X)) :=
    (middleNative_continuous E ε side).comp continuous_subtype_val
  have h1 := (oneBlendCurve_continuous E ε side).comp reverseTime_continuous
  have hi : Continuous (fun t : unitInterval => if 1-endpointRoom E/2 ≤ (t:ℝ)
      then oneBlendCurve E ε side (reverseTime t)
      else (⟨edgeBase E side t,middleNative E ε side t⟩ : TangentBundle JFour X)) := by
    apply Continuous.if_le h1 hm continuous_const continuous_subtype_val
    intro t ht
    have hr : (reverseTime t).val=endpointRoom E/2 := by dsimp [reverseTime]; linarith
    change oneBlendCurve E ε side (reverseTime t) = _
    rw [oneBlend_at_cut E ε side (reverseTime t) hr]
    have he : 1-((reverseTime t):ℝ)=(t:ℝ) := by dsimp [reverseTime]; ring
    rw [he]
  apply Continuous.if_le (zeroBlendCurve_continuous E ε side) hi continuous_subtype_val continuous_const
  intro t ht
  rw [zeroBlend_at_cut E ε side t ht]
  have hn : ¬1-endpointRoom E/2 ≤ (t:ℝ) := by
    have hq := endpointRoom_le_quarter E
    linarith
  rw [ite_eq_right hn]

theorem edgeCurve_base (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) (t : unitInterval) : (edgeCurve E ε side t).proj=edgeBase E side t := by
  unfold edgeCurve
  split_ifs with h0 h1
  · change edgeBase E side (min (t:ℝ) (endpointRoom E/2))=edgeBase E side t
    rw [min_eq_left h0]
  · change edgeBase E side (1-min (1-(t:ℝ)) (endpointRoom E/2))=edgeBase E side t
    rw [min_eq_left (by linarith : 1-(t:ℝ) ≤ endpointRoom E/2)]
    rw [sub_sub_cancel]
  · rfl

theorem edgeCurve_middle (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) (t : unitInterval)
    (h0 : endpointRoom E ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 1-endpointRoom E) :
    edgeCurve E ε side t = ⟨edgeBase E side t,middleNative E ε side t⟩ := by
  have hn0 : ¬(t:ℝ) ≤ endpointRoom E/2 := by linarith [endpointRoom_pos E]
  have hn1 : ¬1-endpointRoom E/2 ≤ (t:ℝ) := by linarith [endpointRoom_pos E]
  rw [edgeCurve,ite_eq_right hn0,ite_eq_right hn1]

theorem edgeCurve_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) : edgeCurve E ε side 0 =
    (⟨E.edges.F.C₀.map (cornerAxis side (cornerOrigin E)),zeroCornerNative E side (cornerOrigin E)⟩ :
      TangentBundle JFour X) := by
  have h0 : ((0:unitInterval):ℝ) ≤ endpointRoom E/2 := by
    change (0:ℝ) ≤ endpointRoom E/2
    linarith [endpointRoom_pos E]
  have hq : clippedCornerTime E 0=cornerOrigin E := Subtype.ext (min_eq_left h0)
  have hu : cornerCutoff (endpointRoom E) (cornerOrigin E)=0 :=
    cornerCutoff_zero (endpointRoom_pos E) (by change (0:ℝ) ≤ endpointRoom E/4; linarith [endpointRoom_pos E])
  rw [edgeCurve,ite_eq_left h0]
  unfold zeroBlendCurve
  rw [hq]
  dsimp only
  rw [hu]
  simp only [sub_zero,one_smul,zero_smul,add_zero]
  apply Bundle.TotalSpace.ext (zeroCorner_base E side (cornerOrigin E)).symm
  exact HEq.rfl

theorem edgeCurve_one (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (side : Bool) : edgeCurve E ε side 1 =
    (⟨E.edges.F.C₁.map (cornerAxis side (cornerOrigin E)),oneCornerNative E side (cornerOrigin E)⟩ :
      TangentBundle JFour X) := by
  have h0 : ¬((1:unitInterval):ℝ) ≤ endpointRoom E/2 := by
    change ¬(1:ℝ) ≤ endpointRoom E/2
    linarith [endpointRoom_le_quarter E]
  have h1 : 1-endpointRoom E/2 ≤ ((1:unitInterval):ℝ) := by
    change 1-endpointRoom E/2 ≤ (1:ℝ)
    linarith [endpointRoom_pos E]
  have hr : reverseTime 1=0 := Subtype.ext (by norm_num [reverseTime])
  have hq : clippedCornerTime E 0=cornerOrigin E :=
    Subtype.ext (min_eq_left (by change (0:ℝ) ≤ endpointRoom E/2; linarith [endpointRoom_pos E]))
  have hu : cornerCutoff (endpointRoom E) (cornerOrigin E)=0 :=
    cornerCutoff_zero (endpointRoom_pos E) (by change (0:ℝ) ≤ endpointRoom E/4; linarith [endpointRoom_pos E])
  rw [edgeCurve,ite_eq_right h0,ite_eq_left h1,hr]
  unfold oneBlendCurve
  rw [hq]
  dsimp only
  rw [hu]
  simp only [sub_zero,one_smul,zero_smul,add_zero]
  apply Bundle.TotalSpace.ext (oneCorner_base E side (cornerOrigin E)).symm
  exact HEq.rfl

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.zeroBlendCurve_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.oneBlendCurve_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.edgeCurve_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.edgeCurve_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.edgeCurve_one
