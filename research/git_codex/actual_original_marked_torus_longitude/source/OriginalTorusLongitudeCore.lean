import OriginalTorusLongitudeTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalMarkedTorusLongitude
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualOriginalSameCapBoundaryFrame ActualDoublePointNormalForm
open ActualTruncatedThirdCoreIncidence (betaPt)

/-- Literal false-sign original phase, without altering the chart's internal sign. -/
lemma original_beta_false : (betaPt false : ℂ)=-Complex.I := by
  simp only [betaPt,ActualThirdCoreTrack.crossingAngles,ThreeStageMeridian.facePuncture,
    Bool.false_eq_true,↓reduceIte,Circle.coe_mul,Circle.coe_exp]
  rw [Complex.exp_pi_mul_I]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]
  ring

/-- Literal true-sign original phase from the actual 3*pi/2 crossing. -/
lemma original_beta_true : (betaPt true : ℂ)=Complex.I := by
  simp only [betaPt,ActualThirdCoreTrack.crossingAngles,ThreeStageMeridian.facePuncture,
    ↓reduceIte,Circle.coe_mul,Circle.coe_exp]
  rw [Complex.exp_pi_mul_I]
  have hangle : (((3*Real.pi/2 : ℝ) : ℂ)*Complex.I)=
      (Real.pi : ℂ)/2*Complex.I+(Real.pi : ℂ)*Complex.I := by push_cast;ring
  rw [hangle,Complex.exp_add,Complex.exp_pi_div_two_mul_I,Complex.exp_pi_mul_I]
  ring

lemma original_beta_angular_sign (negative : Bool) :
    (betaPt negative : ℂ)*Complex.I=(originalTorusAngularSign negative : ℂ) := by
  cases negative
  · rw [original_beta_false]
    simp [originalTorusAngularSign]
  · rw [original_beta_true]
    simp [originalTorusAngularSign]

/-- The actual real angular path has its genuine derivative beta*I, not a
vector defined to be the desired marked column. -/
lemma angular_line_hasFDerivAt (beta u : Circle) :
    HasFDerivAt (fun r : ℝ=>((u : ℂ),(beta : ℂ)*(Circle.exp r : ℂ)))
      ((0 : ℝ →L[ℝ] ℂ).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((beta : ℂ)*Complex.I))) 0 := by
  have hd : HasDerivAt (fun r : ℝ=>(beta : ℂ)*Complex.exp ((r : ℂ)*Complex.I))
      ((beta : ℂ)*Complex.I) 0 := by
    simpa using
      ((((Complex.ofRealCLM.hasDerivAt (x:=0)).mul_const Complex.I).cexp).const_mul (beta : ℂ))
  exact (hasFDerivAt_const (u : ℂ) (0 : ℝ)).prodMk hd.hasFDerivAt

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma angular_curve_native
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (beta u : Circle) (hs : ((u : ℂ),(beta : ℂ))∈c.source) :
    (show EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c beta u) 0 1)=
      mfderiv ICoord JFour c ((u : ℂ),(beta : ℂ)) (0,(beta : ℂ)*Complex.I) := by
  let line : ℝ → ℂ × ℂ := fun r=>((u : ℂ),(beta : ℂ)*(Circle.exp r : ℂ))
  have hd := angular_line_hasFDerivAt beta u
  have h0 : line 0=((u : ℂ),(beta : ℂ)) := by simp [line]
  have hmd : MDifferentiableAt 𝓘(ℝ,ℝ) ICoord line 0 := hd.differentiableAt.mdifferentiableAt
  have hc := c.mdifferentiableAt (by simp) (h0.symm ▸ hs)
  have hL : (show ℝ →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ,ℝ) ICoord line 0)=
      (0 : ℝ →L[ℝ] ℂ).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((beta : ℂ)*Complex.I)) := by
    rw [mfderiv_eq_fderiv,hd.fderiv]
    ext <;> rfl
  let D : (ℂ × ℂ) → (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun p=>mfderiv ICoord JFour c p
  have hchain : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ,ℝ) JFour (c ∘ line) 0)=
      (D (line 0)).comp (show ℝ →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ,ℝ) ICoord line 0) :=
    mfderiv_comp 0 hc hmd
  have hv := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)=>A 1)
    (hchain.trans (congrArg (fun A : ℝ →L[ℝ] (ℂ × ℂ)=>(D (line 0)).comp A) hL))
  calc
    _ = D (line 0) (0,(beta : ℂ)*Complex.I) := by
      have hf : originalTorusAngularCurve c beta u=c ∘ line := rfl
      have hnative := congrArg (fun f : ℝ → X=>
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,ℝ) JFour f 0)) hf
      exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)=>A 1) hnative).trans (by simpa using hv)
    _ = _ := congrArg (fun p : ℂ × ℂ=>D p (0,(beta : ℂ)*Complex.I)) h0

lemma original_angular_column
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (negative : Bool) (M : MarkedBoundaryFrame cap c (betaPt negative : ℂ))
    (u : Circle) (hs : ((u : ℂ),(betaPt negative : ℂ))∈c.source)
    (he : originalTorusAngularCurve c (betaPt negative) u 0=cap (u : ℂ)) :
    tangentTransport he
      (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c (betaPt negative) u) 0 1)=
        originalTorusAngularSign negative • markedColumn cap c (betaPt negative : ℂ) M.boundary_eq u 0 := by
  have hcol : (show EuclideanSpace ℝ (Fin 4) from
      markedColumn cap c (betaPt negative : ℂ) M.boundary_eq u 0)=
      mfderiv ICoord JFour c ((u : ℂ),(betaPt negative : ℂ)) (0,(1 : ℂ)) := by
    dsimp [markedColumn]
    rw [transport_apply]
    simp
  have hvec : ((0 : ℂ),(originalTorusAngularSign negative : ℂ))=
      originalTorusAngularSign negative • ((0 : ℂ),(1 : ℂ)) := by ext <;> simp
  let D : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ICoord JFour c ((u : ℂ),(betaPt negative : ℂ))
  calc
    _ = D (0,(betaPt negative : ℂ)*Complex.I) :=
      (transport_apply he _).trans (angular_curve_native c (betaPt negative) u hs)
    _ = D (0,(originalTorusAngularSign negative : ℂ)) :=
      congrArg (fun z : ℂ=>D (0,z)) (original_beta_angular_sign negative)
    _ = D (originalTorusAngularSign negative • ((0 : ℂ),(1 : ℂ))) := congrArg D hvec
    _ = originalTorusAngularSign negative • D (0,(1 : ℂ)) := map_smul D _ _
    _ = _ := congrArg (fun v : EuclideanSpace ℝ (Fin 4)=>originalTorusAngularSign negative • v) hcol.symm

theorem originalMarkedTorusLongitudeTarget_holds : originalMarkedTorusLongitudeTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let c := ieMarkedChart T v hT j
  let beta := betaPt (T.sign 1 v j)
  dsimp only
  intro cap M u
  have hs : ((u : ℂ),(beta : ℂ))∈c.source :=
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u beta)
  have he : originalTorusAngularCurve c beta u 0=cap (u : ℂ) := by
    simpa only [originalTorusAngularCurve,Circle.exp_zero,Circle.coe_one,mul_one] using (M.boundary_eq u).symm
  have hc := original_angular_column cap c (T.sign 1 v j) M u hs he
  refine ⟨he,hc,?_⟩
  rw [hc,M.sigma_value]
  exact map_smul (Submodule.mkQ _) _ _
end Poincare4D.ActualOriginalMarkedTorusLongitude
#print axioms Poincare4D.ActualOriginalMarkedTorusLongitude.originalMarkedTorusLongitudeTarget_holds
