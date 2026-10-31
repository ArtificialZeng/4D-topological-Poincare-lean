import ActualVariableEulerTarget
import VariableDiagonalMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariableFieldEuler
open Set Function Filter Metric Topology
open scoped Manifold ContDiff BigOperators
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs ActualDoublePointNormalForm ActualNormalTransition
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariablePushOffDiagonal

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Literal real-complex source translation, with its actual native jet. -/
theorem native_translation_derivative (x a : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv IPlane IPlane (fun v : ℂ => x+v) a) =
      ContinuousLinearMap.id ℝ ℂ := by
  rw [mfderiv_eq_fderiv]
  exact ((hasFDerivAt_id (𝕜 := ℝ) a).const_add x).fderiv

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The source translation has derivative Id; this is a chain rule for the
TRUE physical map and does not substitute a preassigned fixed operator. -/
theorem source_translation_mfderiv (F : ℂ → X) (x a : ℂ)
    (hF : MDifferentiableAt IPlane JFour F (x+a)) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (fun v : ℂ => F (x+v)) a) =
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F (x+a)) := by
  have hT : MDifferentiableAt IPlane IPlane (fun v : ℂ => x+v) a :=
    ((hasFDerivAt_id (𝕜 := ℝ) a).const_add x).differentiableAt.mdifferentiableAt
  have hc := mfderiv_comp a hF hT
  change (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (fun v : ℂ => F (x+v)) a) =
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F (x+a)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv IPlane IPlane (fun v : ℂ => x+v) a) at hc
  rw [native_translation_derivative,ContinuousLinearMap.comp_id] at hc
  exact hc

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Eventual equality includes equality at the true basepoint. The native
mfderiv congruence retains its actual target tangent-fiber cast. -/
theorem eventual_native_derivative (F₁ F₂ : ℂ → X) (a : ℂ)
    (he : F₁ =ᶠ[𝓝 a] F₂) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F₁ a) =
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F₂ a) := by
  have hd : (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F₁ a) =
      (tangentSpaceCast JFour (F₂ a) (F₁ a)).toContinuousLinearMap.comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour F₂ a) :=
    he.mfderiv_eq
  exact hd.trans (by ext v; rfl)

variable {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  {G : CompatiblePlumbingData cap unitDisk P} {D : SameGGlobalPushOffData G}
  {h : ℂ → ℂ} {δ : ℂ}

theorem fieldPush_mdifferentiable (A : VariableFieldConstraints D h δ)
    (hh : ContDiff ℝ ∞ h) (u : ℂ) (hu : u ∈ unitDisk) :
    MDifferentiableAt IPlane JFour (fieldPush G h) u := by
  have hG := native_G_mdiff G (u,h u) (G.source_sub hu)
    (ball_subset_ball D.epsilon_lt_rho.le (A.field_small u hu))
  have hg : ContDiff ℝ ∞ (fun v : ℂ => (v,h v)) := contDiff_id.prodMk hh
  have hgraph : ContMDiff IPlane ICoord ∞ (fun v : ℂ => (v,h v)) := hg.contMDiff
  exact hG.comp u (hgraph.mdifferentiableAt (by simp))

/-- The actual shifted source lies STRICTLY inside the full closed foot,
so the primitive constant-on-foot equation holds on a genuine open room. -/
theorem variable_left_eventually (A : VariableFieldConstraints D h δ)
    (i : P.representatives) (a : ℂ) (ha : a ∈ ball (0 : ℂ) G.delta) :
    (fun v : ℂ => fieldPush G h (i.val.val.1+v)) =ᶠ[𝓝 a] leftPush G i δ := by
  filter_upwards [isOpen_ball.mem_nhds ha] with v hv
  unfold fieldPush
  rw [A.left_constant i v (ball_subset_closedBall hv)]
  rfl

theorem variable_right_eventually (A : VariableFieldConstraints D h δ)
    (i : P.representatives) (a : ℂ) (ha : a ∈ ball (0 : ℂ) G.delta) :
    (fun v : ℂ => fieldPush G h (i.val.val.2+v)) =ᶠ[𝓝 a] rightPush G i δ := by
  filter_upwards [isOpen_ball.mem_nhds ha] with v hv
  unfold fieldPush
  rw [A.right_constant i v (ball_subset_closedBall hv)]
  rfl

/-- Differentiate the TRUE fieldPush at the actual left shifted source. -/
theorem variable_left_derivative (A : VariableFieldConstraints D h δ)
    (hh : ContDiff ℝ ∞ h) (i : P.representatives) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (fieldPush G h) (i.val.val.1+leftOffset G i δ)) =
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ)) := by
  have hc : δ ∈ ball (0 : ℂ) D.cells.epsilon :=
    ball_subset_ball D.epsilon_lt_cells.le A.delta_small
  have ha : leftOffset G i δ ∈ ball (0 : ℂ) G.delta :=
    ball_subset_ball D.cells.s_lt_delta.le (D.cells.left_offset_small i δ hc)
  have hu : i.val.val.1+leftOffset G i δ ∈ unitDisk :=
    (indexed_sources_mem G D.cells δ hc (i,false)).2
  exact (source_translation_mfderiv (fieldPush G h) i.val.val.1 (leftOffset G i δ)
      (fieldPush_mdifferentiable A hh _ hu)).symm.trans
    (eventual_native_derivative _ _ _ (variable_left_eventually A i _ ha))

theorem variable_right_derivative (A : VariableFieldConstraints D h δ)
    (hh : ContDiff ℝ ∞ h) (i : P.representatives) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (fieldPush G h) (i.val.val.2+rightOffset G i δ)) =
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ)) := by
  have hc : δ ∈ ball (0 : ℂ) D.cells.epsilon :=
    ball_subset_ball D.epsilon_lt_cells.le A.delta_small
  have ha : rightOffset G i δ ∈ ball (0 : ℂ) G.delta :=
    ball_subset_ball D.cells.s_lt_delta.le (D.cells.right_offset_small i δ hc)
  have hu : i.val.val.2+rightOffset G i δ ∈ unitDisk :=
    (indexed_sources_mem G D.cells δ hc (i,true)).2
  exact (source_translation_mfderiv (fieldPush G h) i.val.val.2 (rightOffset G i δ)
      (fieldPush_mdifferentiable A hh _ hu)).symm.trans
    (eventual_native_derivative _ _ _ (variable_right_eventually A i _ ha))

end Poincare4D.ActualSameGVariableFieldEuler
#print axioms Poincare4D.ActualSameGVariableFieldEuler.variable_left_derivative
#print axioms Poincare4D.ActualSameGVariableFieldEuler.variable_right_derivative
