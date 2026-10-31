import VariableDiagonalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffDiagonal
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs ActualNormalTransition ActualDoublePointNormalForm
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling ActualSameGPushOffNativeSign

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  (G : CompatiblePlumbingData cap unitDisk P)

def normalGraph (h : ℂ → ℂ) (u : ℂ) : Ambient := (u,h u)

theorem graph_hasFDeriv (h : ℂ → ℂ) (z : ℂ) (hh : DifferentiableAt ℝ h z) :
    HasFDerivAt (normalGraph h)
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ h z)) z :=
  (hasFDerivAt_id (𝕜 := ℝ) z).prodMk hh.hasFDerivAt

theorem graph_native_derivative (h : ℂ → ℂ) (z : ℂ) (hh : DifferentiableAt ℝ h z) :
    (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (normalGraph h) z)=
      (ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ h z) := by
  rw [mfderiv_eq_fderiv]
  exact (graph_hasFDeriv h z hh).fderiv

theorem variable_physical (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk) (h0 : h z=0) :
    variablePush G h z=cap z := by
  unfold variablePush
  rw [h0]
  exact G.zero z (G.source_sub hz)

/-- Genuine native chain rule for the actual variable physical map. -/
theorem variable_ambient_derivative (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (variablePush G h) z)=
    (actualFreeJet G z hz).val.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ h z)) := by
  have hgraph : MDifferentiableAt IPlane ICoord (normalGraph h) z :=
    (graph_hasFDeriv h z hh).differentiableAt.mdifferentiableAt
  have hpoint : normalGraph h z=(z,0) := by
    simp only [normalGraph,h0]
  have hG : MDifferentiableAt ICoord JFour G.H (normalGraph h z) := by
    rw [hpoint]
    exact native_G_mdiff G (z,0) (G.source_sub hz) (mem_ball_self G.rho_pos)
  have hcomp := mfderiv_comp z hG hgraph
  change (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour (variablePush G h) z)=
    (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour G.H (normalGraph h z)).comp
      (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (normalGraph h) z) at hcomp
  have hjet : (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour G.H (normalGraph h z))=
      (actualFreeJet G z hz).val.toContinuousLinearMap := by
    rw [hpoint]
    exact (native_freeJet_actual G hfree z hz).symm
  exact hcomp.trans (congrArg₂ (fun A B => A.comp B) hjet (graph_native_derivative h z hh))

/-- The actual physical equality supplies the tangent-fiber transport; the
normal source is the real graph differential, with its genuine zero jet. -/
theorem variable_native_derivative (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) (v : ℂ) :
    tangentTransport (variable_physical G h z hz h0)
      (mfderiv IPlane JFour (variablePush G h) z v)=
      (actualFreeJet G z hz).val (v,fderiv ℝ h z v) := by
  rw [transport_apply]
  have hv := congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v)
    (variable_ambient_derivative G hfree h z hz hh h0)
  dsimp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at hv
  exact hv

theorem variable_diagonal_operator (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) :
    diagonalNativeOperator G h z hz (variable_physical G h z hz h0)=
      (fderiv ℝ h z).toLinearMap := by
  apply LinearMap.ext
  intro v
  change actualNormalRead G z hz (Submodule.Quotient.mk
    (tangentTransport (variable_physical G h z hz h0)
      (mfderiv IPlane JFour (variablePush G h) z v)))=_
  rw [native_normal_read_mk,variable_native_derivative G hfree h z hz hh h0 v]
  exact congrArg Prod.snd ((actualFreeJet G z hz).val.symm_apply_apply (v,fderiv ℝ h z v))

theorem actualVariableDiagonalData (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) : VariableDiagonalOperator G h z hz where
  physical := variable_physical G h z hz h0
  operator := variable_diagonal_operator G hfree h z hz hh h0

theorem sameGVariableDiagonalOperatorTarget_holds : sameGVariableDiagonalOperatorTarget := by
  intro X _ _ _ _ cap _hd P G hfree h z hz hh h0
  exact ⟨actualVariableDiagonalData G hfree h z hz hh h0⟩

end Poincare4D.ActualSameGVariablePushOffDiagonal
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalOperatorTarget_holds
