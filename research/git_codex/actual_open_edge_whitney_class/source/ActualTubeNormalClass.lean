import ActualJoinSheetLine

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (a : NormalBall r)

/-- ACTUAL tube-normal lift of the chosen normal-coordinate vector.
The normal-ball inclusion derivative is explicitly inverted, rather than
silently identifying native tangent coordinates with global coordinates. -/
def tubeCoordinateLift (u : CellBoundary 3) (w : E2) :
    TangentSpace (𝓡∂ 4) (normalSlice O T a u) :=
  wholeTubeDerivativeAt O T (a,u)
    ((openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalBallOpen r) a).symm w,0)

/-- Exact actual normal coordinate of that native tangent lift. -/
theorem tubeCoordinateLift_reading (u : CellBoundary 3) (w : E2) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)
      (tubeCoordinateLift O T a u w) = w := by
  let z : NormalSphereProduct r := (a,u)
  let E := openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalBallOpen r) a
  have hc := mfderiv_comp z
    ((ambientNormal_smoothAt O T (T z).property).mdifferentiableAt (by simp))
    ((NormalTubeParallelTransversality.wholeTube_smooth O T).mdifferentiableAt (by simp))
  have hcomp : ambientNormal O T ∘ NormalTubeParallelTransversality.wholeTube O T =
      (fun q : NormalSphereProduct r => q.1.val) := funext (ambientNormal_wholeTube O T)
  rw [hcomp,←wholeTubeDerivativeAt_eq O T z] at hc
  have hf := mfderiv_comp z ((normalBall_val_smooth r).mdifferentiableAt (by simp))
    ((contMDiff_fst : ContMDiff NormalProductModel 𝓘(ℝ,E2) ∞
      (Prod.fst : NormalSphereProduct r → NormalBall r)).mdifferentiableAt (by simp))
  rw [mfderiv_fst] at hf
  have he := (DFunLike.congr_fun hc (E.symm w,0)).symm
  have hep := DFunLike.congr_fun hf (E.symm w,0)
  change mfderiv NormalProductModel 𝓘(ℝ,E2)
    (fun q : NormalSphereProduct r => q.1.val) z (E.symm w,0) = _ at hep
  have hh := he.trans hep
  change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)
    (tubeCoordinateLift O T a u w) = E (E.symm w) at hh
  exact hh.trans (E.apply_symm_apply w)

/-- Normal lifts with varying coefficients are continuous in the REAL
native total tangent bundle, via the actual product tangent map. -/
theorem tubeCoordinateLift_continuous {Y : Type} [TopologicalSpace Y]
    (γ : Y → CellBoundary 3) (hγ : Continuous γ)
    (w : Y → E2) (hw : Continuous w) :
    Continuous (fun t : Y =>
      (⟨normalSlice O T a (γ t),tubeCoordinateLift O T a (γ t) (w t)⟩ :
        TangentBundle (𝓡∂ 4) X)) := by
  let E := openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalBallOpen r) a
  have hn : Continuous (fun t : Y =>
      (⟨a,E.symm (w t)⟩ : TangentBundle 𝓘(ℝ,E2) (NormalBall r))) :=
    (FiberBundle.continuous_totalSpaceMk E2 (TangentSpace 𝓘(ℝ,E2)) a).comp
      (E.symm.continuous.comp hw)
  have hs := (Bundle.Trivialization.continuous_zeroSection ℝ
    (F:=E2) (E:=TangentSpace 𝓘(ℝ,E2))).comp hγ
  have hp := (contMDiff_equivTangentBundleProd_symm
    (I:=𝓘(ℝ,E2)) (M:=NormalBall r) (I':=𝓘(ℝ,E2)) (M':=CellBoundary 3) (n:=∞)).continuous.comp
      (hn.prodMk hs)
  have h := ((NormalTubeParallelTransversality.wholeTube_smooth O T).continuous_tangentMap
    (by simp)).comp hp
  convert h using 1
  funext t
  apply congrArg (fun v : TangentSpace (𝓡∂ 4) (normalSlice O T a (γ t)) =>
    (⟨normalSlice O T a (γ t),v⟩ : TangentBundle (𝓡∂ 4) X))
  change wholeTubeDerivativeAt O T (a,γ t) (E.symm (w t),0) =
    mfderiv NormalProductModel (𝓡∂ 4) (NormalTubeParallelTransversality.wholeTube O T)
      (a,γ t) (E.symm (w t),0)
  rw [←wholeTubeDerivativeAt_eq]
  rfl

/-- A TRUE normal-quarter-turn vector is outside the disk derivative
range. This does not claim the whole projected tube-normal plane is rank1. -/
theorem quarter_turn_class_ne_zero
    (D : WholeWhitneyCollar.Plane →L[ℝ] VFour) (N : VFour →L[ℝ] E2)
    (ν : E2) (hν : ν ≠ 0)
    (hσ : N (D (1,0)) = ν) (hτ : N (D (0,1)) = 0)
    (v : VFour) (hv : N v = normalQuarterTurn ν) :
    (Submodule.Quotient.mk v : VFour ⧸ D.range) ≠ 0 := by
  intro hzero
  obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp hzero
  have hread : N (D z) = z.1 • ν := by
    have he : z = z.1 • (1,0) + z.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [he]
    simp only [map_add,map_smul,hσ,hτ,smul_zero,add_zero]
  have he : normalQuarterTurn ν = z.1 • ν := hv.symm.trans ((congrArg N hz).symm.trans hread)
  have hp := normal_quarter_turn_det_pos hν
  have hd : normalDet ν (z.1 • ν) = 0 := by
    simp [normalDet]
    ring
  rw [he] at hp
  linarith

/-- On an ACTUAL join axis, the selected class comes from the original
tube-normal directions and has the quarter-turn of its COMPUTED radial
normal velocity. It is not the second sheet's tangent class. -/
theorem actual_join_normal_quarter_class
    {last : Bool} {η : ℝ} {γ : ℝ → CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O T a γ u v} {hw : η ≤ P.width}
    {K : WholeWhitneyCollar.Plane → X}
    {params : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    {f : ℝ → E2} {ν : E2}
    (J : ActualTubeJoin last η O T a γ P hw K params f ν) (d : X)
    (hf : HasDerivAt f ν 0) (hf0 : f 0 = 0) (hν : ν ≠ 0)
    {t : ℝ} (ht : cornerTime last t ∈ Ioo (-η) η) :
    (Submodule.Quotient.mk (tubeCoordinateLift O T a (γ t) (normalQuarterTurn ν)) :
      TangentSpace (𝓡∂ 4) (joinExtension J d (0,t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)).range) ≠ 0 := by
  let D := mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)
  let N := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (joinExtension J d (0,t))
  have hn := actual_join_normal_derivative_columns J d hf hf0 ht
  apply quarter_turn_class_ne_zero D N ν hν hn.1 hn.2
  dsimp [N]
  rw [join_extension_edge J d ht]
  exact tubeCoordinateLift_reading O T a (γ t) (normalQuarterTurn ν)

end Poincare4D.ActualOpenEdgeWhitney
