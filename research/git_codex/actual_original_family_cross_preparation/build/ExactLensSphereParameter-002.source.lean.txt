import OriginalFamilyCrossTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyCrossPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace



/-- The canonical sphere covers a square by smooth transitions of two coordinates;
the existing squareLens then gives EXACTLY the original lens, with no overshoot. -/
theorem smooth_lensSphereParameter :
    ContMDiff ActualFixedSheetTransverseStep.SphereModel IPlane ∞ lensSphereParameter := by
  have hcoord (i : Fin 3) : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 3) => Real.smoothTransition (2 * v i + 1 / 2)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).contDiff).add
        contDiff_const)
  have hp : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      planeCoordinates.symm (Real.smoothTransition (2 * v 0 + 1 / 2),
        Real.smoothTransition (2 * v 1 + 1 / 2) *
          (Real.smoothTransition (2 * v 0 + 1 / 2) *
            (1 - Real.smoothTransition (2 * v 0 + 1 / 2))))) :=
    planeCoordinates.symm.contDiff.comp
      ((hcoord 0).prodMk ((hcoord 1).mul ((hcoord 0).mul (contDiff_const.sub (hcoord 0)))))
  exact hp.contMDiff.comp cellBoundary3_val_smooth

theorem range_lensSphereParameter : range lensSphereParameter = planeCoordinates⁻¹'lens := by
  apply subset_antisymm
  · rintro z ⟨p,rfl⟩
    dsimp [lensSphereParameter]
    change planeCoordinates (planeCoordinates.symm _) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact (squareLens
      (⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
       ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)).property
  · intro z hz
    obtain ⟨w,hw⟩ := squareLens_surjective (⟨planeCoordinates z,hz⟩ : Lens)
    have hs : Icc (0:ℝ) 1 ⊆ Real.smoothTransition '' Icc (0:ℝ) 1 := by
      simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using
        intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one
          Real.smoothTransition.continuous.continuousOn
    obtain ⟨x,hx,hex⟩ := hs w.1.property
    obtain ⟨y,hy,hey⟩ := hs w.2.property
    let a : ℝ := (x - 1 / 2) / 2
    let b : ℝ := (y - 1 / 2) / 2
    have ha : -1/4 ≤ a ∧ a ≤ 1/4 := by dsimp [a]; constructor <;> linarith [hx.1,hx.2]
    have hb : -1/4 ≤ b ∧ b ≤ 1/4 := by dsimp [b]; constructor <;> linarith [hy.1,hy.2]
    have ha2 : a^2 ≤ (1/4:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0≤1/4-a by linarith [ha.2])
        (show 0≤1/4+a by linarith [ha.1])]
    have hb2 : b^2 ≤ (1/4:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0≤1/4-b by linarith [hb.2])
        (show 0≤1/4+b by linarith [hb.1])]
    have hnonneg : 0 ≤ 1 - a^2 - b^2 := by nlinarith
    let v : EuclideanSpace ℝ (Fin 3) := !₂[a,b,Real.sqrt (1-a^2-b^2)]
    have hv : ‖v‖=1 := by
      have hnorm := EuclideanSpace.real_norm_sq_eq v
      have hroot := Real.sq_sqrt hnonneg
      simp [v,Fin.sum_univ_succ] at hnorm
      nlinarith [norm_nonneg v]
    refine ⟨⟨v,hv⟩,?_⟩
    apply planeCoordinates.injective
    change planeCoordinates (planeCoordinates.symm _) = planeCoordinates z
    rw [planeCoordinates.apply_symm_apply]
    have hax : 2*a+1/2=x := by dsimp [a]; ring
    have hby : 2*b+1/2=y := by dsimp [b]; ring
    simpa only [squareLens, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      hax,hby,hex,hey] using congrArg Subtype.val hw

theorem exactLensSphereParameterTarget_holds : exactLensSphereParameterTarget :=
  ⟨smooth_lensSphereParameter,range_lensSphereParameter⟩

end Poincare4D.ActualOriginalFamilyCrossPreparation
