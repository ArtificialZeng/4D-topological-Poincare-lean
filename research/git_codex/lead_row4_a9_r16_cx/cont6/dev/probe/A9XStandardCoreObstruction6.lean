import A9XPositiveCenterSupport6
import A9XNativeSheet4
import A9XPinnedAtlas6
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- For a positive port, a track fixed off the canonical support cannot
give an immersion with the standard source atlas. -/
theorem positiveCore_fixed_no_standard_immersion {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hc : RootChartsCompatible S C)
    (a : PortIndex Q 1) (hs : Q.sign 1 a.1 a.2 = false)
    (f : C(Plane,Complement Q))
    (hfix : ∀ z, z ∉ joinSupport a → f z = actualExtendedCore Q a z)
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f) :
    I.source ≠ standardCharts Plane := by
  intro hstd
  letI := S.charts
  letI := S.manifold
  let γ := positiveCenterSource a
  let z := γ 0
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  let b (l : ℝ) (hl : |l| < 1/64) : strictStrip :=
    ⟨unscaleGenerator (positiveCenterRaw l),positiveCenterRaw_strict l hl⟩
  let w := nativeStageCoord a (b 0 positiveCenter_zero_small).val
  have hmem (l : ℝ) (hl : |l| < 1/64) : nativeStageCoord a (b l hl).val ∈ φ.source := by
    rw [hsrc]
    exact nativeStageCoord_mem a (b l hl)
  have hlocal (l : ℝ) (hl : |l| < 1/64) (hz : γ l ∉ joinSupport a) :
      φ (nativeStageCoord a (b l hl).val) = (f (γ l)).val := by
    rw [hfix _ hz,positiveCenterRaw_read a hs l hl,strictStageRead_blockChart]
    exact hφ _ (nativeStageCoord_mem a (b l hl))
  have hw : w ∈ φ.source := hmem 0 positiveCenter_zero_small
  have hzero : φ w = (f z).val :=
    hlocal 0 positiveCenter_zero_small (positiveCenter_off_joinSupport a hs)
  have hz : z ∈ I.source.regular := by rw [hstd]; exact mem_univ z
  have hN₀ := (stageCoreSheet_regular hc I z hz φ w hw hzero).1
  rw [hstd] at hN₀
  let N := fun y : Plane => φ.symm (f y).val
  have hN : ContDiffAt ℝ ∞ N z := hN₀
  let P := ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)
  let c : FourSpace := (FiniteKinkPorts.center (rightPort a),0)
  let U := fun v : FourSpace => (P (v-c)).1.im
  have hU : ContDiff ℝ ∞ U :=
    Complex.imCLM.contDiff.comp (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff
      |>.comp (P.contDiff.comp (contDiff_id.sub contDiff_const))
  let g : ℝ → ℝ := U ∘ N ∘ γ
  have hg : DifferentiableAt ℝ g 0 := by
    have hγ : ContDiffAt ℝ ∞ γ 0 := positiveCenterSource_smoothAt_zero a
    exact (hU.contDiffAt.comp 0 (hN.comp 0 hγ)).differentiableAt (by simp)
  have hsmall : ∀ᶠ l in 𝓝 (0 : ℝ), |l| < 1/64 := by
    exact (isOpen_lt continuous_id.abs continuous_const).mem_nhds positiveCenter_zero_small
  have hread : ∀ᶠ l in 𝓝 (0 : ℝ), g l = 1/16 + (3/2)*max (-l) 0 := by
    filter_upwards [hsmall,positiveCenter_near_off_joinSupport a hs] with l hl hOff
    have he : N (γ l) = nativeStageCoord a (b l hl).val := by
      change φ.toOpenPartialHomeomorph.symm (f (γ l)).val = _
      rw [← hlocal l hl hOff]
      exact φ.toOpenPartialHomeomorph.left_inv (hmem l hl)
    have hval : nativeStageCoord a (b l hl).val = P (positiveCenterRaw l) + c := by
      change P (stripScaling (unscaleGenerator (positiveCenterRaw l))) + c = _
      rw [stripScaling_unscaleGenerator]
    have hinv : Function.Involutive P :=
      ThreeStageSmoothAtlas.portMap_portMap (Q.sign 1 a.1) (rightPort a)
    change (P (N (γ l)-c)).1.im = _
    rw [he,hval,add_sub_cancel_right,hinv]
    exact positiveCenterRead_first l
  let v := fun l : ℝ => (4/3 : ℝ)*(g l-1/16)+l
  have hv : DifferentiableAt ℝ v 0 :=
    ((differentiableAt_const (4/3 : ℝ)).mul (hg.sub (differentiableAt_const (1/16 : ℝ)))).add differentiableAt_id
  have he : (abs : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] v := by
    filter_upwards [hread] with l hl
    change |l| = (4/3 : ℝ)*(g l-1/16)+l
    rw [hl]
    rcases le_or_gt l 0 with hl | hl
    · rw [abs_of_nonpos hl,max_eq_left (neg_nonneg.mpr hl)]
      ring
    · rw [abs_of_nonneg hl.le,max_eq_right (neg_nonpos.mpr hl.le)]
      ring
  exact not_differentiableAt_abs_zero (hv.congr_of_eventuallyEq he)

/-- The standard-source global regularity target fails at the actual
positive pinned port, strictly before the attaching circle. -/
theorem positivePinned_not_joinedCoreStageRegular :
    ¬ JoinedCoreStageRegular positivePinnedR32.smoothStage unaryPort := by
  intro h
  let I := joinedCoreImmersionOfStage positivePinnedR32.smoothStage positivePinnedAtlas
    positivePinnedAtlas_compatible positivePinnedAtlas_cover unaryPort h
  exact positiveCore_fixed_no_standard_immersion positivePinnedR32.smoothStage positivePinnedAtlas
    positivePinnedAtlas_compatible unaryPort rfl (joinedCore unaryPort)
    (fun z hz => joinTrack_fixed unaryPort 1 z hz) I rfl

/-- The obstruction concerns an exact source choice inside the frozen
record and applies to every core track with the specified support. -/
theorem positivePinned_standardSource_geometry_empty :
    IsEmpty {E : Row3GeometryR32 unaryTower positivePinnedR32.smoothStage joinSupport //
      (E.core_immersion unaryPort).source = standardCharts Plane} := by
  refine ⟨fun ⟨E,hE⟩ => ?_⟩
  apply positiveCore_fixed_no_standard_immersion positivePinnedR32.smoothStage E.charts E.compatible
    unaryPort rfl (E.core unaryPort) _ (E.core_immersion unaryPort) hE
  intro z hz
  rw [← E.core_track_one unaryPort z]
  exact E.core_track_fixed unaryPort 1 z hz

end Poincare4D.A9X
