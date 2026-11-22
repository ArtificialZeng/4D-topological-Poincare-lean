import I5XCollarRadialJet
import DGPLevelWindow
import DGPNativeStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A smooth marked circle with a full tangential differential. No transverse
direction is assumed before the level motion is applied. -/
structure I5MarkedRegularCircle (X B : Set (W U)) where
  circle : I5C.EmbeddedFrontierCircle X B
  tangent : ∀ z ∈ sphere (0 : Disk 2) 1, ∀ v : Disk 2,
    fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 →
    mfderiv 𝓘(ℝ,Disk 2) nativeModel circle.map z v = 0 → v = 0

private abbrev puncturedDiskPlane := ({0} : Set (Disk 2))ᶜ

/-- The level window supplies a bounded displacement of a smooth marked
circle. The target may be any open neighborhood of that particular circle. -/
theorem i5_radial_annular_read {X B V : Set (W U)} (N : NeatFrontier U X)
    (C : I5C.EmbeddedFrontierCircle X B) (hV : IsOpen V)
    (hCV : C.map '' sphere 0 1 ⊆ V) :
    ∃ (d : ℝ) (F : W U × ℝ → W U) (O : Set (W U)) (ε : ℝ),
      0 < d ∧ d < ε ∧ IsOpen O ∧ C.map '' sphere 0 1 ⊆ O ∧
      ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ F (O ×ˢ Ioo (-ε) ε) ∧
      (∀ w ∈ O, F (w,0) = w) ∧
      (∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (F (w,t)) = N.ρ w + t) ∧
      MapsTo F (O ×ˢ Ioo (-ε) ε) V := by
  obtain ⟨O,ε,F,hO,hCO,hε,hFs,hF₀,hFL,hFV⟩ := DGP.compact_native_level_window N
    ((isCompact_sphere (0 : Disk 2) 1).image C.smooth.continuous)
    (C.in_frontier.trans N.frontier_subset) hV hCV
  exact ⟨ε/2,F,O,ε,by linarith,by linarith,hO,hCO,hFs,hF₀,hFL,hFV⟩

/-- The actual radial candidate has full rank on the marked sphere. Its
tangent directions are carried by the old circle, and its independent
radial direction is detected by the defining scalar. -/
theorem i5_radial_candidate {X B V : Set (W U)} (N : NeatFrontier U X)
    (C : I5MarkedRegularCircle X B) (hV : IsOpen V)
    (hCV : C.circle.map '' sphere 0 1 ⊆ V) :
    ∃ (d : ℝ) (a : Disk 2 → W U), 0 < d ∧
      ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ a puncturedDiskPlane ∧
      MapsTo a puncturedDiskPlane V ∧ EqOn a C.circle.map (sphere 0 1) ∧
      (∀ z ≠ 0, N.ρ (a z) = N.c + collarClock d z) ∧
      (∀ z ∈ sphere (0 : Disk 2) 1,
        Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel a z)) := by
  obtain ⟨d,F,O,ε,hd,hdε,hO,hCO,hFs,hF₀,hFL,hFV⟩ :=
    i5_radial_annular_read N C.circle hV hCV
  let b := C.circle.map ∘ collarDirection
  let q := fun z : Disk 2 => (b z,collarClock d z)
  let a := F ∘ q
  have hb : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ b puncturedDiskPlane :=
    C.circle.smooth.comp_contMDiffOn collarDirection_smooth.contMDiffOn
  have hq : ContMDiffOn 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) ∞ q puncturedDiskPlane :=
    hb.prodMk (collarClock_smooth d).contMDiff.contMDiffOn
  have hbo {z : Disk 2} (hz : z ≠ 0) : b z ∈ O :=
    hCO (mem_image_of_mem _ (collarDirection_mem_sphere hz))
  have ht (z : Disk 2) : collarClock d z ∈ Ioo (-ε) ε := abs_lt.mp
    ((collarClock_abs_le hd.le z).trans_lt hdε)
  have hm : MapsTo q puncturedDiskPlane (O ×ˢ Ioo (-ε) ε) :=
    fun z hz => ⟨hbo hz,ht z⟩
  have ha : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ a puncturedDiskPlane :=
    hFs.comp hq hm
  have hLevel (z : Disk 2) (hz : z ≠ 0) : N.ρ (a z) = N.c + collarClock d z := by
    have hzF := C.circle.in_frontier (mem_image_of_mem _ (collarDirection_mem_sphere hz))
    have he := hFL (b z) (hbo hz) (collarClock d z) (ht z)
    rw [show N.ρ (b z) = N.c from N.frontier_subset hzF] at he
    exact he
  have hsnonzero {z : Disk 2} (hz : z ∈ sphere 0 1) : z ≠ 0 := by
    intro e
    have h := mem_sphere_zero_iff_norm.mp hz
    simp [e] at h
  refine ⟨d,a,hd,ha,hFV.comp hm,?_,hLevel,?_⟩
  · intro z hz
    change F (b z,collarClock d z) = C.circle.map z
    rw [(collarClock_eq_zero_iff hd.ne').mpr hz,hF₀ _ (hbo (hsnonzero hz))]
    change C.circle.map (collarDirection z) = _
    rw [collarDirection_eq_self hz]
  · intro z hz
    let D := mfderiv 𝓘(ℝ,Disk 2) nativeModel a z
    have hz₀ : z ≠ 0 := hsnonzero hz
    have hp : IsOpen puncturedDiskPlane := isOpen_compl_singleton
    have hn := hp.mem_nhds (show z ∈ puncturedDiskPlane from hz₀)
    have haD := ((ha z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hbD := ((hb z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hqD := ((hq z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hqO : q z ∈ O ×ˢ Ioo (-ε) ε := hm hz₀
    have hFD := ((hFs _ hqO).contMDiffAt
      ((hO.prod isOpen_Ioo).mem_nhds hqO)).mdifferentiableAt (by simp)
    have hcD := (collarClock_smooth d).contMDiff.mdifferentiableAt (by simp) (x := z)
    have hScalar : (N.ρ ∘ a) =ᶠ[𝓝 z] (fun w => collarClock d w + N.c) := by
      filter_upwards [hn] with w hw
      exact (hLevel w hw).trans (add_comm _ _)
    have hDScalar := mfderiv_comp z (N.smooth.mdifferentiableAt (by simp)) haD
    rw [mfderiv_eq_fderiv,hScalar.fderiv_eq,
      (((collarClock_smooth d).differentiable (by simp) z).hasFDerivAt.add_const N.c).fderiv]
      at hDScalar
    have hkernel (v : Disk 2) (hv : D v = 0) : v = 0 := by
      have hcv : fderiv ℝ (collarClock d) z v = 0 := by
        have h := DFunLike.congr_fun hDScalar v
        change _ = (mfderiv nativeModel 𝓘(ℝ) N.ρ (a z)) (D v) at h
        rwa [hv,map_zero] at h
      have hvT : fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 := by
        rw [collarClock_fderiv_at_sphere d hz] at hcv
        change (d/2) * fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 at hcv
        exact (mul_eq_zero.mp hcv).resolve_left (by positivity)
      let q₀ := fun w : Disk 2 => (b w,(0 : ℝ))
      have hqq : q z = q₀ z := Prod.ext rfl ((collarClock_eq_zero_iff hd.ne').mpr hz)
      have hq₀D : MDifferentiableAt 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) q₀ z :=
        hbD.prodMk mdifferentiableAt_const
      have hqEq : mfderiv 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) q z v =
          mfderiv 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) q₀ z v := by
        change mfderiv 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) (fun w => (b w,collarClock d w)) z v =
          mfderiv 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) (fun w => (b w,(0 : ℝ))) z v
        rw [mfderiv_prodMk hbD hcD, mfderiv_prodMk hbD mdifferentiableAt_const,
          mfderiv_eq_fderiv, mfderiv_const]
        exact Prod.ext rfl hcv
      have hFComp := mfderiv_comp z hFD hqD
      have hF0D : MDifferentiableAt (nativeModel.prod 𝓘(ℝ)) nativeModel F (q₀ z) :=
        hqq ▸ hFD
      have hF0Comp := mfderiv_comp z hF0D hq₀D
      have he : (F ∘ q₀) =ᶠ[𝓝 z] b := by
        filter_upwards [hn] with w hw
        exact hF₀ (b w) (hbo hw)
      have hbzero : mfderiv 𝓘(ℝ,Disk 2) nativeModel b z v = 0 := by
        have heD := DGP.model_mfderiv_eq_of_eventuallyEq
          (I := 𝓘(ℝ,Disk 2)) (J := nativeModel) he
        rw [← heD,hF0Comp]
        have hh := DFunLike.congr_fun hFComp v
        change D v = (mfderiv (nativeModel.prod 𝓘(ℝ)) nativeModel F (q z))
          (mfderiv 𝓘(ℝ,Disk 2) (nativeModel.prod 𝓘(ℝ)) q z v) at hh
        rw [hv,hqq] at hh
        exact (hh.trans (congrArg
          (fun t => (mfderiv (nativeModel.prod 𝓘(ℝ)) nativeModel F (q₀ z)) t) hqEq)).symm
      have hdDir := ((collarDirection_smooth z hz₀).contDiffAt hn).differentiableAt (by simp)
      have hDb := mfderiv_comp z (C.circle.smooth.mdifferentiableAt (by simp)) hdDir.mdifferentiableAt
      change mfderiv 𝓘(ℝ,Disk 2) nativeModel (C.circle.map ∘ collarDirection) z v = 0 at hbzero
      rw [hDb,mfderiv_eq_fderiv] at hbzero
      change mfderiv 𝓘(ℝ,Disk 2) nativeModel C.circle.map (collarDirection z)
        (fderiv ℝ collarDirection z v) = 0 at hbzero
      rw [collarDirection_tangent_derivative hz hvT,collarDirection_eq_self hz] at hbzero
      exact C.tangent z hz v hvT hbzero
    intro v w hvw
    change D v = D w at hvw
    apply sub_eq_zero.mp (hkernel (v-w) _)
    rw [map_sub,hvw,sub_self]

end Poincare4D.H1.Handle.I5X
