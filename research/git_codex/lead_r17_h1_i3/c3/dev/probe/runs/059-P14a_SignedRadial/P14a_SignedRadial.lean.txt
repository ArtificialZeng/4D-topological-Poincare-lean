import I3WCollarNull
import I5XCollarAnnularMap
import I5XPeriodicGerm

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Signed radial collar map around an embedded frontier circle (both modes) -/

theorem signed_radial_candidate {B X V : Set (W U)} (N : NeatFrontier U X)
    (mode : Mode) (G : I5PeriodicEmbeddedRead N B) (hV : IsOpen V)
    (hGV : G.germ.read '' sphere 0 1 ⊆ V) :
    ∃ (d : ℝ) (a : Disk 2 → W U), 0 < d ∧
      ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ a ({0} : Set (Disk 2))ᶜ ∧
      MapsTo a ({0} : Set (Disk 2))ᶜ V ∧
      EqOn a G.germ.read (sphere 0 1) ∧
      (∀ z ≠ 0, N.ρ (a z) = N.c + collarClock (if mode = .attach then d else -d) z) ∧
      (∀ z ∈ sphere (0 : Disk 2) 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel a z)) := by
  have hSComp : IsCompact (G.germ.read '' sphere (0 : Disk 2) 1) := by
    rw [G.germ_image]
    exact (G.period.comp Subtype.val).compact_of_continuous one_ne_zero
      (continuous_subtype_val.comp G.smooth.continuous)
  have hSFr : G.germ.read '' sphere (0 : Disk 2) 1 ⊆ frontier X := by
    rintro _ ⟨z, hz, rfl⟩; exact G.germ.on_level hz
  obtain ⟨O, ε, F, hO, hCO, hε, hFs, hF₀, hFL, hFV⟩ :=
    DGP.compact_native_level_window N hSComp (hSFr.trans N.frontier_subset) hV hGV
  let d : ℝ := ε / 2
  have hd : 0 < d := half_pos hε
  let dS : ℝ := if mode = .attach then d else -d
  have hdS_abs : |dS| = d := by cases mode <;> simp [dS, abs_of_pos hd]
  have hdS_ne : dS ≠ 0 := by cases mode <;> simp [dS, hd.ne']
  let Ω : Set (Disk 2) := ({0} : Set (Disk 2))ᶜ
  let b := G.germ.read ∘ collarDirection
  let q := fun z : Disk 2 => (b z, collarClock dS z)
  let a := F ∘ q
  have hDirNZ : MapsTo collarDirection Ω Ω := fun z hz h0 => by
    have hn := mem_sphere_zero_iff_norm.mp (collarDirection_mem_sphere hz)
    simp [mem_singleton_iff.mp h0] at hn
  have hb : ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ b Ω :=
    G.germ.smooth.comp collarDirection_smooth.contMDiffOn hDirNZ
  have hq : ContMDiffOn 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) ∞ q Ω :=
    hb.prodMk (collarClock_smooth dS).contMDiff.contMDiffOn
  have hbo {z : Disk 2} (hz : z ≠ 0) : b z ∈ O :=
    hCO (mem_image_of_mem _ (collarDirection_mem_sphere hz))
  have ht (z : Disk 2) : collarClock dS z ∈ Ioo (-ε) ε := by
    have h1 : |collarClock dS z| ≤ d := by
      have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
      have hdiv : |(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)| ≤ 1 := by
        rw [abs_le]; constructor
        · exact (le_div_iff₀ hpos).mpr (by linarith [sq_nonneg ‖z‖])
        · exact (div_le_iff₀ hpos).mpr (by linarith)
      change |dS * ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1))| ≤ d
      rw [abs_mul, hdS_abs]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hd.le
    exact abs_lt.mp (h1.trans_lt (by dsimp [d]; linarith))
  have hm : MapsTo q Ω (O ×ˢ Ioo (-ε) ε) := fun z hz => ⟨hbo hz, ht z⟩
  have ha : ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ a Ω := hFs.comp hq hm
  have hLevel (z : Disk 2) (hz : z ≠ 0) : N.ρ (a z) = N.c + collarClock dS z := by
    have hzF := G.germ.on_level (collarDirection_mem_sphere hz)
    have he := hFL (b z) (hbo hz) (collarClock dS z) (ht z)
    rw [show N.ρ (b z) = N.c from N.frontier_subset hzF] at he; exact he
  have hsnonzero {z : Disk 2} (hz : z ∈ sphere (0 : Disk 2) 1) : z ≠ 0 := fun e => by
    have h := mem_sphere_zero_iff_norm.mp hz; simp [e] at h
  refine ⟨d, a, hd, ha, hFV.comp hm, ?_, hLevel, ?_⟩
  · intro z hz
    change F (b z, collarClock dS z) = G.germ.read z
    rw [(collarClock_eq_zero_iff hdS_ne).mpr hz, hF₀ _ (hbo (hsnonzero hz))]
    change G.germ.read (collarDirection z) = _; rw [collarDirection_eq_self hz]
  · intro z hz
    let D := mfderiv 𝓘(ℝ, Disk 2) nativeModel a z
    have hz₀ : z ≠ 0 := hsnonzero hz
    have hp : IsOpen Ω := isOpen_compl_singleton
    have hn := hp.mem_nhds (show z ∈ Ω from hz₀)
    have haD := ((ha z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hbD := ((hb z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hqD := ((hq z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hqO : q z ∈ O ×ˢ Ioo (-ε) ε := hm hz₀
    have hFD := ((hFs _ hqO).contMDiffAt ((hO.prod isOpen_Ioo).mem_nhds hqO)).mdifferentiableAt (by simp)
    have hcD := (collarClock_smooth dS).contMDiff.mdifferentiableAt (by simp) (x := z)
    have hScalar : (N.ρ ∘ a) =ᶠ[𝓝 z] (fun w => collarClock dS w + N.c) := by
      filter_upwards [hn] with w hw; exact (hLevel w hw).trans (add_comm _ _)
    have hDScalar := mfderiv_comp z (N.smooth.mdifferentiableAt (by simp)) haD
    rw [mfderiv_eq_fderiv, hScalar.fderiv_eq,
      (((collarClock_smooth dS).differentiable (by simp) z).hasFDerivAt.add_const N.c).fderiv] at hDScalar
    have hkernel (v : Disk 2) (hv : D v = 0) : v = 0 := by
      have hcv : fderiv ℝ (collarClock dS) z v = 0 := by
        have h := DFunLike.congr_fun hDScalar v
        change _ = (mfderiv nativeModel 𝓘(ℝ) N.ρ (a z)) (D v) at h
        rwa [hv, map_zero] at h
      have hvT : fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 := by
        rw [collarClock_fderiv_at_sphere dS hz] at hcv
        change (dS / 2) * fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 at hcv
        exact (mul_eq_zero.mp hcv).resolve_left (div_ne_zero hdS_ne two_ne_zero)
      let q₀ := fun w : Disk 2 => (b w, (0 : ℝ))
      have hqq : q z = q₀ z := Prod.ext rfl ((collarClock_eq_zero_iff hdS_ne).mpr hz)
      have hq₀D : MDifferentiableAt 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q₀ z := hbD.prodMk mdifferentiableAt_const
      have hqEq : mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q z v =
          mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q₀ z v := by
        change mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) (fun w => (b w, collarClock dS w)) z v =
          mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) (fun w => (b w, (0 : ℝ))) z v
        rw [mfderiv_prodMk hbD hcD, mfderiv_prodMk hbD mdifferentiableAt_const, mfderiv_eq_fderiv, mfderiv_const]
        exact Prod.ext rfl hcv
      have hFComp := mfderiv_comp z hFD hqD
      have hF0Comp := mfderiv_comp z (hqq ▸ hFD) hq₀D
      have he : (F ∘ q₀) =ᶠ[𝓝 z] b := by filter_upwards [hn] with w hw; exact hF₀ (b w) (hbo hw)
      have hbzero : mfderiv 𝓘(ℝ, Disk 2) nativeModel b z v = 0 := by
        have heD := DGP.model_mfderiv_eq_of_eventuallyEq (I := 𝓘(ℝ, Disk 2)) (J := nativeModel) he
        rw [← heD, hF0Comp]
        have hh := DFunLike.congr_fun hFComp v
        change D v = (mfderiv (nativeModel.prod 𝓘(ℝ)) nativeModel F (q z))
          (mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q z v) at hh
        rw [hv, hqq] at hh
        exact (hh.trans (congrArg (fun t => (mfderiv (nativeModel.prod 𝓘(ℝ)) nativeModel F (q₀ z)) t) hqEq)).symm
      have hdDir := ((collarDirection_smooth z hz₀).contDiffAt hn).differentiableAt (by simp)
      have hGmD := ((G.germ.smooth z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
      have hDb := mfderiv_comp z (collarDirection_eq_self hz ▸ hGmD) hdDir.mdifferentiableAt
      change mfderiv 𝓘(ℝ, Disk 2) nativeModel (G.germ.read ∘ collarDirection) z v = 0 at hbzero
      rw [hDb, mfderiv_eq_fderiv] at hbzero
      change mfderiv 𝓘(ℝ, Disk 2) nativeModel G.germ.read (collarDirection z) (fderiv ℝ collarDirection z v) = 0 at hbzero
      rw [collarDirection_tangent_derivative hz hvT, collarDirection_eq_self hz] at hbzero
      exact G.germ.tangent z hz v hvT hbzero
    intro v w hvw
    exact sub_eq_zero.mp (hkernel (v - w) (by rw [map_sub]; exact sub_eq_zero.mpr hvw))

end Poincare4D.H1.Handle.I3W
