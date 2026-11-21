import DGPLevelFamily

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3C (ScalarParameter scalarPerturb)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev LevelRegularOnDisk {X : Set (W U)} (N : NeatFrontier U X) (f : ℂ → W U) :=
  ∀ z ∈ closedBall (0 : ℂ) 1, N.ρ (f z) = N.c →
    fderivWithin ℝ (N.ρ ∘ f) (closedBall 0 1) z ≠ 0

/-- Regularize an actual embedded disk through a smooth supported family.
The whole embedding, prescribed outer shell, support and disjointness
from an arbitrary finite collection of fixed disks are retained. -/
theorem regularize_embedded_complex_disk {X : Set (W U)} (N : NeatFrontier U X)
    (f : ℂ → W U) (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    (hInj : InjOn f (closedBall 0 1))
    (hRank : ∀ z ∈ closedBall (0 : ℂ) 1, Injective
      (mfderivWithin 𝓘(ℝ,ℂ) nativeModel f (closedBall 0 1) z))
    {V : Set (W U)} (hV : IsOpen V) (hI : V ⊆ interiorStratum U)
    (hMap : MapsTo f (ball 0 1) V)
    {r R : ℝ} (hrR : r < R) (hR : R < 1)
    (hShell : ∀ z ∈ closedBall (0 : ℂ) 1, r ≤ ‖z‖ → N.ρ (f z) = N.c →
      fderivWithin ℝ (N.ρ ∘ f) (closedBall 0 1) z ≠ 0)
    {k : ℕ} (other : Fin k → ℂ → W U)
    (hOther : ∀ i, ContinuousOn (other i) (closedBall 0 1))
    (hSep : ∀ i, Disjoint (f '' closedBall 0 1) (other i '' closedBall 0 1)) :
    ∃ g : ℂ → W U, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (closedBall 0 1) ∧
      InjOn g (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective
        (mfderivWithin 𝓘(ℝ,ℂ) nativeModel g (closedBall 0 1) z)) ∧
      LevelRegularOnDisk N g ∧ Nonempty (DiskMotion (univ ×ˢ V) (ball 0 R)ᶜ f g) ∧
      ∀ i, Disjoint (g '' closedBall 0 1) (other i '' closedBall 0 1) := by
  let D := closedBall (0 : ℂ) 1
  let r₀ := closedBall (0 : ℂ) r
  let K := r₀ ∩ (N.ρ ∘ f) ⁻¹' {N.c}
  have hR₀ : r₀ ⊆ D := closedBall_subset_closedBall (hrR.trans hR).le
  have hK : IsCompact K := by
    let : CompactSpace r₀ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let T : Set r₀ := (fun z : r₀ => N.ρ (f z.val)) ⁻¹' {N.c}
    have hCont : Continuous (fun z : r₀ => N.ρ (f z.val)) :=
      N.smooth.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (hf.continuousOn.mono hR₀))
    have hT : IsCompact T := (isClosed_singleton.preimage hCont).isCompact
    have he : Subtype.val '' T = K := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩
      · intro hz; exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    exact he ▸ hT.image continuous_subtype_val
  have hKD : K ⊆ D := inter_subset_left.trans hR₀
  obtain ⟨O,η,flow,hO,hKO,hη,hFlow,hZero,hLevel,hStay⟩ :=
    compact_native_level_window N (hK.image_of_continuousOn (hf.continuousOn.mono hKD))
      (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
      hV (by rintro _ ⟨x,hx,rfl⟩; exact hMap (closedBall_subset_ball (hrR.trans hR) hx.1))
  let U₀ := ball (0 : ℂ) R ∩ f ⁻¹' O
  have hU₀ : IsOpen U₀ :=
    (hf.continuousOn.mono ((ball_subset_ball hR.le).trans ball_subset_closedBall)).isOpen_inter_preimage
      isOpen_ball hO
  have hKU : K ⊆ U₀ := fun x hx => ⟨closedBall_subset_ball hrR hx.1,hKO (mem_image_of_mem _ hx)⟩
  obtain ⟨χ,hχ,hχI,hχC,hχU,hχK⟩ := smooth_cutoff_for_compact hK hU₀ hKU
  have hχD : tsupport χ ⊆ ball (0 : ℂ) 1 := fun _ hz => ball_subset_ball hR.le (hχU hz).1
  obtain ⟨F,hFC,hFS,hF₀,hFix,hVq,hρ⟩ :=
    supported_level_family N f hf hMap hO hη flow hFlow hZero hLevel hStay χ hχ hχI
      (fun _ hz => ⟨hχD hz,(hχU hz).2⟩)
  let P₀ := ball (0 : ScalarParameter) (η/3)
  have hP₀ : (0 : ScalarParameter) ∈ P₀ := mem_ball_self (by positivity)
  have hStable := embedded_disk_stable_under_smooth_family (V := P₀) isOpen_ball hP₀ hFS hFC hχC hχD
    (fun z hz => by rw [hF₀]; exact hI (hMap (hχD hz)))
    (fun q _ z hz => (hFix q z hz).trans (hF₀ z).symm)
    ((funext hF₀).symm ▸ hInj) ((funext hF₀).symm ▸ hRank)
  have hOthers (i : Fin k) : ∀ᶠ p in 𝓝 (0 : ScalarParameter),
      ∀ x ∈ D, ∀ y ∈ D, F (p,x) ≠ other i y := by
    have hh := compact_pairs_stay_disjoint (V := P₀) (D := D) (D' := D)
      isOpen_ball hP₀ ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
      Subset.rfl hFC ((hOther i).comp continuous_snd.continuousOn (fun _ hz => hz.2))
      (fun z hz => by
        rw [hF₀]
        exact fun hh => Set.disjoint_left.mp (hSep i) (mem_image_of_mem f hz.1)
          (hh.symm ▸ mem_image_of_mem (other i) hz.2))
    exact hh.mono (fun p hp x hx y hy => hp.2 (x,y) ⟨hx,hy⟩)
  have hAll : ∀ᶠ p in 𝓝 (0 : ScalarParameter),
      ∀ i x, x ∈ D → ∀ y ∈ D, F (p,x) ≠ other i y := by
    rw [Filter.eventually_all]
    exact hOthers
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hStable.and hAll)
  let v : ℂ → ℝ := (N.ρ ∘ f) - fun _ => N.c
  have hSmooth := (contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hf))
  have hv : ContDiffOn ℝ 2 v (ball 0 1) :=
    ((hSmooth.mono ball_subset_closedBall).of_le (by simp)).sub contDiffOn_const
  have hFixed (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (h0 : χ z = 0) (hV0 : v z = 0) :
      fderiv ℝ v z ≠ 0 := by
    have hLevel : N.ρ (f z) = N.c := sub_eq_zero.mp hV0
    have hRad : r < ‖z‖ := by
      by_contra! h
      have hk : z ∈ K := ⟨mem_closedBall_zero_iff.mpr h,hLevel⟩
      have hOne : χ z = 1 := (show z ∈ {x | χ x = 1} from interior_subset (hχK hk))
      exact zero_ne_one (h0.symm.trans hOne)
    have hN : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have h := hShell z (ball_subset_closedBall hz) hRad.le hLevel
    rw [fderivWithin_of_mem_nhds hN] at h
    have hd := ((hSmooth z (ball_subset_closedBall hz)).contDiffAt hN).differentiableAt (by simp)
    change fderiv ℝ ((N.ρ ∘ f) - fun _ => N.c) z ≠ 0
    rw [fderiv_sub hd (differentiableAt_const _),fderiv_fun_const]
    simpa using h
  obtain ⟨p,hp,hReg⟩ := I3C.exists_small_scalar_regularPerturb isOpen_ball hv (hχ.of_le (by simp))
    (fun z => (hχI z).1) hε hFixed
  obtain ⟨⟨hp₀,hInj',hRank'⟩,hAvoid⟩ := hBall (mem_ball_zero_iff.mpr hp)
  let g (z : ℂ) := F (p,z)
  have hg := smooth_slice_on_disk hFS hf hχC.isClosed hχD hp₀ (hFix p)
  let H := diskMotion_of_parameter_segment (Q := univ ×ˢ V) (mem_ball_zero_iff.mp hp₀) hFC hF₀ hFix
    (fun v hv z hz => ⟨mem_univ _,hVq v hv z hz⟩)
  refine ⟨g,hg,hInj',hRank',?_,⟨⟨H.move,H.start,H.finish,
    fun t z hz => H.fixed t z (fun e => hz (hχU e).1),H.graph⟩⟩,?_⟩
  · intro z hz h0
    by_cases hb : z ∈ ball (0 : ℂ) 1
    · have hE : ((N.ρ ∘ g) - fun _ => N.c) =ᶠ[𝓝 z] scalarPerturb v χ p := by
        filter_upwards [isOpen_ball.mem_nhds hb] with w hw
        exact hρ p hp₀ w hw
      have hN : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall
      rw [fderivWithin_of_mem_nhds hN]
      intro hBad
      apply hReg z hb (by rw [← hρ p hp₀ z hb]; change N.ρ (g z)-N.c = 0; rw [h0,sub_self])
      have hd := (((contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hg)) z hz).contDiffAt hN)
        |>.differentiableAt (by simp)
      rw [← hE.fderiv_eq (𝕜 := ℝ),fderiv_sub hd (differentiableAt_const _),fderiv_fun_const]
      simpa using hBad
    · have hnorm : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hb (mem_ball_zero_iff.mpr h))
      have hN : g =ᶠ[𝓝 z] f := by
        have hOpen : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hOpen.mem_nhds (hR.trans_le hnorm)] with w hw
        exact hFix p w (fun hh => (not_lt_of_ge (LT.lt.le hw)) (mem_ball_zero_iff.mp (hχU hh).1))
      have hE : (N.ρ ∘ g) =ᶠ[𝓝 z] N.ρ ∘ f := hN.fun_comp N.ρ
      rw [hE.fderivWithin_eq_of_nhds]
      exact hShell z hz ((hrR.trans hR).le.trans hnorm) ((congrArg N.ρ hN.eq_of_nhds).symm.trans h0)
  · intro i
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hAvoid i x hx y hy he.symm

end Poincare4D.H1.Handle.DGP
