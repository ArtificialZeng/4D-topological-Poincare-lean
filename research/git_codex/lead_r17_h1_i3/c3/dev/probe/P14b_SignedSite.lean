import I3WSignedCollar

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

/-! ## Smoothing and embedding an interior disk request while avoiding a finite family of disks -/

theorem interiorSite_avoiding_disks {B X O_rad : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (Q : InteriorDiskRequest B X N mode)
    (hOradOpen : IsOpen O_rad)
    (hShellOrad : ∀ z : Disk 2, Q.r < ‖z‖ → ‖z‖ ≤ 1 → Q.seed z ∈ O_rad)
    {m : ℕ} (other : Fin m → ℂ → W U)
    (hOther : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ) nativeModel ∞ (other j) (closedBall 0 1)) :
    ∃ (f_full : Disk 2 → W U) (S' : HandleSiteR2 X N mode),
      ∃ hk : S'.k = 2,
      S'.placement = .interior ∧ S'.disk ⊆ B ∧
      (∀ z : Disk 2, S'.core (cast (congrArg Disk hk.symm) z) = f_full z) ∧
      (∀ q : CollarSphere, f_full q.val = Q.seed q.val) ∧
      ∃ r' : ℝ, Q.r < r' ∧ r' < 1 ∧
        (∀ z : Disk 2, r' ≤ ‖z‖ → ‖z‖ ≤ 1 → f_full z ∈ O_rad) ∧
        (∀ j, ∀ z : Disk 2, ‖z‖ ≤ r' → ∀ y ∈ closedBall (0 : ℂ) 1,
          f_full z ≠ other j y) := by
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let f₀ : ℂ → W U := Q.seed ∘ e
  let r₁ : ℝ := (Q.r + 1) / 2
  let r₂ : ℝ := (r₁ + 1) / 2
  let r₃ : ℝ := (r₂ + 1) / 2
  have hr1 : Q.r < r₁ := by dsimp [r₁]; linarith [Q.r_lt_one]
  have hr2 : r₁ < r₂ := by dsimp [r₂, r₁]; linarith [Q.r_lt_one]
  have hr3 : r₂ < r₃ := by dsimp [r₃, r₂, r₁]; linarith [Q.r_lt_one]
  have hr3lt : r₃ < 1 := by dsimp [r₃, r₂, r₁]; linarith [Q.r_lt_one]
  let V_core : Set (W U) := B ∩ interiorStratum U ∩ coreSide X mode
  have hVcoreOpen : IsOpen V_core := by
    refine (Q.support.inter DGP.interior_open).inter ?_
    cases mode <;> [exact (neat_isClosed N).isOpen_compl; exact isOpen_interior]
  let Q_graph : Set (ℂ × W U) :=
    ((univ : Set ℂ) ×ˢ V_core) ∩ (((closedBall (0 : ℂ) r₁)ᶜ ×ˢ O_rad) ∪ (ball (0 : ℂ) r₂ ×ˢ univ))
  have hQgraphOpen : IsOpen Q_graph :=
    (isOpen_univ.prod hVcoreOpen).inter
      ((isClosed_closedBall.isOpen_compl.prod hOradOpen).union (isOpen_ball.prod isOpen_univ))
  have hQgraphInit (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, f₀ z) ∈ Q_graph := by
    have hzD : e z ∈ ball (0 : Disk 2) 1 := by rwa [mem_ball_zero_iff, e.norm_map, ← mem_ball_zero_iff]
    refine ⟨⟨mem_univ _, ⟨Q.band (ball_subset_closedBall hzD), Q.stratum (ball_subset_closedBall hzD)⟩, Q.side hzD⟩, ?_⟩
    by_cases hlt : z ∈ ball (0 : ℂ) r₂
    · exact Or.inr ⟨hlt, mem_univ _⟩
    · left
      have hge : r₂ ≤ ‖z‖ := le_of_not_gt fun h => hlt (mem_ball_zero_iff.mpr h)
      refine ⟨fun h => (not_lt_of_ge (mem_closedBall_zero_iff.mp h)) (hr2.trans_le hge), ?_⟩
      exact hShellOrad (e z) (by rw [e.norm_map]; linarith) (by rw [e.norm_map]; exact (mem_ball_zero_iff.mp hz).le)
  have hf₀Cont : ContinuousOn f₀ (closedBall (0 : ℂ) 1) := (Q.continuous.comp e.continuous).continuousOn
  have hf₀Nat : MapsTo f₀ (ball (0 : ℂ) r₃) (interiorStratum U) := fun z hz =>
    Q.stratum (by rw [mem_closedBall_zero_iff, e.norm_map]; linarith [mem_ball_zero_iff.mp hz])
  have hf₀Init (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzNot : z ∉ closedBall (0 : ℂ) r₁) :
      DGP.SmoothAtDisk f₀ z := by
    have hgt : Q.r < ‖e z‖ := by
      rw [e.norm_map]; exact hr1.trans (lt_of_not_ge fun h => hzNot (mem_closedBall_zero_iff.mpr h))
    have hOpen : IsOpen {x : Disk 2 | Q.r < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have hA : ContMDiffAt 𝓘(ℝ, Disk 2) nativeModel ∞ Q.seed (e z) :=
      (Q.collar_smooth (e z) hgt).contMDiffAt (hOpen.mem_nhds hgt)
    exact (hA.comp z ((DGP.iso_smooth e).contMDiffAt)).contMDiffWithinAt
  obtain ⟨g₁, hg₁Smooth, ⟨M₁⟩⟩ := DGP.smooth_disk_by_finite_charts f₀ hf₀Cont
    (isCompact_closedBall (0 : ℂ) r₁) isOpen_ball (closedBall_subset_ball hr2)
    (ball_subset_ball (hr3.trans hr3lt).le) (hf₀Nat.mono_left (ball_subset_ball hr3.le)) hf₀Init Q_graph hQgraphOpen hQgraphInit
  have hg₁Graph (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, g₁ z) ∈ Q_graph := by
    have h1 := M₁.graph 1 ⟨z, ball_subset_closedBall hz⟩ hz
    rwa [M₁.finish ⟨z, ball_subset_closedBall hz⟩] at h1
  have hg₁Fix : EqOn g₁ f₀ (closedBall (0 : ℂ) 1 ∩ (ball (0 : ℂ) r₂)ᶜ) := M₁.fixed_end
  have hg₁Nat : MapsTo g₁ (ball (0 : ℂ) r₃) (interiorStratum U) := fun z hz =>
    (hg₁Graph z (ball_subset_ball hr3lt.le hz)).1.2.1.2
  obtain ⟨g₂, hg₂Smooth, ⟨M₂⟩, hg₂Rank, hg₂Inj, hg₂Other⟩ :=
    DGP.embed_compact_region_by_finite_charts g₁ hg₁Smooth
      (isCompact_closedBall (0 : ℂ) r₂) isOpen_ball (closedBall_subset_ball hr3)
      (ball_subset_ball hr3lt.le) hg₁Nat Q_graph hQgraphOpen hg₁Graph other hOther
  have hg₂Graph (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, g₂ z) ∈ Q_graph := by
    have h1 := M₂.graph 1 ⟨z, ball_subset_closedBall hz⟩ hz
    rwa [M₂.finish ⟨z, ball_subset_closedBall hz⟩] at h1
  have hg₂Fix (z : ℂ) (hzD : z ∈ closedBall (0 : ℂ) 1) (hzOut : r₃ ≤ ‖z‖) : g₂ z = f₀ z := by
    have hNot3 : z ∉ ball (0 : ℂ) r₃ := fun h => (not_lt_of_ge hzOut) (mem_ball_zero_iff.mp h)
    have hNot2 : z ∉ ball (0 : ℂ) r₂ := fun h => (not_lt_of_ge (hr3.le.trans hzOut)) (mem_ball_zero_iff.mp h)
    exact (M₂.fixed_end ⟨hzD, hNot3⟩).trans (hg₁Fix ⟨hzD, hNot2⟩)
  -- Paste exterior: `f_full z := if ‖z‖ < 1 then g₂ (e.symm z) else Q.seed z`.
  let f_full : Disk 2 → W U := fun z => if ‖z‖ < 1 then g₂ (e.symm z) else Q.seed z
  have hfEqIn (z : Disk 2) (hz : z ∈ closedBall (0 : Disk 2) 1) : f_full z = g₂ (e.symm z) := by
    dsimp [f_full]; split_ifs with hlt
    · rfl
    · have hge : r₃ ≤ ‖e.symm z‖ := by rw [e.symm.norm_map]; linarith [not_lt.mp hlt]
      have hzC : e.symm z ∈ closedBall (0 : ℂ) 1 := by rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]
      exact (show Q.seed z = f₀ (e.symm z) by simp [f₀]).trans (hg₂Fix (e.symm z) hzC hge).symm
  have hfEqShell (z : Disk 2) (hz : r₃ < ‖z‖) : f_full z = Q.seed z := by
    dsimp [f_full]; split_ifs with hlt
    · have hzC : e.symm z ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, e.symm.norm_map]; exact hlt.le
      exact (hg₂Fix (e.symm z) hzC (by rw [e.symm.norm_map]; exact hz.le)).trans (by simp [f₀])
    · rfl
  have hfSmooth : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f_full := by
    intro z
    by_cases hlt : ‖z‖ < 1
    · have hEv : f_full =ᶠ[𝓝 z] (g₂ ∘ e.symm) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
        exact hfEqIn w (mem_closedBall_zero_iff.mpr hw.le)
      have hzB : e.symm z ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, e.symm.norm_map]
      have hG : ContMDiffAt 𝓘(ℝ, ℂ) nativeModel ∞ g₂ (e.symm z) :=
        (hg₂Smooth _ (ball_subset_closedBall hzB)).contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hzB) ball_subset_closedBall)
      exact (hG.comp z (DGP.iso_smooth e.symm).contMDiffAt).congr_of_eventuallyEq hEv
    · have hgt : r₃ < ‖z‖ := hr3lt.trans_le (not_lt.mp hlt)
      have hEv : f_full =ᶠ[𝓝 z] Q.seed := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
        exact hfEqShell w hw
      have hgtQ : Q.r < ‖z‖ := hr1.trans (hr2.trans (hr3.trans hgt))
      exact ((Q.collar_smooth z hgtQ).contMDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hgtQ)).congr_of_eventuallyEq hEv
  have hfInj : InjOn f_full (closedBall (0 : Disk 2) 1) := by
    intro x hx y hy hxy
    rw [hfEqIn x hx, hfEqIn y hy] at hxy
    by_contra hne
    have hneC : e.symm x ≠ e.symm y := fun h => hne (e.symm.injective h)
    have hxC : e.symm x ∈ closedBall (0 : ℂ) 1 := by rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]
    have hyC : e.symm y ∈ closedBall (0 : ℂ) 1 := by rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]
    apply hg₂Inj (e.symm x) hxC (e.symm y) hyC hneC _ hxy
    by_cases hx2 : e.symm x ∈ closedBall (0 : ℂ) r₂
    · exact Or.inr (Or.inl hx2)
    · by_cases hy2 : e.symm y ∈ closedBall (0 : ℂ) r₂
      · exact Or.inr (Or.inr hy2)
      · left
        have hxOut : e.symm x ∉ ball (0 : ℂ) r₂ := fun h => hx2 (ball_subset_closedBall h)
        have hyOut : e.symm y ∉ ball (0 : ℂ) r₂ := fun h => hy2 (ball_subset_closedBall h)
        rw [hg₁Fix ⟨hxC, hxOut⟩, hg₁Fix ⟨hyC, hyOut⟩]
        have hxGt : Q.r < ‖x‖ := hr1.trans (hr2.trans (by rw [← e.symm.norm_map x]; exact lt_of_not_ge fun h => hx2 (mem_closedBall_zero_iff.mpr h)))
        have hyGt : Q.r < ‖y‖ := hr1.trans (hr2.trans (by rw [← e.symm.norm_map y]; exact lt_of_not_ge fun h => hy2 (mem_closedBall_zero_iff.mpr h)))
        intro hEq; exact hne (Q.collar_inj ⟨hx, hxGt⟩ ⟨hy, hyGt⟩ (by simpa [f₀] using hEq))
  have hfRank (x : Disk 2) (hx : x ∈ closedBall (0 : Disk 2) 1) :
      Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel f_full x) := by
    by_cases hx3 : r₃ < ‖x‖
    · have hEv : f_full =ᶠ[𝓝 x] Q.seed := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx3] with w hw; exact hfEqShell w hw
      rw [DGP.model_mfderiv_eq_of_eventuallyEq hEv]
      exact Q.collar_rank x ⟨hx, hr1.trans (hr2.trans (hr3.trans hx3))⟩
    · have hxB : x ∈ ball (0 : Disk 2) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt (not_lt.mp hx3) hr3lt)
      have hxC : e.symm x ∈ closedBall (0 : ℂ) 1 := by rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]
      have hRank2 : DGP.DiskRank g₂ (e.symm x) := by
        apply hg₂Rank (e.symm x) hxC
        by_cases hx2 : e.symm x ∈ closedBall (0 : ℂ) r₂
        · exact Or.inl hx2
        · right
          have hxGt2 : r₂ < ‖e.symm x‖ := lt_of_not_ge fun h => hx2 (mem_closedBall_zero_iff.mpr h)
          have hxBC : e.symm x ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, e.symm.norm_map, ← mem_ball_zero_iff]
          have hOpen : IsOpen (ball (0 : ℂ) 1 ∩ {w : ℂ | r₂ < ‖w‖}) :=
            isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
          have hEv1 : g₁ =ᶠ[𝓝 (e.symm x)] f₀ := by
            filter_upwards [hOpen.mem_nhds ⟨hxBC, hxGt2⟩] with w hw
            exact hg₁Fix ⟨ball_subset_closedBall hw.1, fun hb => (not_lt_of_ge (mem_ball_zero_iff.mp hb).le) hw.2⟩
          have hN : closedBall (0 : ℂ) 1 ∈ 𝓝 (e.symm x) :=
            mem_of_superset (isOpen_ball.mem_nhds hxBC) ball_subset_closedBall
          unfold DGP.DiskRank
          rw [mfderivWithin_of_mem_nhds hN, DGP.model_mfderiv_eq_of_eventuallyEq hEv1]
          have hgtQ : Q.r < ‖x‖ := hr1.trans (hr2.trans (by rwa [← e.symm.norm_map x]))
          have hSeedD : MDifferentiableAt 𝓘(ℝ, Disk 2) nativeModel Q.seed (e (e.symm x)) := by
            rw [e.apply_symm_apply]
            exact ((Q.collar_smooth x hgtQ).contMDiffAt
              ((isOpen_lt continuous_const continuous_norm).mem_nhds hgtQ)).mdifferentiableAt (by simp)
          have hComp := mfderiv_comp (e.symm x) hSeedD ((DGP.iso_smooth e).mdifferentiableAt (by simp))
          change Injective (mfderiv 𝓘(ℝ, ℂ) nativeModel (Q.seed ∘ e) (e.symm x))
          rw [hComp, e.apply_symm_apply]
          have hF : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Disk 2) (e : ℂ → Disk 2) (e.symm x) =
              e.toContinuousLinearEquiv.toContinuousLinearMap :=
            (mfderiv_eq_fderiv (f := (e : ℂ → Disk 2))).trans e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
          rw [hF]
          exact (Q.collar_rank x ⟨hx, hgtQ⟩).comp e.injective
      have hEv : f_full =ᶠ[𝓝 x] (g₂ ∘ e.symm) := by
        filter_upwards [isOpen_ball.mem_nhds hxB] with w hw; exact hfEqIn w (ball_subset_closedBall hw)
      rw [DGP.model_mfderiv_eq_of_eventuallyEq hEv]
      have hN : closedBall (0 : ℂ) 1 ∈ 𝓝 (e.symm x) :=
        mem_of_superset (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff, e.symm.norm_map, ← mem_ball_zero_iff])) ball_subset_closedBall
      unfold DGP.DiskRank at hRank2
      rw [mfderivWithin_of_mem_nhds hN] at hRank2
      have hComp := mfderiv_comp x ((hg₂Smooth _ hxC).contMDiffAt hN |>.mdifferentiableAt (by simp))
        ((DGP.iso_smooth e.symm).mdifferentiableAt (by simp))
      rw [hComp]
      exact hRank2.comp (by
        have hF : mfderiv 𝓘(ℝ, Disk 2) 𝓘(ℝ, ℂ) (e.symm : Disk 2 → ℂ) x = e.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
          (mfderiv_eq_fderiv (f := (e.symm : Disk 2 → ℂ))).trans e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
        rw [hF]; exact e.symm.injective)
  have hfInner : MapsTo f_full (closedBall (0 : Disk 2) r₃) (B ∩ interiorStratum U ∩ coreSide X mode) := fun z hz => by
    have hzB : z ∈ ball (0 : Disk 2) 1 := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr3lt)
    rw [hfEqIn z (ball_subset_closedBall hzB)]
    exact (hg₂Graph (e.symm z) (by rwa [mem_ball_zero_iff, e.symm.norm_map, ← mem_ball_zero_iff])).1.2
  have hSub (z : Disk 2) (hz : z ∈ closedBall (0 : Disk 2) 1) : f_full z ∈ B ∩ interiorStratum U := by
    by_cases h : r₃ < ‖z‖
    · rw [hfEqShell z h]; exact ⟨Q.band hz, Q.stratum hz⟩
    · exact (hfInner (mem_closedBall_zero_iff.mpr (le_of_not_gt h))).1
  have hDiff : coreDom .interior 2 \ attachArc .interior 2 = ball (0 : Disk 2) 1 := by
    ext x; simp only [coreDom, attachArc, mem_diff, mem_closedBall, mem_sphere, mem_ball, dist_zero_right]
    exact lt_iff_le_and_ne.symm
  let S' : HandleSiteR2 X N mode :=
    { k := 2
      one_le := by decide
      le_two := le_rfl
      placement := .interior
      core := f_full
      smooth := hfSmooth
      injOn := hfInj
      immersion := hfRank
      in_stratum := fun _ ⟨z, hz, he⟩ => he ▸ (hSub z hz).2
      attaching := fun _ ⟨z, hz, he⟩ => by
        rw [← he, hfEqShell z (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr3lt)]; exact Q.attaching hz
      side := by
        change f_full '' (coreDom .interior 2 \ attachArc .interior 2) ⊆ coreSide X mode
        rw [hDiff]; rintro _ ⟨z, hz, rfl⟩
        by_cases h : r₃ < ‖z‖
        · rw [hfEqShell z h]; exact Q.side hz
        · exact (hfInner (mem_closedBall_zero_iff.mpr (le_of_not_gt h))).2
      transverse := fun z hz => by
        have hz3 : r₃ < ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr3lt
        have hEv : N.ρ ∘ f_full =ᶠ[𝓝 z] N.ρ ∘ Q.seed := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz3] with w hw
          exact congrArg N.ρ (hfEqShell w hw)
        have hs := Q.collar_sign z hz
        cases mode <;> simp only [Transverse] at hs ⊢ <;> rwa [hEv.fderiv_eq]
      face_transverse := trivial }
  refine ⟨f_full, S', rfl, rfl, fun _ ⟨z, hz, he⟩ => he ▸ (hSub z hz).1, fun _ => rfl,
    fun q => hfEqShell q.val (by rw [mem_sphere_zero_iff_norm.mp q.property]; exact hr3lt),
    r₂, hr1.trans hr2, hr3.trans hr3lt, ?_, ?_⟩
  · intro z hzr2 hzle1
    by_cases hzlt1 : ‖z‖ < 1
    · rw [hfEqIn z (mem_closedBall_zero_iff.mpr hzle1)]
      rcases (hg₂Graph (e.symm z) (by rw [mem_ball_zero_iff, e.symm.norm_map]; exact hzlt1)).2 with hO | hB2
      · exact hO.2
      · exact (not_lt_of_ge hzr2 (by rw [← e.symm.norm_map z]; exact mem_ball_zero_iff.mp hB2.1)).elim
    · rw [hfEqShell z (hr3lt.trans_le (not_lt.mp hzlt1))]
      exact hShellOrad z (hr1.trans (hr2.trans (hr3.trans (hr3lt.trans_le (not_lt.mp hzlt1))))) hzle1
  · intro j z hzr2 y hy
    rw [hfEqIn z (mem_closedBall_zero_iff.mpr (hzr2.trans (hr3.trans hr3lt).le))]
    exact hg₂Other j (e.symm z) (mem_closedBall_zero_iff.mpr (by rw [e.symm.norm_map]; exact hzr2.trans (hr3.trans hr3lt).le))
      y hy (Or.inr (mem_closedBall_zero_iff.mpr (by rw [e.symm.norm_map]; exact hzr2)))

end Poincare4D.H1.Handle.I3W
