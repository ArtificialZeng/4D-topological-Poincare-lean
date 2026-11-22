import E1ARank

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology
open DifferentialGeometry.Manifold.RegularLevel

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- One signed neat inequality is transverse to the physical boundary
where that boundary is present. The resulting chart uses the original
subtype topology and exactly the two distinguished coordinates. -/
theorem e1a_active_chart {S C T : Set (W U)} (x : S) (N : H1.NeatFrontier U T)
    (hx : N.ρ x.val = N.c) (sgn : ℝ ≃L[ℝ] ℝ)
    (hcut : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ 0 ≤ sgn (N.ρ y - N.c))
    (hcorner : x.val ∈ C ↔ x.val ∈ cylinderBoundary U) :
    Nonempty (ShellLocalChart C x) := by
  let e := extChartAt nativeModel x.val
  let z : ShellE := e x.val
  let f : ShellE → ℝ := fun u => N.ρ (e.symm u) - N.c
  obtain ⟨V,hzV,hV⟩ := e1a_open_before_extChart hcut
  have ht : (V : Set ShellE) ∩ range nativeModel ⊆ e.target := fun u hu => (hV u hu).1
  have hzE : z ∈ range nativeModel :=
    extChartAt_target_subset_range x.val (e.map_source (mem_extChartAt_source x.val))
  have hcont : ContDiffOn ℝ ∞ f ((V : Set ShellE) ∩ range nativeModel) := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact ((N.smooth.sub contMDiff_const).comp_contMDiffOn (contMDiffOn_extChartAt_symm x.val)).mono ht
  have hfz : f z = 0 := by
    change N.ρ (e.symm (e x.val)) - N.c = 0
    rw [e.left_inv (mem_extChartAt_source x.val), hx, sub_self]
  by_cases hb : x.val ∈ cylinderBoundary U
  · have hz₀ : z.2 0 = 0 := (e1a_mem_boundary_iff_normal_zero x.val).1 hb
    obtain ⟨A,hA,hzA,hAV,g,hg,hgf⟩ := e1a_extend_native V.isOpen hzV hz₀ hcont
    have hr : Surjective (fderiv ℝ (fun u => (g u,shellNormal u)) z) := by
      rcases hb with ⟨p,hp⟩ | ⟨q,hq⟩
      · have hx' : N.ρ (bottom (U : Set P) p) = N.c := hp.symm ▸ hx
        have hzA' : extChartAt nativeModel (bottom (U : Set P) p) (bottom (U : Set P) p) ∈ A := by
          rwa [hp]
        have hef : ∀ u ∈ A ∩ range nativeModel,
            g u = N.ρ ((extChartAt nativeModel (bottom (U : Set P) p)).symm u) - N.c := by
          intro u hu
          have hf := hgf hu
          change g u = N.ρ ((extChartAt nativeModel x.val).symm u) - N.c at hf
          simpa only [hp] using hf
        simpa only [hp] using e1a_boundary_derivative _ e1a_bottom_smooth
          (fun p => Or.inl (mem_range_self p)) p (N.bottom_regular p hx') hA hzA' hg hef
      · have hx' : N.ρ (top (U : Set P) q) = N.c := hq.symm ▸ hx
        have hzA' : extChartAt nativeModel (top (U : Set P) q) (top (U : Set P) q) ∈ A := by
          rwa [hq]
        have hef : ∀ u ∈ A ∩ range nativeModel,
            g u = N.ρ ((extChartAt nativeModel (top (U : Set P) q)).symm u) - N.c := by
          intro u hu
          have hf := hgf hu
          change g u = N.ρ ((extChartAt nativeModel x.val).symm u) - N.c at hf
          simpa only [hq] using hf
        simpa only [hq] using e1a_boundary_derivative _ e1a_top_smooth
          (fun q => Or.inr (mem_range_self q)) q (N.top_regular q hx') hA hzA' hg hef
    obtain ⟨Φ,hzΦ,hΦA,hΦ⟩ := e1a_pair_coordinates hA hzA hg hr sgn
    refine ⟨shellLocalChartOfNative x Φ hzΦ (fun u hu => ht ⟨hAV (hΦA hu.1),hu.2⟩) ?_ ?_ ?_⟩
    · intro u hu
      rw [(hΦ u hu).2,mem_native_range]
    · intro u hu
      rw [(hΦ u hu.1).1, hgf ⟨hΦA hu.1,hu.2⟩]
      exact (hV u ⟨hAV (hΦA hu.1),hu.2⟩).2
    · change ((Φ z).1 0 = 0 ∧ (Φ z).2 0 = 0) ↔ _
      rw [(hΦ z hzΦ).1,(hΦ z hzΦ).2,hz₀,hgf ⟨hzA,hzE⟩,hfz,map_zero]
      exact iff_of_true ⟨rfl,rfl⟩ (hcorner.2 hb)
  · have hz₀ : 0 < z.2 0 :=
      lt_of_le_of_ne ((mem_native_range _).1 hzE)
        (Ne.symm (fun h => hb ((e1a_mem_boundary_iff_normal_zero x.val).2 h)))
    let A : Set ShellE := (V : Set ShellE) ∩ {u | 0 < u.2 0}
    have hA : IsOpen A := V.isOpen.inter (isOpen_lt continuous_const shellNormal.continuous)
    have hzA : z ∈ A := ⟨hzV,hz₀⟩
    have hsub : A ⊆ (V : Set ShellE) ∩ range nativeModel :=
      fun _ hu => ⟨hu.1,(mem_native_range _).2 hu.2.le⟩
    have hf := hcont.mono hsub
    have hr := e1a_interior_derivative x.val (N.regular _ hx) hA hzA (hsub.trans ht) hf
    obtain ⟨Φ,hzΦ,hΦA,hΦ⟩ := e1a_scalar_coordinates hA hzA hf hr sgn
    refine ⟨shellLocalChartOfNative x Φ hzΦ (fun u hu => ht (hsub (hΦA hu.1))) ?_ ?_ ?_⟩
    · intro u hu
      exact iff_of_true (hsub (hΦA hu)).2 (hΦ u hu).2.le
    · intro u hu
      rw [(hΦ u hu.1).1]
      exact (hV u (hsub (hΦA hu.1))).2
    · exact iff_of_false (fun h => (hΦ z hzΦ).2.ne' h.2) (fun h => hb (hcorner.1 h))

end Poincare4D.H2F
