import B2SDiskReparam
import CompactImmersionStability
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false

open Set Metric Function Filter Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- Every open neighborhood of the unit circle contains a closed outer annulus
of positive width and positive inner radius. -/
private theorem exists_closed_annulus_subset {N : Set ℂ} (hN : IsOpen N)
    (hcircle : sphere (0 : ℂ) 1 ⊆ N) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ closedBall (0 : ℂ) 1 \ ball 0 r ⊆ N := by
  obtain ⟨δ, hδ, hmargin⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hN hcircle
  let r := max (1 / 2 : ℝ) (1 - δ / 2)
  have hr0 : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r, hr0, hr1, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hz.1
  have hzr : r ≤ ‖z‖ := le_of_not_gt (by
    simpa only [mem_ball, dist_zero_right] using hz.2)
  have hz0 : 0 < ‖z‖ := hr0.trans_le hzr
  let u : ℂ := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz0.le), inv_mul_cancel₀ hz0.ne']
  have hzscale : ‖z‖ • u = z := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
  have hsub : z - u = (‖z‖ - 1) • u := by
    rw [sub_smul, one_smul, hzscale]
  have hdist : dist z u = 1 - ‖z‖ := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hu, mul_one,
      abs_of_nonpos (sub_nonpos.mpr hz1)]
    ring
  have hnear : 1 - δ / 2 ≤ ‖z‖ := (le_max_right (1 / 2 : ℝ) _).trans hzr
  apply hmargin
  exact mem_thickening_iff.mpr
    ⟨u, mem_sphere_zero_iff_norm.mpr hu, by rw [hdist]; linarith⟩

/-- The inverse function theorem applies to the composition with a continuous
linear left inverse of the derivative. The original map is injective there too. -/
private theorem exists_open_injOn_of_euclidean_rank (g : ℂ → E4)
    (hg : ContDiff ℝ ∞ g) (z : ℂ) (himm : Injective (fderiv ℝ g z)) :
    ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ InjOn g O := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional himm
  let f : ℂ → ℂ := L ∘ g
  have hf : ContDiffAt ℝ ∞ f z := (L.contDiff.comp hg).contDiffAt
  have hlinear : L.comp (fderiv ℝ g z) = ContinuousLinearMap.id ℝ ℂ := by
    ext v
    exact hL v
  have hfd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) z := by
    change HasFDerivAt (L ∘ g) (ContinuousLinearMap.id ℝ ℂ) z
    rw [← hlinear]
    exact L.hasFDerivAt.comp z (hg.differentiable (by simp) z).hasFDerivAt
  let E := hf.toOpenPartialHomeomorph f hfd (by simp)
  refine ⟨E.source, E.open_source, hf.mem_toOpenPartialHomeomorph_source hfd (by simp), ?_⟩
  intro x hx y hy hxy
  apply E.injOn hx hy
  exact congrArg L hxy

/-- Cover the compact square of the circle by an open set of pairs on which
equal images force equality. The tube lemma then gives one injective neighborhood. -/
private theorem exists_open_injOn_of_circle (g : ℂ → E4) (hg : ContDiff ℝ ∞ g)
    (hinj : InjOn g (sphere (0 : ℂ) 1))
    (himm : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ g z)) :
    ∃ O : Set ℂ, IsOpen O ∧ sphere (0 : ℂ) 1 ⊆ O ∧ InjOn g O := by
  classical
  have hloc (z : Circle) : ∃ O : Set ℂ, IsOpen O ∧ z.val ∈ O ∧ InjOn g O :=
    exists_open_injOn_of_euclidean_rank g hg z.val (himm z.val z.property)
  choose V hV hzV hVin using hloc
  let Q : Set (ℂ × ℂ) :=
    {p | g p.1 ≠ g p.2} ∪ ⋃ z : Circle, V z ×ˢ V z
  have hsep : IsOpen {p : ℂ × ℂ | g p.1 ≠ g p.2} :=
    (isClosed_eq (hg.continuous.comp continuous_fst)
      (hg.continuous.comp continuous_snd)).isOpen_compl
  have hQ : IsOpen Q := hsep.union (isOpen_iUnion fun z => (hV z).prod (hV z))
  have hcover : sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ⊆ Q := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases he : g x = g y
    · have hxy : x = y := hinj hx hy he
      subst y
      let z : Circle := ⟨x, hx⟩
      exact Or.inr (mem_iUnion.mpr ⟨z, hzV z, hzV z⟩)
    · exact Or.inl he
  have hc := isCompact_sphere (0 : ℂ) 1
  obtain ⟨P, R, hP, hR, hSP, hSR, hPR⟩ := generalized_tube_lemma hc hc hQ hcover
  refine ⟨P ∩ R, hP.inter hR, fun z hz => ⟨hSP hz, hSR hz⟩, ?_⟩
  intro x hx y hy he
  rcases hPR (show (x, y) ∈ P ×ˢ R from ⟨hx.1, hy.2⟩) with hne | hloc
  · exact (hne he).elim
  · obtain ⟨z, hz⟩ := mem_iUnion.mp hloc
    exact hVin z hz.1 hz.2 he

/-- Repair the given obstacle-free disk relative to a neighborhood of its
original boundary. The output annulus is injective for the very same repaired map. -/
theorem exists_euclidean_rank_disk_with_protected_annulus
    (D : DiskInput E4) (F : ℂ → E4)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F)
    (hboundary : ∀ z : Circle, F z.val = D.F z.val)
    (himage : F '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A)
    (N : Set ℂ) (hN : IsOpen N) (hSN : sphere (0 : ℂ) 1 ⊆ N)
    (hRank : ∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z)) :
    ∃ (g : ℂ → E4) (W : Set ℂ) (r : ℝ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      g '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) ∧
      IsOpen W ∧ sphere (0 : ℂ) 1 ⊆ W ∧
      (∀ z ∈ W, g =ᶠ[𝓝 z] F) ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧
      0 < r ∧ r < 1 ∧
      IsCompact (closedBall (0 : ℂ) 1 \ ball 0 r) ∧
      closedBall (0 : ℂ) 1 \ ball 0 r ⊆ W ∧
      InjOn g (closedBall (0 : ℂ) 1 \ ball 0 r) := by
  obtain ⟨s, _hs0, hs1, hshell⟩ := exists_closed_annulus_subset hN hSN
  let S := closedBall (0 : ℂ) 1
  let K := closedBall (0 : ℂ) s
  let A := S \ ball (0 : ℂ) s
  let U := ball (0 : ℂ) ((s + 1) / 2)
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hAc : IsCompact A := hSc.inter_right isOpen_ball.isClosed_compl
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hUInt : U ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by linarith)
  have hUnion : K ∪ A = S := by
    apply Subset.antisymm
    · exact union_subset (closedBall_subset_closedBall hs1.le) sdiff_subset
    · intro z hz
      by_cases hzK : z ∈ K
      · exact Or.inl hzK
      · exact Or.inr ⟨hz, fun h => hzK (ball_subset_closedBall h)⟩
  have hA (z : ℂ) (hz : z ∈ A) : Injective (fderiv ℝ F z) := by
    have hi := hRank z (hshell hz)
    rw [mfderiv_eq_fderiv] at hi
    exact hi
  have hopen : IsOpen (D.V \ D.A) := D.open_V.sdiff D.closed
  obtain ⟨δ, hδ, hδV⟩ :=
    (hSc.image hF.continuous).exists_thickening_subset_open hopen himage
  obtain ⟨g, hg, hgrank, hclose, C, hC, hCU, hfixed⟩ :=
    ManifoldRelativeImmersion.euclidean_repair_preserving_compact F hF.contDiff
      hKc hAc isOpen_ball hKU hA hδ
  have hgimage : g '' S ⊆ D.V \ D.A := by
    rintro _ ⟨z, hz, rfl⟩
    apply hδV
    exact mem_thickening_iff.mpr
      ⟨F z, mem_image_of_mem F hz, by rw [dist_eq_norm]; exact hclose z⟩
  rw [hUnion] at hgrank
  let W := Cᶜ
  have hW : IsOpen W := hC.isClosed.isOpen_compl
  have hSW : sphere (0 : ℂ) 1 ⊆ W := by
    intro z hz hzC
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hz).ge)
      (by simpa only [mem_ball, dist_zero_right] using hUInt (hCU hzC))
  have hboundaryG (z : Circle) : g z.val = D.F z.val :=
    ((hfixed z.val (hSW z.property)).self_of_nhds).trans (hboundary z)
  have hinjSphere : InjOn g (sphere (0 : ℂ) 1) := by
    intro x hx y hy hxy
    have he : D.F x = D.F y :=
      (hboundaryG ⟨x, hx⟩).symm.trans (hxy.trans (hboundaryG ⟨y, hy⟩))
    exact congrArg Subtype.val
      (D.boundary_embedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  obtain ⟨O, hO, hSO, hOinj⟩ := exists_open_injOn_of_circle g hg hinjSphere
    (fun z hz => hgrank z (sphere_subset_closedBall hz))
  obtain ⟨r, hr0, hr1, hr⟩ :=
    exists_closed_annulus_subset (hO.inter hW) (fun z hz => ⟨hSO hz, hSW hz⟩)
  refine ⟨g, W, r, hg.contMDiff, hgimage, ?_, hW, hSW, hfixed, hboundaryG,
    hr0, hr1, hSc.inter_right isOpen_ball.isClosed_compl, hr.trans inter_subset_right,
    hOinj.mono (hr.trans inter_subset_left)⟩
  intro z hz
  rw [mfderiv_eq_fderiv]
  exact hgrank z hz

end Poincare4D.B2S
