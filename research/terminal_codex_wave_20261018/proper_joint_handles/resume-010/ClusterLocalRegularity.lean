import NativeComparisonFamily

noncomputable section
set_option autoImplicit false
open Set Filter Manifold Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment

/- The inside-region branch of the actual reference regularity proof is
independent of any global one-point isolation. Extracted here to consume the
simultaneous disjoint chart modifications; the original native model is kept. -/
theorem model_comparison_regular_inside {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' ε₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) (hδR : 40 * δ < R₁ ^ 2 - R₀ ^ 2)
    (hε₀le : 2 * ε₀ < min (min ε (r ^ 2 / 2)) ((r ^ 2 - δ) / 2))
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) {x : M}
    (hb : x ∈ data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁})
    (hx : |morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x| ≤ 2 * ε₀) :
    ¬ IsCriticalPointAt I (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x := by
  rcases hb with ⟨y, hy, hxy⟩
  have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))
  have hsymm : data.χ.symm x = y := by
    rw [← hxy]
    exact data.χ.left_inv hsrc
  have hyR : CellAttachment.morseNorm (m + 1) y < data.smoothRadius :=
    lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R'
  have hyRball : y ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (CellAttachment.morseNorm_piNorm_le y) hyR
  have hyRs : CellAttachment.morseNorm (m + 1) y < data.R :=
    lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R
  have hsrc' : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyRs)
  have hmodelVal : |CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s y| ≤ 2 * ε₀ := by
    have heq : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x =
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s y := by
      have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data x =
          CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y := by
        rw [morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data ⟨y, hy, hxy⟩]
        rw [← hsymm]
      have h2 : f x = CellAttachment.morseNormalForm hk c y := by
        rw [← hxy]
        exact data.normalForm_on y (le_of_lt hyRs)
      dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
      rw [h1, h2]
    simpa [heq] using hx
  have hFder : fderiv ℝ (fun z : MorseModel (m + 1) =>
      CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y ≠ 0 :=
    CellAttachment.modelSublevelFamily_notCritical_of_strip hk c ε r δ R₀ R₁ ε₀
      hε hδ hδr hR hR0 hbig hδR hε₀le s hs y hmodelVal
  have hχmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ y :=
    (data.contMDiffOn y hyRball).contMDiffAt (Metric.isOpen_ball.mem_nhds hyRball)
  have hχsmd : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      data.χ.symm x := by
    have hxball : x ∈ data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) := by
      exact ⟨y, ⟨hsrc', hyRball⟩, hxy⟩
    have hopen : IsOpen (data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius)) := by
      exact data.χ.isOpen_image_of_subset_source (data.χ.open_source.inter Metric.isOpen_ball)
        Set.inter_subset_left
    have hsub : data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) ⊆
        data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
      intro z hz
      rcases hz with ⟨w, hw, hzw⟩
      exact ⟨w, hw.2, hzw⟩
    exact (data.symm_contMDiffOn.mono hsub x hxball).contMDiffAt (hopen.mem_nhds hxball)
  have hsmd : ContMDiffAt I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : M => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x := by
    have hmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : MorseModel (m + 1) => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y := by
      have hc1 : ContDiffAt ℝ (⊤ : ℕ∞)
          (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) y :=
        (CellAttachment.contDiff_modelRoundedFunction hk c ε r δ R₀ R₁).contDiffAt
      have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MorseModel (m + 1) => morseNormalForm hk c z) y :=
        (contDiff_morseNormalForm hk c).contDiffAt
      have hc3 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z : MorseModel (m + 1) =>
            (1 - s) * (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ z - c) +
              s * (morseNormalForm hk c z - c - ε)) y := by
        exact ((hc1.sub contDiffAt_const).const_smul (1 - s)).add
          ((hc2.sub contDiffAt_const).sub contDiffAt_const |>.const_smul s)
      have hEq : (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) =
          fun z : MorseModel (m + 1) =>
            (1 - s) * (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ z - c) +
              s * (morseNormalForm hk c z - c - ε) := by
        funext z
        rfl
      exact (hEq ▸ hc3).contMDiffAt
    exact ContMDiffAt.comp_of_eq hmd hχsmd hsymm
  intro hcrit
  change mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
    morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x = 0 at hcrit
  have hloc : Filter.Eventually (fun z : M =>
      morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z =
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) (nhds x) := by
    have hcontNorm : Continuous (fun w : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) w) := by
      dsimp [CellAttachment.morseNorm]
      exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
    have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w < R₁'}) := by
      exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) (by
        intro w hw
        exact data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R)))
    have hmem : x ∈ data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w < R₁'} := by
      exact ⟨y, lt_of_le_of_lt hy hR₁₂, hxy⟩
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro z hz
    rcases hz with ⟨w, hw, hzw⟩
    have hsrcw : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R))
    have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data z =
        CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm z) := by
      exact morseRoundedFunction_eq_model_of_mem_openBall hk c ε r δ R₀ R₁ R₁' data hR hR0 hR₁₂ hR₁₂R
        ⟨w, hw, hzw⟩
    have h2 : f z = CellAttachment.morseNormalForm hk c w := by
      rw [← hzw]
      exact data.normalForm_on w (le_of_lt (lt_of_lt_of_le hw hR₁₂R))
    dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
    rw [h1]
    rw [h2]
    congr 1
    rw [← hzw]
    rw [data.χ.left_inv hsrcw]
  have hcrit' : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
      CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x = 0 := by
    have hge0 : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
        morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x =
        mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x :=
      Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x)
        (f₁ := fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z)
        (f := fun z : M => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) hloc
    rw [hge0] at hcrit
    exact hcrit
  have hmdχ : MDifferentiableAt 𝓘(ℝ, MorseModel (m + 1)) I data.χ y :=
    hχmd.mdifferentiableAt (by simp)
  have hmdcomp : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
      CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x =
      (fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
        (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) := by
    have hm := mfderiv_comp (x := x) (f := data.χ.symm)
      (g := fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z)
      (hf := hχsmd.mdifferentiableAt (by simp))
      (hg := by
        simpa [hsymm] using (CellAttachment.differentiableAt_modelSublevelFamily hk c ε r δ R₀ R₁ s y).mdifferentiableAt)
    change mfderiv I 𝓘(ℝ, ℝ)
        ((fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) ∘ data.χ.symm) x = _
    rw [hm, hsymm, mfderiv_eq_fderiv]
    rfl
  have hzero : (fderiv ℝ (fun z : MorseModel (m + 1) =>
      CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
        (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) = 0 := by
    rw [← hmdcomp]
    exact hcrit'
  have hleft : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
      (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
    have hcomp2 := mfderiv_comp (x := y) (f := data.χ)
      (g := fun z : M => data.χ.symm z)
      (hf := hmdχ)
      (hg := by
        have hsmd' : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            data.χ.symm (data.χ y) := by
          simpa [hxy] using hχsmd
        exact hsmd'.mdifferentiableAt (by simp))
    have hid0 : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
        (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
        mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1)) (fun z : MorseModel (m + 1) => z) y :=
      Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, MorseModel (m + 1))) (I' := 𝓘(ℝ, MorseModel (m + 1)))
        (x := y) (f₁ := fun z : MorseModel (m + 1) => data.χ.symm (data.χ z))
        (f := fun z : MorseModel (m + 1) => z) (by
          have hcontNorm : Continuous (fun z : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) z) := by
            dsimp [CellAttachment.morseNorm]
            exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
          have hnh : {z : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) z < data.R} ∈ nhds y :=
            (isOpen_lt hcontNorm continuous_const).mem_nhds hyRs
          refine Filter.mem_of_superset hnh ?_
          intro z hz
          exact data.χ.left_inv (data.closedBall_subset_source z (le_of_lt hz)))
    have hid' : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
        (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
        ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
      rw [hid0]
      exact mfderiv_id
    have hcomp' : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm (data.χ y)).comp
        (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
        ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := hcomp2.symm.trans hid'
    rw [hxy] at hcomp'
    exact hcomp'
  have hcontr : fderiv ℝ (fun z : MorseModel (m + 1) =>
      CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y = 0 := by
    have hreassoc : ((fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
          (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
        (fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          ((mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
            (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y)) := by
      ext v
      rfl
    have hfinal : (fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
        (ContinuousLinearMap.id ℝ (MorseModel (m + 1))) = 0 := by
      have hrew : ((fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
            (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
            (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = 0 := by
          rw [hzero]
          exact ContinuousLinearMap.zero_comp _
      rw [hreassoc, hleft] at hrew
      exact hrew
    ext v
    have hv := congrArg (fun L : (MorseModel (m + 1) →L[ℝ] ℝ) => L v) hfinal
    simpa using hv
  exact hFder hcontr

theorem comparison_regular_inside_region
    {m k : ℕ} {hk : k≤m+1} {c a : ℝ} {H X : Type}
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
    {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {g : X→ℝ}
    (D : MorseChart (m+1) k hk c I g) (q : RoundingData D a)
    {s : ℝ} (hs : s∈Icc 0 1) {x : X} (hx : x∈roundingRegion D q)
    (hstrip : |comparisonFamily D q s x|≤2*q.τ) :
    ¬IsCriticalPointAt I (comparisonFamily D q s) x :=
  model_comparison_regular_inside hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ q.τ D
    q.ε_pos q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg q.big q.transition q.thin
    q.R₁_R₂ q.R₂_le q.R₂_smooth s hs hx hstrip

end Poincare4D.NativeFiniteCluster
