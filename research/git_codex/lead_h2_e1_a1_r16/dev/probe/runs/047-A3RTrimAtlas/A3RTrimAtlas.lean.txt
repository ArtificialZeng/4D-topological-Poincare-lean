import A3RNativeTrim

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def extendedPhysicalDepth (z : ShellE) : ℝ := shellNormal z * (1-shellNormal z)

theorem physicalDepth_chart (x y : W U) :
    extendedPhysicalDepth (extChartAt nativeModel x y) = physicalDepth y := by
  have hchart : (extChartAt nativeModel x y).2 =
      extChartAt (𝓡∂ 1) x.val.2 y.val.2 := by
    change (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) x.val y.val).2 = _
    rw [extChartAt_prod]
    rfl
  unfold extendedPhysicalDepth physicalDepth
  rw [shellNormal_apply,hchart,extChartAt]
  by_cases hx : (x.val.2 : ℝ) < 1
  · rw [Icc_chartedSpaceChartAt_of_le_top hx]
    change ((y.val.2 : ℝ) - 0) * (1 - ((y.val.2 : ℝ) - 0)) = _
    ring
  · rw [Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt hx)]
    change (1 - (y.val.2 : ℝ)) * (1 - (1 - (y.val.2 : ℝ))) = _
    ring

theorem exists_trim_ambient_function (x : W U) {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f) :
    ∃ A : Set ShellE, IsOpen A ∧ extChartAt nativeModel x x ∈ A ∧
      (A ∩ range nativeModel ⊆ (extChartAt nativeModel x).target) ∧
      ∃ F : ShellE → ℝ, ContDiffOn ℝ ∞ F A ∧
        ∀ u ∈ A ∩ range nativeModel, F u = f ((extChartAt nativeModel x).symm u) := by
  let e := extChartAt nativeModel x
  let z := e x
  obtain ⟨V,hz,hV⟩ := e1a_open_before_extChart (x := x) (D := univ) Filter.univ_mem
  have hsrc : (V : Set ShellE) ∩ range nativeModel ⊆ e.target := fun u hu => (hV u hu).1
  have hdiff : ContDiffOn ℝ ∞ (f ∘ e.symm) ((V : Set ShellE) ∩ range nativeModel) :=
    contMDiffOn_iff_contDiffOn.mp ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).mono hsrc)
  have hzn : z ∈ range nativeModel := extChartAt_target_subset_range x (e.map_source (mem_extChartAt_source x))
  by_cases hzero : z.2 0 = 0
  · obtain ⟨A,hA,hAz,hAV,g,hg,heq⟩ := e1a_extend_native V.isOpen hz hzero hdiff
    exact ⟨A,hA,hAz,fun u hu => hsrc ⟨hAV hu.1,hu.2⟩,g,hg,fun u hu => heq hu⟩
  · let A : Set ShellE := (V : Set ShellE) ∩ {u | 0 < shellNormal u}
    have hA : IsOpen A := V.isOpen.inter (isOpen_lt continuous_const shellNormal.continuous)
    have hzA : z ∈ A := ⟨hz,lt_of_le_of_ne ((mem_native_range _).1 hzn) (fun h => hzero h.symm)⟩
    have hAV : A ⊆ (V : Set ShellE) ∩ range nativeModel :=
      fun u hu => ⟨hu.1,(mem_native_range _).2 hu.2.le⟩
    exact ⟨A,hA,hzA,fun u hu => hsrc (hAV hu.1),f ∘ e.symm,hdiff.mono hAV,fun _ _ => rfl⟩

theorem rounded_shell_chart {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ x, chamfer ε (f x,physicalDepth x) = 0 →
      ¬ Morse.IsCriticalPointAt nativeModel (fun y => chamfer ε (f y,physicalDepth y)) x)
    (x : chamferCarrier ε f physicalDepth) :
    Nonempty (ShellLocalChart (∅ : Set (W U)) x) := by
  let S := chamferCarrier ε f physicalDepth
  let g : W U → ℝ := fun y => chamfer ε (f y,physicalDepth y)
  have hgc : Continuous g := (chamfer_smooth hε).continuous.comp
    (hf.continuous.prodMk physicalDepth_smooth.continuous)
  by_cases hx : g x.val = 0
  · let e := extChartAt nativeModel x.val
    obtain ⟨A,hA,hzA,hsrc,F,hF,hread⟩ := exists_trim_ambient_function x.val hf
    let G : ShellE → ℝ := fun u => chamfer ε (F u,extendedPhysicalDepth u)
    have hd : ContDiff ℝ ∞ extendedPhysicalDepth :=
      shellNormal.contDiff.mul (contDiff_const.sub shellNormal.contDiff)
    have hG : ContDiffOn ℝ ∞ G A := (chamfer_smooth hε).comp_contDiffOn (hF.prodMk hd.contDiffOn)
    have hGread (u : ShellE) (hu : u ∈ A ∩ range nativeModel) : G u = g (e.symm u) := by
      have hh : extendedPhysicalDepth u = physicalDepth (e.symm u) := by
        have hh := physicalDepth_chart x.val (e.symm u)
        change extendedPhysicalDepth (e (e.symm u)) = _ at hh
        rwa [e.right_inv (hsrc hu)] at hh
      change chamfer ε (F u,extendedPhysicalDepth u) = _
      rw [hread u hu,hh]
    have hGneg (u : ShellE) (hu : u ∉ range nativeModel) : G u < 0 := by
      have hz : shellNormal u < 0 := lt_of_not_ge (fun h => hu ((mem_native_range u).2 h))
      exact (chamfer_le_depths ε (F u,extendedPhysicalDepth u)).2.trans_lt
        (mul_neg_of_neg_of_pos hz (by linarith : 0 < 1 - shellNormal u))
    have hr := trim_extension_rank x.val (hreg _ hx) hA hzA hG
      (fun u hu => hGread u ⟨hu.1,extChartAt_target_subset_range x.val hu.2⟩)
    let idR := ContinuousLinearEquiv.refl ℝ ℝ
    obtain ⟨Φ,hxΦ,hΦA,hΦ⟩ := e1a_scalar_coordinates hA hzA hG hr idR
    refine ⟨chartOfTrimmedNative x Φ hxΦ (fun u hu => hsrc ⟨hΦA hu.1,hu.2⟩) ?_
      (hΦ _ hxΦ).2⟩
    intro u hu
    rw [mem_triad_range, (hΦ u hu).1]
    change (u ∈ range nativeModel ∧ 0 ≤ g (e.symm u)) ↔ 0 ≤ G u ∧ 0 ≤ (Φ u).2 0
    rw [and_iff_left (hΦ u hu).2.le]
    constructor
    · rintro ⟨hU,hg⟩
      rwa [hGread u ⟨hΦA hu,hU⟩]
    · intro hg
      have hU : u ∈ range nativeModel := by
        by_contra hU
        exact (not_lt_of_ge hg) (hGneg u hU)
      exact ⟨hU,(hGread u ⟨hΦA hu,hU⟩) ▸ hg⟩
  · have hx' : 0 < g x.val := lt_of_le_of_ne x.property (fun h => hx h.symm)
    apply e1a_uncut_chart x _ (notMem_empty _)
    apply mem_interior_iff_mem_nhds.mpr
    have he : {y | 0 < g y} ∈ 𝓝 x.val := (isOpen_lt continuous_const hgc).mem_nhds hx'
    exact mem_of_superset he (fun y hy => (show 0 < g y from hy).le)

/-- The same global round carrier admits a smooth atlas with zero corners.
Its ambient interior, support control and regular defining level come
from the single compact-width choice in `round_raw_shell`. -/
theorem round_raw_shell_with_atlas (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    (G : Set (W U)) (hG : IsOpen G) (hsubset : rawRidge O n m ⊆ G) :
    ∃ ε > (0 : ℝ),
      Nonempty (UnroundedShell (rawChamferCarrier O n m ε) (∅ : Set (W U))) ∧
      rawChamferCarrier O n m ε ⊆ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ∧
      (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) \ G ⊆ rawChamferCarrier O n m ε ∧
      Disjoint (rawRidge O n m) (rawChamferCarrier O n m ε) ∧
      ContMDiff nativeModel 𝓘(ℝ) ∞ (rawChamfer O n m ε) ∧
      (∀ x, rawChamfer O n m ε x = 0 → ¬ Morse.IsCriticalPointAt nativeModel (rawChamfer O n m ε) x) := by
  obtain ⟨ε,hε,hc,hn,hsub,hout,hD,hg,hr,_⟩ := round_raw_shell O hnm G hG hsubset
  let D (x : rawChamferCarrier O n m ε) : ShellLocalChart (∅ : Set (W U)) x :=
    Classical.choice (rounded_shell_chart (a3ShellDepth_smooth O n m) hε hr x)
  exact ⟨ε,hε,⟨unroundedShellOfCharts D hc hn⟩,hsub,hout,hD,hg,hr⟩

end Poincare4D.H2F
