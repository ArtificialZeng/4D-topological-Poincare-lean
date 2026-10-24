import OpenHomotopyComposition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open CoreReembedding.WhitneyGeneralPosition CoreReembedding.RelativeWhitneyFilling
open ManifoldRelativeImmersion ManifoldRelativeCompletion ManifoldRelativeCompletion.FiniteRangeControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A genuine smoothing step with a DERIVED finite common margin. Every
future compact open-target constraint is preserved; no success is an input. -/
theorem smooth_patch_controlled {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (hδ : Continuous δ)
    {V U B K S : Set ℂ} (hV : IsOpen V) (hU : IsOpen U) (hB : IsCompact B) (hK : IsCompact K)
    (hKU : K⊆U) (hUB : U⊆B) (hBV : B⊆V) (hchart : MapsTo δ V e.source)
    (A : ι→Set ℂ) (O : ι→Set X) (hA : ∀ i, IsCompact (A i)) (hO : ∀ i, IsOpen (O i))
    (hAO : ∀ i, MapsTo δ (A i) (O i)) (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, (∀ z∈K, ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ i, MapsTo d (A i) (O i)) ∧ (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧
      ControlledReplacement δ d U A O := by
  obtain ⟨θ,hθ,_,hθV,_,hone⟩ := exists_interior_cutoff hB hV hBV
  let c := coordinateExtension e δ θ
  have hc := coordinateExtension_continuous e δ hδ θ hθ.continuous hθV hchart
  obtain ⟨ε,hε,hcontrol⟩ := chartPath_preserves_finite_constraints e δ hδ B hB
    (hchart.mono hBV Subset.rfl) A O hA hO hAO
  obtain ⟨a,ha,hasmall,_⟩ := hc.exists_contDiff_approx (⊤:ℕ∞)
    (continuous_const : Continuous (fun _ : ℂ=>ε)) (fun _=>hε)
  have hsmall : ∀ z, ‖a z-c z‖<ε := by
    intro z
    simpa only [dist_eq_norm] using hasmall z
  obtain ⟨ρ,hρ,hρc,hρU,hρ01,hρone⟩ := exists_interior_cutoff hK hU hKU
  let g : ℂ→Ambient := fun z=>c z+ρ z • (a z-c z)
  have hg : Continuous g := hc.add (hρ.continuous.smul (ha.continuous.sub hc))
  have hgsmall : ∀ z, ‖g z-c z‖<ε := by
    intro z
    change ‖c z+ρ z • (a z-c z)-c z‖<ε
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hρ01 z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ01 z).2).trans_lt (hsmall z)
  have hfixed : ∀ z, z∉tsupport ρ → g=ᶠ[𝓝 z] c := by
    intro z hz
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with y hy
    change c y+ρ y • (a y-c y)=c y
    simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul,add_zero]
  have heq : EqOn c (e ∘ δ) U := fun z hz=>
    (coordinateExtension_chart_germ e δ θ (hone z (hUB hz))).self_of_nhds
  obtain ⟨hpath,hfuturePath,hfuture⟩ := hcontrol c g U hU hUB heq (fun z _=>hgsmall z)
  have hrange : MapsTo g U e.target := by
    intro z hz
    simpa [coordinateSegment] using hpath 1 z hz
  have hchartU : MapsTo δ U e.source := hchart.mono (hUB.trans hBV) Subset.rfl
  have hgK : ∀ z∈K, g=ᶠ[𝓝 z] a := by
    intro z hz
    filter_upwards [hρone z hz] with y hy
    change c y+ρ y • (a y-c y)=a y
    simp only [hy,one_smul,add_sub_cancel]
  have hsmooth : ∀ z, (z∈K ∨ ContMDiffAt IPlane JFour ∞ δ z) →
      ContMDiffAt IPlane JFour ∞ (chartPaste e δ g U) z := by
    intro z hz
    by_cases hzU : z∈U
    · have hgAt : ContDiffAt ℝ ∞ g z := by
        rcases hz with hzK|hzold
        · exact ha.contDiffAt.congr_of_eventuallyEq (hgK z hzK)
        · have hcAt : ContDiffAt ℝ ∞ c z := coordinateExtension_smooth_at e δ θ hθ hθV hchart (fun _=>hzold)
          exact hcAt.add (hρ.contDiffAt.smul (ha.contDiffAt.sub hcAt))
      exact ((e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (hrange hzU))).comp z
        hgAt.contMDiffAt).congr_of_eventuallyEq (chartPaste_inside_germ e δ g hU hzU)
    · have hold := hz.resolve_left (fun hzK=>hzU (hKU hzK))
      exact hold.congr_of_eventuallyEq (chartPaste_fixed_germ e δ c g hchartU heq
        (hfixed z (fun hzC=>hzU (hρU hzC))))
  exact ⟨chartPaste e δ g U,fun z hz=>hsmooth z (Or.inl hz),fun z hz=>hsmooth z (Or.inr hz),
    hfuture,chartPaste_interior e δ g hrange hinterior,
    chartPaste_controlled e δ hδ c g hc hg hU hρc.isCompact hρU hchartU heq hpath hfixed A O hfuturePath⟩

/-- The same finite common margin combined with the actual OLD compact-A
C1 stability theorem. Both old immersion and future chart domains survive. -/
theorem immerse_patch_controlled {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ)
    {V U B K A S : Set ℂ} (hV : IsOpen V) (hU : IsOpen U) (hB : IsCompact B)
    (hK : IsCompact K) (hA : IsCompact A) (hKU : K⊆U) (hUB : U⊆B) (hBV : B⊆V)
    (hchart : MapsTo δ V e.source) (himmA : ∀ z∈A, Injective (mfderiv IPlane JFour δ z))
    (T : ι→Set ℂ) (O : ι→Set X) (hT : ∀ i, IsCompact (T i)) (hO : ∀ i, IsOpen (O i))
    (hTO : ∀ i, MapsTo δ (T i) (O i)) (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈K∪A, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ i, MapsTo d (T i) (O i)) ∧ (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧
      ControlledReplacement δ d U T O := by
  obtain ⟨θ,hθ,_,hθV,_,hone⟩ := exists_interior_cutoff hB hV hBV
  let c := coordinateExtension e δ θ
  have hc := coordinateExtension_continuous e δ hδ.continuous θ hθ.continuous hθV hchart
  have hcs := coordinateExtension_smooth e δ θ hθ hθV hchart (fun z _=>hδ z)
  obtain ⟨ε,hε,hcontrol⟩ := chartPath_preserves_finite_constraints e δ hδ.continuous B hB
    (hchart.mono hBV Subset.rfl) T O hT hO hTO
  have himmAB : ∀ z∈A∩B, Injective (fderiv ℝ c z) := by
    intro z hz
    rw [(coordinateExtension_chart_germ e δ θ (hone z hz.2)).fderiv_eq]
    exact chart_injective_derivative e δ (hchart (hBV hz.2)) (himmA z hz.1)
  obtain ⟨g,hg,himm,hsmall,C,hC,hCU,hfixed⟩ := euclidean_repair_preserving_compact c hcs hK
    (hA.inter_right hB.isClosed) hU hKU himmAB hε
  have heq : EqOn c (e ∘ δ) U := fun z hz=>
    (coordinateExtension_chart_germ e δ θ (hone z (hUB hz))).self_of_nhds
  obtain ⟨hpath,hfuturePath,hfuture⟩ := hcontrol c g U hU hUB heq (fun z _=>hsmall z)
  have hrange : MapsTo g U e.target := by
    intro z hz
    simpa [coordinateSegment] using hpath 1 z hz
  have hchartU : MapsTo δ U e.source := hchart.mono (hUB.trans hBV) Subset.rfl
  have hrep := chartPaste_controlled e δ hδ.continuous c g hc hg.continuous hU hC hCU hchartU heq hpath hfixed T O hfuturePath
  refine ⟨chartPaste e δ g U,?_,?_,hfuture,chartPaste_interior e δ g hrange hinterior,hrep⟩
  · intro z
    exact chartPaste_smooth_at e δ c g hg hU hchartU heq hrange
      (fun hn=>hfixed z (fun hc=>hn (hCU hc))) (fun _=>hδ z)
  · intro z hz
    by_cases hzU : z∈U
    · apply chartPaste_injective_at e δ g hU hzU (hrange hzU)
      apply himm z
      rcases hz with hzK|hzA
      · exact Or.inl hzK
      · exact Or.inr ⟨hzA,hUB hzU⟩
    · have hzA : z∈A := hz.resolve_left (fun hzK=>hzU (hKU hzK))
      rw [(chartPaste_fixed_germ e δ c g hchartU heq (hfixed z (fun hc=>hzU (hCU hc)))).mfderiv_eq]
      exact himmA z hzA

end Poincare4D.ActualRelativeImmersionOpenHomotopy
