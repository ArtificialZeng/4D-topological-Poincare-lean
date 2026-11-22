import A3RChamfer

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel)

theorem chamfer_comp_regular {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {ε : ℝ} (hε : 0 < ε) {F : M → ℝ × ℝ} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ,ℝ × ℝ) F x)
    (h : Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) F x)) :
    ¬ Morse.IsCriticalPointAt I (chamfer ε ∘ F) x := by
  obtain ⟨v,hv⟩ := h (1,1)
  intro hzero
  have hc := mvfderiv_comp_apply x
    (((chamfer_smooth hε).differentiable (by simp) (F x)).mdifferentiableAt) hF v
  have hz : mvfderiv I (chamfer ε ∘ F) x v = 0 :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hzero
  rw [hz,hv,mvfderiv_eq_fderiv] at hc
  change 0 = fderiv ℝ (chamfer ε) (F x) (1,1) at hc
  rw [chamfer_inward_derivative hε] at hc
  exact zero_ne_one hc

private def coord0 (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0 : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

def cornerDepths : ShellE →L[ℝ] ℝ × ℝ :=
  ((coord0 4).comp (ContinuousLinearMap.fst ℝ _ _)).prod shellNormal

theorem cornerDepths_surjective : Surjective cornerDepths := by
  intro p
  refine ⟨(EuclideanSpace.single 0 p.1,shellOne p.2),?_⟩
  apply Prod.ext
  · change (EuclideanSpace.single 0 p.1 : Euclidean4) 0 = p.1
    simp
  · exact shellOne_coord p.2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {S C : Set (W U)} (D : ∀ x : S, ShellLocalChart C x)

theorem shell_forward_surj (x : S) :
    Surjective (mfderiv nativeModel shellEuclidean (D x).forward x.val) := by
  letI := shellChartedSpace D
  letI : IsManifold triadModel ∞ S := shellIsManifold D
  let v : S → W U := Subtype.val
  have hf := ((D x).forward_smooth.contMDiffAt
    ((D x).domain.isOpen.mem_nhds ((D x).source_in x (D x).center))).mdifferentiableAt (by simp)
  have hv := (shellInclusionSmooth D x).mdifferentiableAt (by simp)
  have heq : (D x).forward ∘ v =ᶠ[𝓝 x] extChartAt triadModel x := by
    filter_upwards [(D x).chart.open_source.mem_nhds (D x).center] with y hy
    exact (D x).forward_eq y hy
  have h := mfderiv_comp (I := triadModel) (I' := nativeModel) (I'' := shellEuclidean) x hf hv
  rw [heq.mfderiv_eq,mfderiv_extChartAt_self] at h
  intro z
  refine ⟨(mfderiv triadModel nativeModel v x) z,?_⟩
  exact (congrArg (fun L : ShellE →L[ℝ] ShellE => L z) h).symm

/-- The chamfer on an actual A1 chart. The ambient smooth germ is regular
at its centre, takes the explicit two-depth form on its whole source,
and retains the untrimmed chart off the corner square. -/
theorem chamfer_on_A1_chart (x : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ) ∞ g (D x).domain ∧
      ¬ Morse.IsCriticalPointAt nativeModel g x.val ∧
      (∀ y ∈ (D x).chart.source, g y.val =
        chamfer ε (((D x).chart y).1.val 0,((D x).chart y).2.val 0)) ∧
      (∀ y ∈ (D x).chart.source,
        (2 * ε ≤ ((D x).chart y).1.val 0 ∨ 2 * ε ≤ ((D x).chart y).2.val 0) → 0 ≤ g y.val) := by
  let f : W U → ℝ × ℝ := cornerDepths ∘ (D x).forward
  have hf : ContMDiffOn nativeModel 𝓘(ℝ,ℝ × ℝ) ∞ f (D x).domain :=
    cornerDepths.contDiff.contMDiff.comp_contMDiffOn (D x).forward_smooth
  refine ⟨chamfer ε ∘ f,(chamfer_smooth hε).contMDiff.comp_contMDiffOn hf,?_,?_,?_⟩
  · have hg := ((D x).forward_smooth.contMDiffAt
      ((D x).domain.isOpen.mem_nhds ((D x).source_in x (D x).center))).mdifferentiableAt (by simp)
    have hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) f x.val) := by
      rw [mfderiv_comp x.val cornerDepths.differentiableAt.mdifferentiableAt hg,
        cornerDepths.mfderiv_eq]
      exact cornerDepths_surjective.comp (shell_forward_surj D x)
    exact chamfer_comp_regular hε
      ((hf.contMDiffAt ((D x).domain.isOpen.mem_nhds ((D x).source_in x (D x).center))).mdifferentiableAt
        (by simp)) hsurj
  · intro y hy
    change chamfer ε (cornerDepths ((D x).forward y.val)) = _
    rw [(D x).forward_eq y hy]
    rfl
  · intro y hy hlarge
    have he := congrArg (fun z : ShellE => chamfer ε (cornerDepths z)) ((D x).forward_eq y hy)
    change 0 ≤ chamfer ε (cornerDepths ((D x).forward y.val))
    rw [he]
    exact (chamfer_quadrant hε _ hlarge).2
      ⟨((D x).chart y).1.property,((D x).chart y).2.property⟩

end Poincare4D.H2F
