import A3RRawShell

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport
open CompactTriadInterface (Corner5 triadModel)
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- An ambient coordinate change may absorb the physical normal inequality
into the one rounded inequality. The equivalence below records both
constraints on the entire Euclidean neighbourhood. -/
def chartOfTrimmedNative {S : Set (W U)} (x : S)
    (Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞)
    (hx : extChartAt nativeModel x.val x.val ∈ Φ.source)
    (hsrc : Φ.source ∩ range nativeModel ⊆ (extChartAt nativeModel x.val).target)
    (hcut : ∀ z ∈ Φ.source,
      (z ∈ range nativeModel ∧ (extChartAt nativeModel x.val).symm z ∈ S)
        ↔ Φ z ∈ range triadModel)
    (hn : 0 < (Φ (extChartAt nativeModel x.val x.val)).2 0) :
    ShellLocalChart (∅ : Set (W U)) x := by
  let ie : PartialHomeomorph (W U) ShellE :=
    { toPartialEquiv := extChartAt nativeModel x.val
      continuousOn_toFun := continuousOn_extChartAt x.val
      continuousOn_invFun := continuousOn_extChartAt_symm x.val }
  let F := Φ.toOpenPartialHomeomorph
  let e : PartialHomeomorph (W U) ShellE :=
    { toPartialEquiv := ie.toPartialEquiv.trans F.toPartialEquiv
      continuousOn_toFun := F.continuousOn.comp (ie.continuousOn.mono inter_subset_left)
        (fun _ hz => hz.2)
      continuousOn_invFun := ie.continuousOn_symm.comp (F.continuousOn_symm.mono inter_subset_left)
        (fun _ hz => hz.2) }
  have hopen : IsOpen e.source := by
    change IsOpen (ie.source ∩ ie ⁻¹' Φ.source)
    exact (continuousOn_extChartAt x.val).isOpen_inter_preimage (isOpen_extChartAt_source _) Φ.open_source
  refine shellLocalChartOfRestriction x e ⟨e.source,hopen⟩ ⟨Φ.target,Φ.open_target⟩ rfl
    ⟨mem_extChartAt_source x.val,hx⟩ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hir := extChartAt_target_subset_range x.val (ie.map_source hw.1)
    have heq := hcut (ie w) hw.2
    change (ie w ∈ range nativeModel ∧ ie.symm (ie w) ∈ S) ↔ _ at heq
    rw [ie.left_inv hw.1] at heq
    exact (and_iff_right hir).symm.trans heq
  · ext z
    constructor
    · exact fun hz => ⟨hz.1.1,hz.2⟩
    · intro hz
      have hh : Φ.symm z ∈ Φ.source := Φ.map_target hz.1
      have heq : Φ (Φ.symm z) = z := Φ.right_inv hz.1
      have hp : Φ (Φ.symm z) ∈ range triadModel := heq.symm ▸ hz.2
      exact ⟨⟨hz.1,hsrc ⟨hh,((hcut _ hh).2 hp).1⟩⟩,hz.2⟩
  · have he : ContMDiffOn nativeModel shellEuclidean ∞ ie ie.source := by
      change ContMDiffOn nativeModel shellEuclidean ∞ (extChartAt nativeModel x.val)
        (extChartAt nativeModel x.val).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact Φ.contMDiffOn.comp (he.mono inter_subset_left) (fun _ hz => hz.2)
  · exact (contMDiffOn_extChartAt_symm x.val).comp (Φ.symm.contMDiffOn.mono inter_subset_left)
      (fun _ hz => hz.2)
  · exact iff_of_false (fun h => hn.ne' h.2) (notMem_empty _)

/-- A local Euclidean extension that agrees with the native defining
function on the original halfspace cannot lose its nonzero derivative. -/
theorem trim_extension_rank (x : W U) {g : W U → ℝ}
    (hg : ¬ Morse.IsCriticalPointAt nativeModel g x) {V : Set ShellE}
    (hV : IsOpen V) (hx : extChartAt nativeModel x x ∈ V)
    {G : ShellE → ℝ} (hG : ContDiffOn ℝ ∞ G V)
    (hagree : ∀ u ∈ V ∩ (extChartAt nativeModel x).target,
      G u = g ((extChartAt nativeModel x).symm u)) :
    Surjective (fderiv ℝ G (extChartAt nativeModel x x)) := by
  let e := extChartAt nativeModel x
  have he := (contMDiffAt_extChartAt (I := nativeModel) (n := ∞) (x := x)).mdifferentiableAt (by simp)
  have hGd := (hG.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hnear : ∀ᶠ y in 𝓝 x, e y ∈ V := (continuousAt_extChartAt (I := nativeModel) x) (hV.mem_nhds hx)
  have hsrc : e.source ∈ 𝓝 x := (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have heq : G ∘ e =ᶠ[𝓝 x] g := by
    filter_upwards [hnear,hsrc] with y hy hz
    exact (hagree (e y) ⟨hy,e.map_source hz⟩).trans (congrArg g (e.left_inv hz))
  let L : ShellE →L[ℝ] ℝ := fderiv ℝ G (e x)
  have hn : L ≠ 0 := by
    intro h
    apply hg
    have hc := mvfderiv_comp x hGd.mdifferentiableAt he
    rw [mvfderiv_eq_fderiv] at hc
    apply ContinuousLinearMap.ext
    intro v
    have hr := congrArg (fun A : ShellE →L[ℝ] ℝ => A v)
      (heq.mfderiv_eq (I := nativeModel) (I' := 𝓘(ℝ)))
    have hcc := congrArg (fun A : ShellE →L[ℝ] ℝ => A v) hc
    have hv := congrArg (fun A : ShellE →L[ℝ] ℝ =>
      A (mfderiv nativeModel shellEuclidean e x v)) h
    exact hr.symm.trans (hcc.trans hv)
  obtain ⟨v,hv⟩ : ∃ v : ShellE, L v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  intro t
  refine ⟨(t / L v) • v,?_⟩
  change L ((t / L v) • v) = t
  rw [map_smul]
  exact div_mul_cancel₀ _ hv

end Poincare4D.H2F
