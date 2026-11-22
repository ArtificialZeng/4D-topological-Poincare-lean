import E1ACoordinates

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F NativeComparisonTransport
open CompactTriadInterface (Corner5 triadModel)
open DifferentialGeometry.Topology DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Manifold.RegularZero

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Restriction when the native chart is centred away from the physical
boundary. Both quadrant coordinates may now be assigned by the fit. -/
def markIndoorChartOfNative {S C : Set (W U)} (x : S)
    (Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞)
    (hx : extChartAt nativeModel x.val x.val ∈ Φ.source)
    (hsrc : Φ.source ⊆ (extChartAt nativeModel x.val).target)
    (hcut : ∀ z ∈ Φ.source, (extChartAt nativeModel x.val).symm z ∈ S ↔
      0 ≤ (Φ z).1 0 ∧ 0 ≤ (Φ z).2 0)
    (hC : (((Φ (extChartAt nativeModel x.val x.val)).1 0 = 0) ∧
      (Φ (extChartAt nativeModel x.val x.val)).2 0 = 0) ↔ x.val ∈ C) :
    ShellLocalChart C x := by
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
  have hs : e.source = ie.source ∩ ie ⁻¹' Φ.source := rfl
  have ht : e.target = Φ.target ∩ Φ.symm ⁻¹' ie.target := rfl
  have hopen : IsOpen e.source := by
    rw [hs]
    exact (continuousOn_extChartAt x.val).isOpen_inter_preimage (isOpen_extChartAt_source _) Φ.open_source
  have hix : x.val ∈ ie.source := mem_extChartAt_source x.val
  refine shellLocalChartOfRestriction x e ⟨e.source,hopen⟩ ⟨Φ.target,Φ.open_target⟩ rfl
    ⟨hix,hx⟩ ?_ ?_ ?_ ?_ hC
  · intro w hw
    have heq := hcut (ie w) hw.2
    change ie.symm (ie w) ∈ S ↔ _ at heq
    rw [ie.left_inv hw.1] at heq
    rw [mem_triad_range]
    exact heq
  · have ht' : Φ.target ∩ Φ.symm ⁻¹' ie.target = Φ.target :=
      inter_eq_left.2 (fun z hz => hsrc (Φ.map_target hz))
    rw [ht,ht']
    rfl
  · have he : ContMDiffOn nativeModel shellEuclidean ∞ ie ie.source := by
      change ContMDiffOn nativeModel shellEuclidean ∞ (extChartAt nativeModel x.val)
        (extChartAt nativeModel x.val).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact Φ.contMDiffOn.comp (he.mono inter_subset_left) (fun _ hz => hz.2)
  · exact (contMDiffOn_extChartAt_symm x.val).comp (Φ.symm.contMDiffOn.mono inter_subset_left)
      (fun _ hz => hz.2)

private def markPairLinear :
    ((ℝ × ℝ) × (Fin 3 → ℝ)) ≃L[ℝ] ShellE :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (Fin 3 → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ ℝ (Fin 3 → ℝ))).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ (Fin 3 → ℝ) ℝ).symm.trans
        (shellFour.prodCongr shellOne)))

theorem mark_pair_coordinates {V : Set ShellE} (hV : IsOpen V)
    {z : ShellE} (hz : z ∈ V) {f : ShellE → ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hr : Surjective (fderiv ℝ f z)) :
    ∃ Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞,
      z ∈ Φ.source ∧ Φ.source ⊆ V ∧
        ∀ u ∈ Φ.source, (Φ u).1 0 = (f u).1 ∧ (Φ u).2 0 = (f u).2 := by
  obtain ⟨Θ,hzΘ,hΘV,hΘ,_⟩ := exists_coordinates_finrank (n := ∞) (by simp) hV hf hz hr
  let L : (Fin (Module.finrank ℝ ShellE - Module.finrank ℝ (ℝ × ℝ)) → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ShellE,Euclidean4,Module.finrank_prod])
  let A := ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr L).trans markPairLinear
  let F := (sliceAffine A (0 : ShellE)).toPartialDiffeomorph
  let Φ := Θ.trans F
  refine ⟨Φ,⟨hzΘ,mem_univ _⟩,fun _ h => hΘV h.1,?_⟩
  intro u hu
  change (((A (Θ u) + 0 : ShellE).1 0 = _) ∧ ((A (Θ u) + 0 : ShellE).2 0 = _))
  simp [A,markPairLinear,hΘ u]

end Poincare4D.H2K
