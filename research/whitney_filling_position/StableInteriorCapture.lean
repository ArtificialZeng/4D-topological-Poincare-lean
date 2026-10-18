import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! A genuine nested compact core captures all new interior intersections.
Only the old map's actual intersection set is initially captured; arbitrary
pointwise-small perturbations need not be continuous. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.CoreReembedding.StableInteriorCapture
open Set Metric Topology

/-- A closed target cannot acquire new hits in a compact transition annulus
under one uniform pointwise bound. Outside the constructed allowed open set,
the original map is kept exactly. All nested source sets are constructed. -/
theorem exists_stable_interior_capture
    {F : Type*} [PseudoMetricSpace F]
    (d : ℂ → F) (hd : Continuous d) (A : Set F) (hA : IsClosed A)
    {K₀ U : Set ℂ} (hK₀ : IsCompact K₀) (hU : IsOpen U) (hK₀U : K₀ ⊆ U)
    (hcapture : ∀ z ∈ U, d z ∈ A → z ∈ K₀) :
    ∃ K W : Set ℂ, ∃ η : ℝ,
      IsCompact K ∧ IsOpen W ∧ K₀ ⊆ interior K ∧ K ⊆ W ∧ W ⊆ U ∧ 0 < η ∧
      ∀ g : ℂ → F, (∀ z ∈ U, dist (g z) (d z) < η) → EqOn g d Wᶜ →
        ∀ z ∈ U, g z ∈ A → z ∈ K := by
  obtain ⟨a, ha, hbuffer⟩ := hK₀.exists_cthickening_subset_open hU hK₀U
  let r := a / 3
  have hr : 0 < r := div_pos ha (by norm_num)
  let K := cthickening r K₀
  let W := thickening (2*r) K₀
  have hK : IsCompact K := hK₀.cthickening
  have hW : IsOpen W := isOpen_thickening
  have hK₀K : K₀ ⊆ interior K :=
    (self_subset_thickening hr K₀).trans (thickening_subset_interior_cthickening r K₀)
  have hKW : K ⊆ W :=
    cthickening_subset_thickening' (by positivity) (by linarith) K₀
  have houter : cthickening (2*r) K₀ ⊆ U :=
    (cthickening_mono (by dsimp [r]; linarith) K₀).trans hbuffer
  have hWU : W ⊆ U := (thickening_subset_cthickening (2*r) K₀).trans houter
  let T := cthickening (2*r) K₀ \ interior K
  have hT : IsCompact T := hK₀.cthickening.diff isOpen_interior
  have havoid : d '' T ⊆ Aᶜ := by
    rintro y ⟨z, hz, rfl⟩ hdz
    exact hz.2 (hK₀K (hcapture z (houter hz.1) hdz))
  obtain ⟨η, hη, hmargin⟩ :=
    (hT.image hd).exists_cthickening_subset_open hA.isOpen_compl havoid
  refine ⟨K,W,η,hK,hW,hK₀K,hKW,hWU,hη,?_⟩
  intro g hg hfixed z hz hhit
  by_cases hzW : z ∈ W
  · by_contra hzK
    have hzT : z ∈ T :=
      ⟨thickening_subset_cthickening (2*r) K₀ hzW,
        fun hi => hzK (interior_subset hi)⟩
    have hnear : g z ∈ cthickening η (d '' T) :=
      mem_cthickening_of_dist_le (g z) (d z) η (d '' T) ⟨z,hzT,rfl⟩ (hg z hz).le
    exact hmargin hnear hhit
  · have hdz : d z ∈ A := (hfixed hzW) ▸ hhit
    exact interior_subset (hK₀K (hcapture z hz hdz))

end Poincare4D.CoreReembedding.StableInteriorCapture
