import ContinuousWhitneyFilling

/-! Smooth a continuous filling away from a closed corner set, changing only
an actual compact subset of a permitted open region disjoint from the corners.
No immersion or finite-intersection conclusion is asserted at this stage. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.CoreReembedding.CorneredSmoothFilling

open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

/-- Relative smoothing allows a closed exceptional corner set. The entire map
stays continuous, becomes smooth off that set, and retains every original germ
outside an actual compact subset of the permitted open region. -/
theorem exists_smooth_relative_filling_off_closed_set
    (δ : ℂ → Ambient) (hδ : Continuous δ)
    {Z N U : Set ℂ} (hZ : IsClosed Z) (hN : IsCompact N)
    (hU : IsOpen U) (hNU : N ⊆ U) (hUZ : Disjoint U Z)
    (hsmooth : ContDiffOn ℝ ∞ δ (Z ∪ N)ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℂ → Ambient, Continuous d ∧ ContDiffOn ℝ ∞ d Zᶜ ∧
      (∀ z, ‖d z - δ z‖ < ε) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, d =ᶠ[𝓝 z] δ := by
  obtain ⟨ρ, hρ, _, hρU, _, hρone⟩ :=
    RelativeWhitneyFilling.exists_interior_cutoff hN hU hNU
  let a : ℂ → Ambient := fun z ↦ ρ z • δ z
  have hacont : Continuous a := hρ.continuous.smul hδ
  have hloc {z : ℂ} (hz : z ∉ Z) (hn : z ∉ N) : ContDiffAt ℝ ∞ δ z :=
    hsmooth.contDiffAt ((hZ.union hN.isClosed).isOpen_compl.mem_nhds
      (fun h ↦ h.elim hz hn))
  have hasmooth : ContDiffOn ℝ ∞ a Nᶜ := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hs : z ∈ tsupport ρ
    · have hzZ : z ∉ Z := fun h ↦ Set.disjoint_left.mp hUZ (hρU hs) h
      exact hρ.contDiffAt.smul (hloc hzZ hz)
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hs] with y hy
      change ρ y • δ y = (0 : Ambient)
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  obtain ⟨a', ha', hsmall, C, hC, hCU, hfixed⟩ :=
    ContinuousWhitneyFilling.exists_smooth_relative_filling
      a hacont hN hU hNU hasmooth hε
  let d : ℂ → Ambient := fun z ↦ δ z + (a' z - a z)
  refine ⟨d, hδ.add (ha'.continuous.sub hacont), ?_, ?_, C, hC, hCU, ?_⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hn : z ∈ N
    · apply ha'.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hρone z hn] with y hy
      change δ y + (a' y - ρ y • δ y) = a' y
      rw [hy, one_smul]
      abel
    · exact (hloc hz hn).add
        (ha'.contDiffAt.sub (hasmooth.contDiffAt
          (hN.isClosed.isOpen_compl.mem_nhds hn)))
  · intro z
    have he : d z - δ z = a' z - a z := by dsimp [d]; abel
    rw [he]
    exact hsmall z
  · intro z hz
    filter_upwards [hfixed z hz] with y hy
    change δ y + (a' y - a y) = δ y
    rw [hy, sub_self, add_zero]

end Poincare4D.CoreReembedding.CorneredSmoothFilling
