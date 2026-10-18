import RelativeSmoothGerm

open Set Filter
open scoped Topology ContDiff

namespace OutsideGermProbe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem outside_germ_of_tsupport_subset {g f₀ : E → F} {O : Set E}
    (hs : tsupport (fun x => g x - f₀ x) ⊆ O) {x : E} (hx : x ∉ O) :
    g =ᶠ[𝓝 x] f₀ := by
  have hxS : x ∉ tsupport (fun y => g y - f₀ y) := fun h => hx (hs h)
  filter_upwards [(isClosed_tsupport (fun y => g y - f₀ y)).isOpen_compl.mem_nhds hxS]
    with y hy
  exact sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun z => g z - f₀ z) hy)

theorem replacement_has_all_outside_germs [HasContDiffBump E]
    {f₀ f₁ : E → F} (hf₀ : ContDiff ℝ n f₀)
    {O : Set E} (hO : IsOpen O) (hf₁ : ContDiffOn ℝ n f₁ O)
    {p : E} (hp : p ∈ O) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 p] f₁ ∧
      (∀ x, f₁ x = f₀ x → g x = f₀ x) ∧
      ∀ x ∉ O, g =ᶠ[𝓝 x] f₀ := by
  obtain ⟨g,hg,hgp,heq,hs,_⟩ := hf₀.exists_germ_replacement hO hf₁ hp
  exact ⟨g,hg,hgp,heq,fun x hx => outside_germ_of_tsupport_subset hs hx⟩

end OutsideGermProbe
