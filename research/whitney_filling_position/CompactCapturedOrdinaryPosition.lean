import CompactSimultaneousPosition
import CompactOrdinaryPosition
import StableInteriorCapture

/-! One perturbation has ordinary position on the whole open source region.
The compact core, smaller allowed modification region, and quantitative bound
are constructed first and used by both subsequent perturbations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.CompactCapturedOrdinaryPosition
open Set Filter Metric Topology Function
open WhitneyGeneralPosition
open scoped ContDiff

/-- Actual initial capture and protected boundary curves suffice for ordinary
position throughout the open region, not just on a prescribed compact core. -/
theorem exists_captured_ordinary_position {ι κ : Type*} [Finite ι] [Countable κ]
    (d : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hd : ContDiff ℝ ∞ d) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i))
    (hfimm : ∀ i u, Injective (fderiv ℝ (f i) u))
    (hfself : ∀ i (p : Ambient), p.1 ≠ p.2 → f i p.1 = f i p.2 →
      Injective (fderiv ℝ (difference (f i) (f i)) p))
    {S U K₀ : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (himm : ∀ z ∈ S, Injective (fderiv ℝ d z))
    (hself : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 → d p.1 = d p.2 →
      Bijective (fderiv ℝ (difference d d) p))
    (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    (hcapture : ∀ i z, z ∈ U → ∀ u, d z = f i u → z ∈ K₀)
    (γ : κ → ℝ → Ambient) (hγ : ∀ j, Differentiable ℝ (γ j))
    (hboundary : ∀ i w, w ∈ S → w ∉ U → ∀ u,
      d w = f i u → ∃ j t, d w = γ j t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - d z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Bijective (fderiv ℝ (difference g g) p)) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        (∀ z ∈ S \ E, ∀ w ∈ S, g w = g z → w = z) ∧
        (∀ i z, z ∈ U → ∀ u, g z = f i u → z ∉ E) ∧
        (∀ i, {p : Ambient | p.1 ∈ U ∧ g p.1 = f i p.2}.Finite) ∧
        (∀ i p, p.1 ∈ U → g p.1 = f i p.2 →
          Bijective (fderiv ℝ (difference g (f i)) p)) ∧
        (∀ i z, z ∈ U → ∀ u, g z = f i u → ∀ v, f i v = f i u → v = u) ∧
        (∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧
          ∀ i z, z ∈ U → ∀ u, g z = f i u → z ∈ K) ∧
        ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] d := by
  let A : Set Ambient := ⋃ i, range (f i)
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun i => by
    simpa only [image_univ] using (hproper i).isClosedMap univ isClosed_univ)
  have hcaptureA : ∀ z ∈ U, d z ∈ A → z ∈ K₀ := by
    intro z hz hhit
    obtain ⟨i,u,hu⟩ := mem_iUnion.mp hhit
    exact hcapture i z hz u hu.symm
  obtain ⟨K,W,η,hK,hW,hK₀K,hKW,hWU,hη,hstable⟩ :=
    StableInteriorCapture.exists_stable_interior_capture d hd.continuous A hA
      hK₀ hU hK₀U hcaptureA
  have hK₀W : K₀ ⊆ W := hK₀K.trans (interior_subset.trans hKW)
  let b := min ε η
  have hb : 0 < b := lt_min hε hη
  obtain ⟨d₁,hd₁,hd₁imm,hd₁small,hd₁self,_,_,hd₁trans,C₁,hC₁,hC₁W,hd₁fixed⟩ :=
    CompactSimultaneousPosition.exists_relative_simultaneous_filling d f hd hf hproper
      hS hW (hWU.trans hUS) (fun z hz _ => himm z hz)
      (fun p hp₁ hp₂ hne _ _ he => hself p hp₁ hp₂ hne he)
      hK hKW (half_pos hb)
  have hprotected : ∀ i w, w ∈ S → w ∉ W → ∀ u,
      d₁ w = f i u → ∃ j t, d₁ w = γ j t := by
    intro i w hw hnW u he
    have hwfixed : d₁ w = d w := (hd₁fixed w (fun hc => hnW (hC₁W hc))).self_of_nhds
    have hnU : w ∉ U := by
      intro hwU
      exact hnW (hK₀W (hcapture i w hwU u (hwfixed.symm.trans he)))
    obtain ⟨j,t,ht⟩ := hboundary i w hw hnU u (hwfixed.symm.trans he)
    exact ⟨j,t,hwfixed.trans ht⟩
  obtain ⟨g,hg,hgimm,hgsmall,_,hgself,⟨E,hE,hES,hunique,hhit⟩,
      hfinite,htrans,hordinary,C₂,hC₂,hC₂W,hgfixed⟩ :=
    CompactOrdinaryPosition.exists_relative_two_sided_ordinary_position_of_protected_curves
      d₁ f hd₁ hf hproper hfimm hfself hS hW (hWU.trans hUS) hK hKW
      hd₁imm hd₁self hd₁trans γ hγ hprotected (half_pos hb)
  have hsmall (z : ℂ) : ‖g z-d z‖ < b := by
    calc ‖g z-d z‖ ≤ ‖g z-d₁ z‖+‖d₁ z-d z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ < b/2+b/2 := add_lt_add (hgsmall z) (hd₁small z)
         _ = b := by ring
  have hfixed : ∀ z ∉ C₁∪C₂, g =ᶠ[𝓝 z] d := by
    intro z hz
    exact (hgfixed z (fun hc => hz (Or.inr hc))).trans
      (hd₁fixed z (fun hc => hz (Or.inl hc)))
  have hnewcapture (i : ι) (z : ℂ) (hz : z ∈ U) (u : ℂ) (he : g z=f i u) : z∈K := by
    apply hstable g (fun w _ => by
      simpa only [dist_eq_norm] using (hsmall w).trans_le (min_le_right ε η))
      (fun w hw => (hfixed w (fun hc => hc.elim
        (fun hc => hw (hC₁W hc)) (fun hc => hw (hC₂W hc)))).self_of_nhds) z hz
    exact mem_iUnion.mpr ⟨i,u,he.symm⟩
  refine ⟨g,hg,hgimm,fun z => (hsmall z).trans_le (min_le_left ε η),hgself,
    E,hE,hES,hunique,?_,?_,?_,?_,⟨K,hK,hKW.trans hWU,hnewcapture⟩,
    C₁∪C₂,hC₁.union hC₂,union_subset (hC₁W.trans hWU) (hC₂W.trans hWU),hfixed⟩
  · intro i z hz u he
    exact hhit i z (hnewcapture i z hz u he) u he
  · intro i
    exact (hfinite i).subset (fun p hp => ⟨hnewcapture i p.1 hp.1 p.2 hp.2,hp.2⟩)
  · intro i p hp he
    exact htrans i p (hnewcapture i p.1 hp p.2 he) he
  · intro i z hz u he
    exact hordinary i z (hnewcapture i z hz u he) u he

end Poincare4D.CoreReembedding.CompactCapturedOrdinaryPosition
