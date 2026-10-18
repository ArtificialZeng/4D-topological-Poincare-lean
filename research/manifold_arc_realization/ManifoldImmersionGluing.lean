import MarkedCassonMove
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ImmersionDiff

/-! Transport a genuine local immersion family through actual source and
ambient partial diffeomorphisms and glue it to the entire original immersion.
The source support is closed inside the source chart. This is the transport
step for Casson moves; construction of the two-sheet matching chart along an
arbitrary exit arc remains geometric input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ManifoldArcRealization
open Set Filter Topology
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H H' N M : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H N]
  [TopologicalSpace M] [ChartedSpace H' M]
  {I : ModelWithCorners ℝ ℂ H} {J : ModelWithCorners ℝ E H'}

/-- The resulting family is jointly smooth and every slice has injective
differential on the entire original source, including outside the local chart. -/
theorem exists_whole_manifold_immersion_family
    (a : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (c : PartialDiffeomorph J 𝓘(ℝ,ℂ × ℂ) M (ℂ × ℂ) ∞)
    (f : N → M) (hf : ContMDiff I J ∞ f)
    (himm : ∀ x, _root_.IsDiffImmersionAt I J f x)
    (F : ℝ → ℂ → ℂ × ℂ)
    (hF : ContDiff ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2))
    (hFi : ∀ t z, z ∈ a.target → _root_.IsDiffImmersionAt
      𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) (F t) z)
    {K : Set N} (hK : IsClosed K) (hKa : K ⊆ a.source)
    (hfc : MapsTo f a.source c.source)
    (hmap : ∀ t x, x ∈ a.source → F t (a x) ∈ c.target)
    (hzero : ∀ x ∈ a.source, F 0 (a x) = c (f x))
    (hfix : ∀ t x, x ∈ a.source → x ∉ K → F t (a x) = c (f x)) :
    ∃ G : ℝ → N → M,
      ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun q : ℝ × N => G q.1 q.2) ∧
      (∀ t x, _root_.IsDiffImmersionAt I J (G t) x) ∧
      (∀ x, G 0 x = f x) ∧
      (∀ t x, x ∉ K → G t x = f x) ∧
      ∀ t x, x ∈ a.source → G t x = c.symm (F t (a x)) := by
  classical
  let G (t : ℝ) (x : N) : M := if x ∈ a.source then c.symm (F t (a x)) else f x
  have hlocal (t : ℝ) (x : N) (hx : x ∈ a.source) : G t x = c.symm (F t (a x)) := by
    dsimp only [G]
    rw [ite_eq_left hx]
  have hout (t : ℝ) (x : N) (hx : x ∉ K) : G t x = f x := by
    dsimp only [G]
    split_ifs with ha
    · rw [hfix t x ha hx]
      exact c.left_inv (hfc ha)
    · rfl
  have hjoint : ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun q : ℝ × N => G q.1 q.2) := by
    rintro ⟨t,x⟩
    by_cases hx : x ∈ a.source
    · have ha : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ a x :=
        a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hx)
      have harg : ContMDiffAt (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) ∞
          (fun q : ℝ × N => (q.1,a q.2)) (t,x) :=
        contMDiffAt_fst.prodMk (ha.comp (t,x) contMDiffAt_snd)
      have hF' : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ × ℂ) ∞
          (fun q : ℝ × ℂ => F q.1 q.2) (t,a x) := by
        rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
        exact hF.contMDiff.contMDiffAt
      have hc : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) J ∞ c.symm (F t (a x)) :=
        c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds (hmap t x hx))
      apply (hc.comp (t,x) (hF'.comp (t,x) harg)).congr_of_eventuallyEq
      filter_upwards [(a.open_source.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' a.source from hx)] with q hq
      exact hlocal q.1 q.2 hq
    · have hxK : x ∉ K := fun hk => hx (hKa hk)
      apply (hf.contMDiffAt.comp (t,x) contMDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' Kᶜ from hxK)] with q hq
      exact hout q.1 q.2 hq
  refine ⟨G,hjoint,?_,?_,hout,hlocal⟩
  · intro t x
    by_cases hx : x ∈ a.source
    · have h1 := (PartialDiffeomorph.isLocalDiffeomorphAt I 𝓘(ℝ,ℂ) ∞ a hx).isDiffImmersionAt (by simp)
      have h2 := (hFi t (a x) (a.map_source hx)).comp h1
      have h3 := h2.comp_isLocalDiffeomorphAt_right
        (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,ℂ × ℂ) J ∞ c.symm (hmap t x hx)) (by simp)
      apply h3.congr
      filter_upwards [a.open_source.mem_nhds hx] with y hy
      exact hlocal t y hy
    · apply (himm x).congr
      have hxK : x ∉ K := fun hk => hx (hKa hk)
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact hout t y hy
  · intro x
    by_cases hx : x ∈ a.source
    · rw [hlocal 0 x hx,hzero x hx]
      exact c.left_inv (hfc hx)
    · exact hout 0 x (fun hk => hx (hKa hk))

end Poincare4D.ManifoldArcRealization
