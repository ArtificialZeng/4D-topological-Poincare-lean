import FiniteChartRelativeRaw

noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualFiniteChartRelativeAvoidance
open Set Metric Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- The original compact relation gives a quantitative margin only INSIDE the
fixed compact chart support. No metric on the quotient is chosen. -/
theorem compact_chart_pair_gap {X : Type u} [TopologicalSpace X] [T2Space X]
    {S K : Set Ambient} (e : S → X) (he : Continuous e)
    (hK : IsCompact K) (hKS : K ⊆ S) (P : Set (X × X))
    (hP : IsCompact P) (hneq : ∀ p ∈ P, p.1 ≠ p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : S), (x : Ambient) ∈ K → (y : Ambient) ∈ K →
      (e x,e y) ∈ P → δ ≤ dist (x : Ambient) (y : Ambient) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → X := fun x => e ⟨x,hKS x.property⟩
  have hf : Continuous f := he.comp (continuous_subtype_val.subtype_mk _)
  let L : Set (K × K) := (fun p => (f p.1,f p.2)) ⁻¹' P
  have hL : IsCompact L :=
    (hP.isClosed.preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))).isCompact
  let d : K × K → ℝ := fun p => dist (p.1 : Ambient) (p.2 : Ambient)
  have hd : Continuous d :=
    (continuous_subtype_val.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)
  have hpos (p : K × K) (hp : p ∈ L) : 0 < d p := by
    apply dist_pos.mpr
    intro hh
    apply hneq (f p.1,f p.2) hp
    exact congrArg f (Subtype.ext hh)
  by_cases hn : L.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hL.exists_isMinOn hn hd.continuousOn
    refine ⟨d p,hpos p hp,?_⟩
    intro x y hx hy hxy
    exact hmin (show (⟨(x:Ambient),hx⟩,⟨(y:Ambient),hy⟩) ∈ L from hxy)
  · refine ⟨1,by norm_num,?_⟩
    intro x y hx hy hxy
    exact (hn ⟨(⟨(x:Ambient),hx⟩,⟨(y:Ambient),hy⟩),hxy⟩).elim

/-- A genuine homeomorphism fixed off a set cannot send its points outside it. -/
theorem mem_of_fixed_off {X : Type u} (g : X ≃ X) (K : Set X)
    (hfix : ∀ x ∉ K, g x = x) {x : X} (hx : x ∈ K) : g x ∈ K := by
  by_contra hn
  have he : g (g x) = g x := hfix (g x) hn
  have he' : g x = x := g.injective he
  apply hn
  rw [he']
  exact hx

/-- Uniform preservation for arbitrary supported chart extensions. The target
relation need not be contained in this chart, and the bound is derived. -/
theorem chart_protection_margin {X : Type u} [TopologicalSpace X] [T2Space X]
    {S K : Set Ambient} (e : S → X) (he : Continuous e)
    (hK : IsCompact K) (hKS : K ⊆ S) (P : Set (X × X))
    (hP : IsCompact P) (hneq : ∀ p ∈ P, p.1 ≠ p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : Ambient ≃ₜ Ambient)
      (hmem : ∀ x : S, g (x : Ambient) ∈ S) (G : X ≃ₜ X),
      (∀ x, G (e x) = e ⟨g (x : Ambient),hmem x⟩) →
      (∀ x ∉ K, g x = x) →
      (∀ x, x ∉ e '' (Subtype.val ⁻¹' K) → G x = x) →
      (∀ x, dist (g x) x < δ) →
      ∀ p ∈ P, G p.1 ≠ p.2 := by
  obtain ⟨δ,hδ,hgap⟩ := compact_chart_pair_gap e he hK hKS P hP hneq
  refine ⟨δ,hδ,?_⟩
  intro g hmem G hmark hfix hGfix hsmall p hp hh
  by_cases hx : p.1 ∈ e '' (Subtype.val ⁻¹' K)
  · obtain ⟨x,hxK,hx⟩ := hx
    have hgK : g (x : Ambient) ∈ K := mem_of_fixed_off g.toEquiv K hfix hxK
    have hy : e ⟨g (x : Ambient),hmem x⟩ = p.2 := by
      rw [← hmark x,hx]; exact hh
    have hpair : (e x,e ⟨g (x : Ambient),hmem x⟩) ∈ P := by
      simpa only [hx,hy] using hp
    have hbound := hgap x ⟨g (x : Ambient),hmem x⟩ hxK hgK hpair
    exact (not_lt_of_ge hbound) (by simpa only [dist_comm] using hsmall (x : Ambient))
  · exact hneq p hp ((hGfix p.1 hx).symm.trans hh)

end Poincare4D.ActualFiniteChartRelativeAvoidance
