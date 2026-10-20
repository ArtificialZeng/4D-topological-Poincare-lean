import NativeShiftMorseData
import ActualNativeRegularGap

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeCriticalValueShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The actual original function admits a genuine arbitrary sufficiently small
local critical-value shift. Every global OriginalMorseData field is re-proved,
all critical locations and indices are preserved, and both full physical ends
retain their original exact functions. No Boundaryless-W or desired shift,
regularity, isolation, or new Morse data is a premise. -/
theorem eventually_exists_actual_critical_value_shift_with_support
    (D₀ : OriginalMorseData U g f₀ f₁)
    {k : ℕ} {hk : k≤5} {c a b : ℝ}
    (D : MorseChart 5 k hk c fiveModel g)
    (hc : IsCriticalPointAt nativeModel g D.p) (hp : g D.p∈Ioo a b) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∃ (g' : CappedCylinder (U:Set P)→ℝ)
      (D' : OriginalMorseData U g' f₀ f₁) (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K⊆D.χ.target ∧ K⊆g ⁻¹' Ioo a b ∧
      (∀x∈K,nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
      EqOn g' g D.χ.targetᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x → morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      g' D.p=g D.p+ε ∧
      (∀x,IsCriticalPointAt nativeModel g x → x≠D.p → g' x=g x) ∧
      (∀x:P,g' (bottom (U:Set P) x)=f₀ x) ∧
      (∀x:U,g' (top (U:Set P) x)=f₁ x) ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood \ K ∧
      D'.top_neighborhood=D₀.top_neighborhood \ K := by
  let C := DifferentialGeometry.Manifold.interiorChart nativeModel ∞ D.p
  have hpint : nativeModel.IsInteriorPoint D.p :=
    (ActualRelativeIndexOrdering.original_critical_interior D₀ D.p hc).2
  have hpC : D.p∈C.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff nativeModel ∞ D.p).mpr hpint
  have hz : (0:MorseModel 5)∈D.χ.source :=
    D.closedBall_subset_source 0 (by
      have hz : morseNorm 5 (0:MorseModel 5)=0 := by simp [morseNorm]
      rw [hz]
      exact D.radius_pos.le)
  have hpD : D.p∈D.χ.target := D.map_zero ▸ D.χ.map_source hz
  let O : Set (CappedCylinder (U:Set P)) := (D.χ.target ∩ C.source) ∩ g ⁻¹' Ioo a b
  have hO : IsOpen O := (D.χ.open_target.inter C.open_source).inter
    (isOpen_Ioo.preimage D₀.smooth.continuous)
  have hpO : D.p∈O := ⟨⟨hpD,hpC⟩,hp⟩
  obtain ⟨V,hV,hpV,hVO,hunique⟩ := exists_isolating_neighborhood D₀.finite O hO hpO
  have hev := eventually_exists_local_bump_shift D₀.smooth C V hV hpV
    (fun x hx=>(hVO hx).1.2) (fun x hx=>(hVO hx).2) hunique
  filter_upwards [hev] with ε hε
  obtain ⟨g',K,hK,hKV,heq,hg',hm,hs,hp',hothers⟩ := hε
  have hKi : ∀x∈K,nativeModel.IsInteriorPoint x := by
    intro x hx
    exact DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source
      nativeModel ∞ (by simp) ((hVO (hKV hx)).1.2)
  let D' := originalMorseDataOfLocalShift D₀ hK hKi heq hg' hs
  refine ⟨g',D',K,hK,fun x hx=>(hVO (hKV hx)).1.1,
    fun x hx=>(hVO (hKV hx)).2,hKi,heq,?_,hm,
    fun x=>(hs x).critical_iff D₀.smooth,fun x hx=>(hs x).index_eq hx,
    hp',hothers,?_,?_,rfl,rfl,rfl⟩
  · intro x hx
    exact heq (fun hxK=>hx (hVO (hKV hxK)).1.1)
  · intro x
    exact congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D') x
  · intro x
    exact congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D') x

/-- The exact historical public interface, obtained by discarding only the
newly exposed strict support-band conjunct of the genuine strong producer. -/
theorem eventually_exists_actual_critical_value_shift
    (D₀ : OriginalMorseData U g f₀ f₁)
    {k : ℕ} {hk : k≤5} {c a b : ℝ}
    (D : MorseChart 5 k hk c fiveModel g)
    (hc : IsCriticalPointAt nativeModel g D.p) (hp : g D.p∈Ioo a b) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∃ (g' : CappedCylinder (U:Set P)→ℝ)
      (D' : OriginalMorseData U g' f₀ f₁) (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K⊆D.χ.target ∧
      (∀x∈K,nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
      EqOn g' g D.χ.targetᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x → morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      g' D.p=g D.p+ε ∧
      (∀x,IsCriticalPointAt nativeModel g x → x≠D.p → g' x=g x) ∧
      (∀x:P,g' (bottom (U:Set P) x)=f₀ x) ∧
      (∀x:U,g' (top (U:Set P) x)=f₁ x) ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood \ K ∧
      D'.top_neighborhood=D₀.top_neighborhood \ K := by
  filter_upwards [eventually_exists_actual_critical_value_shift_with_support D₀ D hc hp] with ε hε
  obtain ⟨g',D',K,hK,hKD,_hKB,hKi,heq,heqD,hm,hcrit,hindex,hp',hothers,hbottom,htop,hN,hBN,hTN⟩ := hε
  exact ⟨g',D',K,hK,hKD,hKi,heq,heqD,hm,hcrit,hindex,hp',hothers,hbottom,htop,hN,hBN,hTN⟩

/-- A chosen genuine original regular slab remains a native MorseStrip after
the same actual construction, rather than only being a smooth modification. -/
theorem eventually_exists_actual_morse_strip_shift
    (D₀ : OriginalMorseData U g f₀ f₁)
    {k : ℕ} {hk : k≤5} {c a b : ℝ}
    (D : MorseChart 5 k hk c fiveModel g)
    (hc : IsCriticalPointAt nativeModel g D.p) (hp : g D.p∈Ioo a b)
    (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a)
    (hb : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) b) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∃g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip nativeModel g' a b ∧
      g' D.p=g D.p+ε ∧
      (∀x,IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x → morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      (∀x:P,g' (bottom (U:Set P) x)=f₀ x) ∧
      (∀x:U,g' (top (U:Set P) x)=f₁ x) := by
  filter_upwards [eventually_exists_actual_critical_value_shift D₀ D hc hp] with ε hε
  obtain ⟨g',D',K,hK,hKD,hKi,heq,heqD,hm,hcrit,hindex,hp',hothers,hbottom,htop,hN,hBN,hTN⟩ := hε
  have ha' : RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) a := by
    refine ⟨?_,ha.2⟩
    intro x hx hc'
    have hxold : g x=a := by
      have : x∈g' ⁻¹' {a} := hx
      rwa [hm.preimage_singleton_left] at this
    exact ha.1 x hxold ((hcrit x).mp hc')
  have hb' : RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) b := by
    refine ⟨?_,hb.2⟩
    intro x hx hc'
    have hxold : g x=b := by
      have : x∈g' ⁻¹' {b} := hx
      rwa [hm.preimage_singleton_right] at this
    exact hb.1 x hxold ((hcrit x).mp hc')
  exact ⟨g',hm,ActualRelativeIndexOrdering.original_morse_strip D' (lt_trans hp.1 hp.2) ha' hb',
    hp',hcrit,hindex,hbottom,htop⟩

end Poincare4D.ActualNativeCriticalValueShift
