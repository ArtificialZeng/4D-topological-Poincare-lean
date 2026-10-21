import NativeDistinctShift
import Mathlib.Topology.LocallyFinite
import Mathlib.Basic.Denumerable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctCountable
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem finite_below (D₀ : OriginalMorseData U g f₀ f₁) (c : ℝ) :
    {x | g x≤c ∧ IsCriticalPointAt nativeModel g x}.Finite :=
  D₀.finite _ (D₀.sublevels c)

theorem critical_countable (D₀ : OriginalMorseData U g f₀ f₁) : (criticalSet g).Countable := by
  have heq : criticalSet g=⋃ n : ℕ,{x | g x≤(n:ℝ) ∧ IsCriticalPointAt nativeModel g x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (g x)
      exact mem_iUnion.mpr ⟨n,hn.le,hx⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact hn.2
  rw [heq]
  exact countable_iUnion fun n=>(finite_below D₀ n).countable

theorem values_finite_below (D₀ : OriginalMorseData U g f₀ f₁) (c : ℝ) :
    (Iic c∩(g '' criticalSet g)).Finite := by
  apply ((finite_below D₀ c).image g).subset
  rintro y ⟨hy,x,hx,rfl⟩
  exact ⟨x,⟨hy,hx⟩,rfl⟩

theorem critical_indices_finite_below (D₀ : OriginalMorseData U g f₀ f₁) (c : ℝ) :
    {p : criticalSet g | g p.val≤c}.Finite := by
  have H : (Subtype.val ⁻¹' {x | g x≤c ∧ IsCriticalPointAt nativeModel g x} : Set (criticalSet g)).Finite :=
    (finite_below D₀ c).preimage (fun p hp q hq he=>Subtype.ext he)
  exact H.subset fun p hp=>⟨hp,p.property⟩

/-- True local finiteness of actual critical points, directly from original
compact sublevels; no separate discrete-set or properness certificate. -/
theorem critical_locally_finite (D₀ : OriginalMorseData U g f₀ f₁) :
    LocallyFinite (fun p : criticalSet g=>({p.val}:Set (CappedCylinder (U:Set P)))) := by
  intro x
  let O := g ⁻¹' Iio (g x+1)
  have hO : O∈𝓝 x := (isOpen_Iio.preimage D₀.smooth.continuous).mem_nhds (by change g x<g x+1;linarith)
  refine ⟨O,hO,?_⟩
  have hfin : {p : criticalSet g | g p.val≤g x+1}.Finite :=
    critical_indices_finite_below D₀ (g x+1)
  apply hfin.subset
  rintro p ⟨y,hy,hyO⟩
  have he : y=p.val := mem_singleton_iff.mp hy
  subst y
  exact (show g p.val<g x+1 from hyO).le

theorem nativeCriticalCountabilityTarget_holds :
    nativeCriticalCountabilityTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀
  refine ⟨critical_countable D₀,(critical_countable D₀).image g,finite_below D₀,?_,values_finite_below D₀⟩
  intro x
  refine ⟨g ⁻¹' Iio (g x+1),isOpen_Iio.preimage D₀.smooth.continuous,by simp,?_⟩
  exact (finite_below D₀ (g x+1)).subset (fun y hy=>⟨hy.1.le,hy.2⟩)

#print axioms nativeCriticalCountabilityTarget_holds
#print axioms critical_locally_finite
end Poincare4D.NativeDistinctCountable
