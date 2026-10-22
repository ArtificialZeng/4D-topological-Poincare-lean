import ManifoldProtectedUnitDiskClearing
import Mathlib.Topology.Homotopy.Basic

/-! Original local surface data and the geometric state maintained by actual
finite clearing in a manifold. Endpoint maps are smooth only on their
specified open neighborhoods; the surface source may have boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcDiskClearing CleanDiskExitArc
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}

structure StartData (f : N → M) (δ : ℂ → M) (p : ℂ) where
  chart : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞
  zero_mem : (0:ℂ)∈chart.target
  param : ℂ → M
  smoothSet : Set ℂ
  isOpen_smoothSet : IsOpen smoothSet
  zero_mem_smoothSet : (0:ℂ)∈smoothSet
  smooth : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ param smoothSet
  center : param 0=δ p
  formula : ∀ x∈chart.source,f x=param (chart x)
  regular : Function.Injective (mfderiv 𝓘(ℝ,ℂ) J param 0)
  transverse : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ p).toLinearMap)
    (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J param 0).toLinearMap)
  unique : ∀ x,f x=δ p → x=chart.symm 0

structure ExitData (f : N → M) (δ : ℂ → M) (q : ℂ) where
  chart : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞
  zero_mem : (0:ℂ)∈chart.target
  param : ℂ → M
  smoothSet : Set ℂ
  isOpen_smoothSet : IsOpen smoothSet
  zero_mem_smoothSet : (0:ℂ)∈smoothSet
  smooth : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ param smoothSet
  center : param 0=δ q
  formula : ∀ x∈chart.source,f x=param (chart x)
  transverse : mfderiv 𝓘(ℝ,ℂ) J param 0 Complex.I∉
    LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ q).toLinearMap
  boundary : ∀ᶠ u : ℝ in 𝓝 0,param (u:ℂ)=δ (boundaryCurve q u)
  unique : ∀ x,f x=δ q → x=chart.symm 0

def interiorHits (f : N → M) (δ : ℂ → M) : Set ℂ :=
  {z | ‖z‖<1 ∧ δ z∈range f}

/-- Maintained original geometry; no next move or final map is an input. -/
structure Position (f : C(N,M)) (δ : ℂ → M) (F : Set ℂ) (q : ℂ) : Prop where
  smooth : ContMDiff I J ∞ f
  immersion : ∀ x,IsDiffImmersionAt I J f x
  proper : IsProperMap f
  normal : ∃ A:Set N,A.Finite ∧ (∀ x∉A,∀ y,f y=f x → y=x) ∧
    ∀ x∈A,DoubleDifferentialData f (f x)
  finite_hits : (interiorHits f δ).Finite
  interior : ∀ p∈interiorHits f δ,p∉F ∧ Nonempty (StartData (I:=I) (J:=J) f δ p)
  exit : Nonempty (ExitData (I:=I) (J:=J) f δ q)

/-- One constructed whole-source proper compactly supported regular step. -/
def RegularStep (P : Set N) (f g : C(N,M)) : Prop :=
  ∃ G : ℝ → C(N,M),
    ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun z:ℝ×N => G z.1 z.2) ∧
    (∀ t x,IsDiffImmersionAt I J (G t) x) ∧
    (∀ t,IsProperMap (G t)) ∧ (∀ x,G 0 x=f x) ∧ (∀ x,G 1 x=g x) ∧
    (∃ K:Set N,IsCompact K ∧ ∀ t x,x∉K → G t x=f x) ∧
    ∀ t x,x∈P → G t x=f x

theorem StartData.center_value {f:N→M} {δ:ℂ→M} {p:ℂ}
    (a:StartData (I:=I) (J:=J) f δ p) : f (a.chart.symm 0)=δ p := by
  have hh := a.formula _ (a.chart.map_target a.zero_mem)
  have he : a.chart (a.chart.symm 0)=0 := a.chart.right_inv a.zero_mem
  exact hh.trans ((congrArg a.param he).trans a.center)

theorem ExitData.center_value {f:N→M} {δ:ℂ→M} {q:ℂ}
    (a:ExitData (I:=I) (J:=J) f δ q) : f (a.chart.symm 0)=δ q := by
  have hh := a.formula _ (a.chart.map_target a.zero_mem)
  have he : a.chart (a.chart.symm 0)=0 := a.chart.right_inv a.zero_mem
  exact hh.trans ((congrArg a.param he).trans a.center)

def StartData.restrict {f:N→M} {δ:ℂ→M} {p:ℂ}
    (a:StartData (I:=I) (J:=J) f δ p) (U:Set N) (hU:IsOpen U)
    (hx:a.chart.symm 0∈U) : StartData (I:=I) (J:=J) f δ p where
  chart := restrictSourceOpen a.chart U hU
  zero_mem := zero_mem_restrictSourceOpen_target a.chart a.zero_mem U hU hx
  param := a.param
  smoothSet := a.smoothSet
  isOpen_smoothSet := a.isOpen_smoothSet
  zero_mem_smoothSet := a.zero_mem_smoothSet
  smooth := a.smooth
  center := a.center
  formula := fun x hx => a.formula x hx.1
  regular := a.regular
  transverse := a.transverse
  unique := a.unique

def ExitData.restrict {f:N→M} {δ:ℂ→M} {q:ℂ}
    (a:ExitData (I:=I) (J:=J) f δ q) (U:Set N) (hU:IsOpen U)
    (hx:a.chart.symm 0∈U) : ExitData (I:=I) (J:=J) f δ q where
  chart := restrictSourceOpen a.chart U hU
  zero_mem := zero_mem_restrictSourceOpen_target a.chart a.zero_mem U hU hx
  param := a.param
  smoothSet := a.smoothSet
  isOpen_smoothSet := a.isOpen_smoothSet
  zero_mem_smoothSet := a.zero_mem_smoothSet
  smooth := a.smooth
  center := a.center
  formula := fun x hx => a.formula x hx.1
  transverse := a.transverse
  boundary := a.boundary
  unique := a.unique

theorem StartData.transfer {f g:N→M} {δ:ℂ→M} {p:ℂ}
    (a:StartData (I:=I) (J:=J) f δ p) (heq:g=ᶠ[𝓝 (a.chart.symm 0)] f)
    (hunique:∀x,g x=δ p → x=a.chart.symm 0) :
    Nonempty (StartData (I:=I) (J:=J) g δ p) := by
  obtain ⟨U,hU,hUopen,hx⟩ := mem_nhds_iff.mp heq
  let b := a.restrict U hUopen hx
  exact ⟨{ chart := b.chart
           zero_mem := b.zero_mem
           param := a.param
           smoothSet := a.smoothSet
           isOpen_smoothSet := a.isOpen_smoothSet
           zero_mem_smoothSet := a.zero_mem_smoothSet
           smooth := a.smooth
           center := a.center
           formula := fun x hx => (hU hx.2).trans (a.formula x hx.1)
           regular := a.regular
           transverse := a.transverse
           unique := hunique }⟩

theorem ExitData.transfer {f g:N→M} {δ:ℂ→M} {q:ℂ}
    (a:ExitData (I:=I) (J:=J) f δ q) (heq:g=ᶠ[𝓝 (a.chart.symm 0)] f)
    (hunique:∀x,g x=δ q → x=a.chart.symm 0) :
    Nonempty (ExitData (I:=I) (J:=J) g δ q) := by
  obtain ⟨U,hU,hUopen,hx⟩ := mem_nhds_iff.mp heq
  let b := a.restrict U hUopen hx
  exact ⟨{ chart := b.chart
           zero_mem := b.zero_mem
           param := a.param
           smoothSet := a.smoothSet
           isOpen_smoothSet := a.isOpen_smoothSet
           zero_mem_smoothSet := a.zero_mem_smoothSet
           smooth := a.smooth
           center := a.center
           formula := fun x hx => (hU hx.2).trans (a.formula x hx.1)
           transverse := a.transverse
           boundary := a.boundary
           unique := hunique }⟩

theorem no_interior_intersections {f:C(N,M)} {δ:ℂ→M}
    (h:interiorHits f δ=∅) : Disjoint (range f) (δ '' ball (0:ℂ) 1) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx⟩ ⟨z,hz,rfl⟩
  have hm:z∈interiorHits f δ := ⟨mem_ball_zero_iff.mp hz,⟨x,hx⟩⟩
  exact (h ▸ hm : z∈(∅:Set ℂ))

end Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
