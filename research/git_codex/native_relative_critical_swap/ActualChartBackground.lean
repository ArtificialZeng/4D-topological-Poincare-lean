import NativeNormalCharts
import NativeBackgroundFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Literal small Morse chart balls in the original W, not an abstract
replacement core. -/
def normalSmallBalls {crit : Finset (CappedCylinder (U:Set P))}
    (chart : ∀p∈crit, MorseNormalChart fiveModel g p) : Set (CappedCylinder (U:Set P)) :=
  ⋃q:{p // p∈crit}, (chart q.1 q.2).χ ''
    {y | morseNorm 5 y<(chart q.1 q.2).r₀}

/-- Actual finite critical charts AND a constructed regular-complement
background, on the SAME original W. This intermediate record does not yet
claim exact model gluing or a critical-value swap. -/
structure NativeChartBackground (U : Opens P)
    (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) where
  crit : Finset (CappedCylinder (U:Set P))
  critical : ∀x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x
  chart : ∀p∈crit, MorseNormalChart fiveModel g p
  radius : ∀p hp, 8*(chart p hp).r₀<(chart p hp).R
  disjoint : ∀p hp q hq, p≠q →
    Disjoint ((chart p hp).χ '' Metric.ball 0 (chart p hp).R')
      ((chart q hq).χ '' Metric.ball 0 (chart q hq).R')
  inStrip : ∀p hp, (chart p hp).χ '' Metric.ball 0 (chart p hp).R'⊆g ⁻¹' Ioo a b
  interior : ∀p hp x, x∈(chart p hp).χ '' Metric.ball 0 (chart p hp).R' →
    nativeModel.IsInteriorPoint x
  regularComplement_compact : IsCompact (g ⁻¹' Icc a b \ normalSmallBalls chart)
  background : NativeRegularBackground U g (g ⁻¹' Icc a b \ normalSmallBalls chart)

/-- Produce the whole finite ORIGINAL chart family and the genuine compact
regular-complement field from original data. No chart, field, flow or
boundaryless whole-W instance is supplied by the caller. -/
theorem exists_original_chart_background (D : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (_hab : a<b)
    (ha : ∀x, g x=a → ¬IsCriticalPointAt nativeModel g x)
    (hb : ∀x, g x=b → ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (NativeChartBackground U g a b) := by
  let W := CappedCylinder (U:Set P)
  have hband : IsCompact (g ⁻¹' Icc a b) :=
    (D.sublevels b).of_isClosed_subset (isClosed_Icc.preimage D.smooth.continuous)
      (fun x hx=>hx.2)
  let A : Set W := {x | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x}
  have hA : A.Finite := D.finite (g ⁻¹' Icc a b) hband
  let crit := hA.toFinset
  have hcrit (x:W) : x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x := by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hx,hc⟩
      exact ⟨⟨lt_of_le_of_ne hx.1 (fun h=>ha x h.symm hc),
        lt_of_le_of_ne hx.2 (fun h=>hb x h hc)⟩,hc⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨hx.1.le,hx.2.le⟩,hc⟩
  obtain ⟨O,hO,hdisj⟩ := hA.t2_separation
  have hex (p:W) (hp:p∈crit) : ∃d : MorseNormalChart fiveModel g p,
      8*d.r₀<d.R ∧ d.χ '' Metric.ball 0 d.R' ⊆ O p ∩ g ⁻¹' Ioo a b ∧
      ∀x∈d.χ '' Metric.ball 0 d.R', nativeModel.IsInteriorPoint x := by
    have hpA : p∈A := (Set.Finite.mem_toFinset hA).mp hp
    obtain ⟨d,_,hdr,hdsub,hdint⟩ := exists_original_native_normal_chart D p
      ((hcrit p).mp hp).2 (O p ∩ g ⁻¹' Ioo a b)
      ((hO p).2.inter (isOpen_Ioo.preimage D.smooth.continuous))
      ⟨(hO p).1,((hcrit p).mp hp).1⟩ 1 zero_lt_one
    exact ⟨d,hdr,hdsub,hdint⟩
  choose chart hchart using hex
  have hclosed : IsCompact (g ⁻¹' Icc a b \ normalSmallBalls chart) := by
    apply hband.diff
    apply isOpen_iUnion
    intro q
    apply (chart q.1 q.2).isOpen_image_of_lt
    linarith [(chart q.1 q.2).hr₀R,(chart q.1 q.2).hRR', (chart q.1 q.2).hr₀]
  have hreg : ∀x∈g ⁻¹' Icc a b \ normalSmallBalls chart,
      ¬IsCriticalPointAt nativeModel g x := by
    rintro x ⟨hx,hnot⟩ hc
    have hxA : x∈A := ⟨hx,hc⟩
    have hxc : x∈crit := (Set.Finite.mem_toFinset hA).mpr hxA
    apply hnot
    exact mem_iUnion.mpr ⟨⟨x,hxc⟩,(chart x hxc).p_mem_image_lt (chart x hxc).hr₀⟩
  obtain ⟨F⟩ := exists_native_regular_background D _ hclosed
    (fun _ hx=>hx.1) hreg hB hT
  refine ⟨{ crit := crit
            critical := hcrit
            chart := chart
            radius := fun p hp=>(hchart p hp).1
            disjoint := ?_
            inStrip := fun p hp=>(hchart p hp).2.1.trans inter_subset_right
            interior := fun p hp=>(hchart p hp).2.2
            regularComplement_compact := hclosed
            background := F }⟩
  intro p hp q hq hpq
  exact (hdisj ((Set.Finite.mem_toFinset hA).mp hp)
    ((Set.Finite.mem_toFinset hA).mp hq) hpq).mono
    ((hchart p hp).2.1.trans inter_subset_left)
    ((hchart q hq).2.1.trans inter_subset_left)

end Poincare4D.NativeRelativeCriticalSwap
