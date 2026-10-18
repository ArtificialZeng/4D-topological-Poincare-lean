import Poincare4D.FiniteOrientationTransitions

/-! The actual physical local/outside/seam charts cover precisely the
complement of the entire literal finite plumbing boundary, also for n=0. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteOrientationTransitions
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingSeam
open FiniteNormalGerms
variable {n : ℕ}

def sourceAtPort (a : Torus) (ha : ‖(a.2 : Plane)‖ < normalRadius) : Source :=
  ⟨((a.1 : Plane), (a.2 : Plane)), by
    change portRadius - width < ‖(a.1 : Plane)‖ ∧
      ‖(a.1 : Plane)‖ < portRadius + width ∧ _
    rw [mem_sphere_zero_iff_norm.mp a.1.property]
    exact ⟨by norm_num [width], by norm_num [width], ha⟩⟩

theorem finiteSeamMap_port (sign : Fin n → Bool) (k : Fin n) (b : Bool)
    (a : Torus) (ha : ‖(a.2 : Plane)‖ < normalRadius) :
    finiteSeamMap sign (k,b) (sourceAtPort a ha) =
      FiniteKinkPlumbing.localInclusion sign k (localPorts (sign k) (b,a)) := by
  have hl : sourceAtPort a ha ∈ lowPiece :=
    (mem_sphere_zero_iff_norm.mp a.1.property).le
  rw [finiteSeamMap_low sign (k,b) ⟨_,hl⟩]
  cases b <;> rfl

theorem localChart_not_mem_boundary (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalPlumbingInteriorCharts.localSource) :
    localChart sign k p ∉ FiniteKinkBoundary.boundarySet sign := by
  change FiniteKinkPlumbing.localInclusion sign k
    (GlobalPlumbingInteriorCharts.localLift (sign k) p) ∉ _
  rw [FiniteKinkBoundary.localInclusion_mem_iff]
  change ¬ ¬ GlobalPlumbingInteriorCharts.localLift (sign k) p ∈
    GlobalPlumbingInterior.localGood (sign k)
  apply not_not.mpr
  change _ < normalRadius ∨ _ < normalRadius
  rw [GlobalPlumbingInteriorCharts.realization_localLift]
  exact p.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

theorem outsideChart_not_mem_boundary (sign : Fin n → Bool) (p : outsideSource n) :
    outsideChart sign p ∉ FiniteKinkBoundary.boundarySet sign := by
  change FiniteKinkPlumbing.outsideInclusion sign (outsideLift p) ∉ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff]
  change ¬ ¬ (‖(p : Ambient).1‖ < FiniteKinkPorts.outerRadius n ∧
    ‖(p : Ambient).2‖ < normalRadius)
  exact not_not.mpr ⟨p.2.1.1, p.2.2⟩

theorem finiteSeamMap_not_mem_boundary (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n)
    (p : Source) : finiteSeamMap sign a p ∉ FiniteKinkBoundary.boundarySet sign := by
  by_cases hl : p ∈ lowPiece
  · rw [finiteSeamMap_low sign a ⟨p,hl⟩, FiniteKinkBoundary.localInclusion_mem_iff]
    change ¬ ¬ tubeMap (sign a.1) a.2 (lowTube ⟨p,hl⟩) ∈
      GlobalPlumbingInterior.localGood (sign a.1)
    apply not_not.mpr
    change _ < normalRadius ∨ _ < normalRadius
    rw [tubeMap_realization]
    cases a.2
    · exact Or.inr p.2.2.2
    · exact Or.inl (by simpa [lowTube] using p.2.2.2)
  · rw [finiteSeamMap_high sign a ⟨p,not_low_mem_high hl⟩,
      FiniteKinkBoundary.outsideInclusion_mem_iff]
    change ¬ ¬ (‖FiniteKinkGeneratorTubes.translation a.1
      ((highOutside a.2 ⟨p,not_low_mem_high hl⟩).1 : Plane)‖ < FiniteKinkPorts.outerRadius n ∧
      ‖(p : Ambient).2‖ < normalRadius)
    exact not_not.mpr ⟨FiniteKinkGeneratorTubes.translation_norm_lt_outer a.1
      (highOutside_mem_corridor a.2 _), p.2.2.2⟩

theorem chartMap_not_mem_boundary (sign : Fin n → Bool) (i : ChartIndex n) (p : sourceSet i) :
    chartMap sign i p ∉ FiniteKinkBoundary.boundarySet sign := by
  cases i with
  | localPiece k => exact localChart_not_mem_boundary sign k p
  | outside => exact outsideChart_not_mem_boundary sign p
  | seam a => exact finiteSeamMap_not_mem_boundary sign a p

theorem localGood_covered (sign : Fin n → Bool) (k : Fin n) (p : LocalPatch (sign k))
    (hp : p ∈ GlobalPlumbingInterior.localGood (sign k)) :
    ∃ i : ChartIndex n, FiniteKinkPlumbing.localInclusion sign k p ∈ range (chartMap sign i) := by
  rcases GlobalPlumbingInteriorAtlas.localGood_region_or_port (sign k) p hp with
    hc | ⟨b,a,ha,rfl⟩
  · have hm : p ∈ range (GlobalPlumbingInteriorCharts.localLift (sign k)) := by
      rw [GlobalPlumbingInteriorCharts.range_localLift]
      exact hc
    obtain ⟨q,rfl⟩ := hm
    exact ⟨.localPiece k, q, rfl⟩
  · exact ⟨.seam (k,b), sourceAtPort a ha, finiteSeamMap_port sign k b a ha⟩

theorem outsideGood_covered (sign : Fin n → Bool) (p : FiniteKinkPorts.Outside n)
    (hp : p ∈ FiniteKinkBoundary.outsideGood) :
    ∃ i : ChartIndex n, FiniteKinkPlumbing.outsideInclusion sign p ∈ range (chartMap sign i) := by
  by_cases hport : p ∈ range (FiniteKinkPorts.outsidePort (n := n))
  · obtain ⟨⟨⟨k,b⟩,a⟩,rfl⟩ := hport
    have ha : ‖(a.2 : Plane)‖ < normalRadius := hp.2
    refine ⟨.seam (k,b), sourceAtPort a ha, ?_⟩
    exact (finiteSeamMap_port sign k b a ha).trans (FiniteKinkPlumbing.port_coherence sign ⟨(k,b),a⟩)
  · have hc : p ∈ outsideRegion n :=
      ⟨FiniteKinkAtlas.freeBase_of_away p hp.1 hport, hp.2⟩
    rw [← range_outsideLift] at hc
    obtain ⟨q,rfl⟩ := hc
    exact ⟨.outside, q, rfl⟩

/-- Every literal interior point is covered, including representatives on
each actual gluing seam. There is no positive-kink-count hypothesis. -/
theorem exists_chartMap (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign)
    (hx : x ∉ FiniteKinkBoundary.boundarySet sign) :
    ∃ i : ChartIndex n, x ∈ range (chartMap sign i) := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p =>
      have hp : p.2 ∈ GlobalPlumbingInterior.localGood (sign p.1) := by
        have he := (FiniteKinkBoundary.localsInclusion_mem_iff sign p).not.mp hx
        exact Classical.not_not.mp he
      exact localGood_covered sign p.1 p.2 hp
    | inr p =>
      have hp : p ∈ FiniteKinkBoundary.outsideGood := by
        have he := (FiniteKinkBoundary.outsideInclusion_mem_iff sign p).not.mp hx
        exact Classical.not_not.mp he
      exact outsideGood_covered sign p hp

/-- These actual open physical charts cover exactly the full intrinsic
interior of the finite plumbing quotient. -/
theorem union_chartMap_ranges (sign : Fin n → Bool) :
    (⋃ i : ChartIndex n, range (chartMap sign i)) = (FiniteKinkBoundary.boundarySet sign)ᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,p,rfl⟩ := mem_iUnion.mp hx
    exact chartMap_not_mem_boundary sign i p
  · intro hx
    obtain ⟨i,hi⟩ := exists_chartMap sign x hx
    exact mem_iUnion.mpr ⟨i,hi⟩

end Poincare4D.FiniteOrientationTransitions
