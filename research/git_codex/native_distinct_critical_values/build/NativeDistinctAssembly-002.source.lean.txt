import NativeDistinctFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctAssembly
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctFamilyTargets NativeDistinctFamily
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
variable {D₀ : OriginalMorseData U g f₀ f₁} (A : SpatialFamily D₀)

/-- Literal spatial patch of actual original-g corrections. -/
def assembled (x : CappedCylinder (U:Set P)) : ℝ :=
  if hx : ∃ p,x∈A.K p then A.h hx.choose x else g x

theorem assembled_outside (x : CappedCylinder (U:Set P)) (hx : ¬∃ p,x∈A.K p) :
    assembled A x=g x := by
  unfold assembled
  rw [dif_neg hx]

theorem assembled_eq_unique (p : criticalSet g) (x : CappedCylinder (U:Set P))
    (hu : ∀ q,x∈A.K q→q=p) : assembled A x=A.h p x := by
  unfold assembled
  split_ifs with hx
  · exact congrArg (fun q=>A.h q x) (hu hx.choose hx.choose_spec)
  · exact (A.outside p (fun hp=>hx ⟨p,hp⟩)).symm

/-- Local finiteness and closed supports give a genuinely OPEN complement
of all other supports, including at boundary points of the chosen support. -/
theorem germ_at_support (p : criticalSet g) {x : CappedCylinder (U:Set P)} (hx : x∈A.K p) :
    assembled A=ᶠ[𝓝 x] A.h p := by
  let B : {q : criticalSet g // q≠p}→Set (CappedCylinder (U:Set P)) := fun q=>A.K q.val
  have hloc : LocallyFinite B := A.locallyFinite.comp_injective Subtype.val_injective
  have ho : IsOpen (⋃ q,B q)ᶜ :=
    (hloc.isClosed_iUnion (fun q=>(A.compact q.val).isClosed)).isOpen_compl
  have hxo : x∈(⋃ q,B q)ᶜ := by
    intro hm
    obtain ⟨q,hq⟩ := mem_iUnion.mp hm
    have hd : Disjoint (A.K p) (A.K q.val) := A.disjoint (Ne.symm q.property)
    exact Set.disjoint_left.mp hd hx hq
  filter_upwards [ho.mem_nhds hxo] with y hy
  apply assembled_eq_unique A p y
  intro q hq
  by_contra hne
  exact hy (mem_iUnion.mpr ⟨⟨q,hne⟩,hq⟩)

theorem union_closed : IsClosed (⋃ p,A.K p) :=
  A.locallyFinite.isClosed_iUnion (fun p=>(A.compact p).isClosed)

theorem germ_outside {x : CappedCylinder (U:Set P)} (hx : ¬∃ p,x∈A.K p) :
    assembled A=ᶠ[𝓝 x] g := by
  have hxo : x∈(⋃ p,A.K p)ᶜ := fun hm=>hx (mem_iUnion.mp hm)
  filter_upwards [(union_closed A).isOpen_compl.mem_nhds hxo] with y hy
  exact assembled_outside A y (fun hm=>hy (mem_iUnion.mpr hm))

/-- Every point has an actual old-function or single-shift germ. -/
theorem assembled_germ (x : CappedCylinder (U:Set P)) :
    (assembled A=ᶠ[𝓝 x] g) ∨ ∃ p,assembled A=ᶠ[𝓝 x] A.h p := by
  by_cases hx : ∃ p,x∈A.K p
  · obtain ⟨p,hp⟩ := hx
    exact Or.inr ⟨p,germ_at_support A p hp⟩
  · exact Or.inl (germ_outside A hx)

theorem assembled_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (assembled A) := by
  intro x
  rcases assembled_germ A x with H | ⟨p,H⟩
  · exact D₀.smooth.contMDiffAt.congr_of_eventuallyEq H
  · exact (A.data p).smooth.contMDiffAt.congr_of_eventuallyEq H

theorem assembled_critical (x : CappedCylinder (U:Set P)) :
    IsCriticalPointAt nativeModel (assembled A) x ↔ IsCriticalPointAt nativeModel g x := by
  rcases assembled_germ A x with H | ⟨p,H⟩
  · exact MonotoneShift.isCriticalPointAt_congr_nhds H
  · exact (MonotoneShift.isCriticalPointAt_congr_nhds H).trans ((A.preserved p).critical x)

theorem assembled_index (x : CappedCylinder (U:Set P)) (hx : IsCriticalPointAt nativeModel g x) :
    morseIndex nativeModel (assembled A) x=morseIndex nativeModel g x := by
  rcases assembled_germ A x with H | ⟨p,H⟩
  · exact MonotoneShift.morseIndex_congr_nhds H
  · exact (MonotoneShift.morseIndex_congr_nhds H).trans ((A.preserved p).index x hx)

theorem assembled_morse (x : CappedCylinder (U:Set P)) (hx : IsCriticalPointAt nativeModel (assembled A) x) :
    IsNondegenerateCriticalPointAt nativeModel (assembled A) x := by
  rcases assembled_germ A x with H | ⟨p,H⟩
  · exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds H).mpr
      (D₀.morse x ((MonotoneShift.isCriticalPointAt_congr_nhds H).mp hx))
  · exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds H).mpr
      ((A.data p).morse x ((MonotoneShift.isCriticalPointAt_congr_nhds H).mp hx))

theorem assembled_small (x : CappedCylinder (U:Set P)) : |assembled A x-g x|<(1:ℝ)/2 := by
  unfold assembled
  split_ifs with hx
  · exact A.small hx.choose x
  · norm_num

theorem assembled_sublevels (c : ℝ) : IsCompact {x | assembled A x≤c} := by
  apply (D₀.sublevels (c+1/2)).of_isClosed_subset
    (isClosed_Iic.preimage (assembled_smooth A).continuous)
  intro x hx
  change assembled A x≤c at hx
  have H := (abs_lt.mp (assembled_small A x)).1
  change g x≤c+1/2
  linarith

theorem assembled_proper : IsProperMap (assembled A) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(assembled_smooth A).continuous,?_⟩
  intro L hL
  obtain ⟨c,hc⟩ := hL.bddAbove
  exact (assembled_sublevels A c).of_isClosed_subset
    (hL.isClosed.preimage (assembled_smooth A).continuous) (fun x hx=>hc hx)

def endOpen : Set (CappedCylinder (U:Set P)) := (⋃ p,A.K p)ᶜ

theorem endOpen_open : IsOpen (endOpen A) := (union_closed A).isOpen_compl

theorem ends_in_open : range (bottom (U:Set P))∪range (top (U:Set P)) ⊆ endOpen A := by
  intro x hx hm
  obtain ⟨p,hp⟩ := mem_iUnion.mp hm
  exact ActualNativeCriticalValueShift.interior_support_avoids_ends (A.interior p) x hx hp

theorem eqOn_endOpen : EqOn (assembled A) g (endOpen A) := by
  intro x hx
  exact assembled_outside A x (fun hm=>hx (mem_iUnion.mpr hm))

/-- SAME literal record and end functions. Product neighbourhoods are
intersected with ONE true open complement of a locally finite closed union. -/
def assembledData : OriginalMorseData U (assembled A) f₀ f₁ where
  smooth := assembled_smooth A
  proper := assembled_proper A
  sublevels := assembled_sublevels A
  morse := assembled_morse A
  finite := fun L hL=>(D₀.finite L hL).subset (fun x hx=>⟨hx.1,(assembled_critical A x).mp hx.2⟩)
  bottom_smooth := D₀.bottom_smooth
  bottom_proper := D₀.bottom_proper
  bottom_morse := D₀.bottom_morse
  top_smooth := D₀.top_smooth
  top_proper := D₀.top_proper
  top_morse := D₀.top_morse
  neighborhood := D₀.neighborhood
  neighborhood_open := D₀.neighborhood_open
  boundary_in := D₀.boundary_in
  noncritical := fun x hx hc=>D₀.noncritical x hx ((assembled_critical A x).mp hc)
  bottom_neighborhood := D₀.bottom_neighborhood∩endOpen A
  top_neighborhood := D₀.top_neighborhood∩endOpen A
  bottom_open := D₀.bottom_open.inter (endOpen_open A)
  top_open := D₀.top_open.inter (endOpen_open A)
  bottom_in := fun x hx=>⟨D₀.bottom_in hx,ends_in_open A (Or.inl hx)⟩
  top_in := fun x hx=>⟨D₀.top_in hx,ends_in_open A (Or.inr hx)⟩
  bottom_form := fun x hx=>(eqOn_endOpen A hx.2).trans (D₀.bottom_form hx.1)
  top_form := fun x hx=>(eqOn_endOpen A hx.2).trans (D₀.top_form hx.1)

theorem assembled_on_centre (p : criticalSet g) : assembled A p.val=A.h p p.val :=
  (germ_at_support A p (A.centre p)).eq_of_nhds

theorem assembled_injective : InjOn (assembled A) (criticalSet g) := by
  intro x hx y hy he
  have hh : A.h ⟨x,hx⟩ x=A.h ⟨y,hy⟩ y := by
    rw [←assembled_on_centre A ⟨x,hx⟩,←assembled_on_centre A ⟨y,hy⟩]
    exact he
  exact congrArg Subtype.val (A.values hh)

/-- TRUE CP3 raw Final. The actual countable spatial family is constructed
internally; no finite-set or desired-assembly success premise is added. -/
theorem nativeDistinctCriticalValuesTarget_holds :
    nativeDistinctCriticalValuesTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro _resident D₀
  obtain ⟨A⟩ := nativeSpatialFamilyTarget_holds D₀
  exact ⟨assembled A,assembledData A,
    ⟨assembled_critical A,assembled_index A,endOpen A,endOpen_open A,ends_in_open A,eqOn_endOpen A⟩,
    assembled_small A,assembled_injective A⟩

#print axioms nativeDistinctCriticalValuesTarget_holds
end Poincare4D.NativeDistinctAssembly
