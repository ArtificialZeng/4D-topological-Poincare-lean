import H2LChamferSupport
import H2LReshape

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L

section Paste
variable {A E : Type} [TopologicalSpace A] [T2Space A] [TopologicalSpace E]

/-- Coordinate data for an ambient motion with all its movement in a
compact subset of the chart target. -/
structure ChartMotion (e : OpenPartialHomeomorph A E) where
  support : Set E
  compact : IsCompact support
  support_in : support ⊆ e.target
  move : C(unitInterval × E,E)
  start : ∀ x, move (0,x) = x
  injective : ∀ t, Function.Injective (fun x => move (t,x))
  fixed : ∀ t x, x ∉ support → move (t,x) = x

namespace ChartMotion
variable {e : OpenPartialHomeomorph A E} (M : ChartMotion e)

theorem mem_support_iff (t : unitInterval) (x : E) :
    M.move (t,x) ∈ M.support ↔ x ∈ M.support := by
  by_cases hx : x ∈ M.support
  · refine ⟨fun _ => hx,fun _ => ?_⟩
    by_contra hyp
    have he : M.move (t,x) = x := M.injective t (M.fixed t (M.move (t,x)) hyp)
    exact hyp (he.symm ▸ hx)
  · rw [M.fixed t x hx]

theorem maps_target (t : unitInterval) : MapsTo (fun x => M.move (t,x)) e.target e.target := by
  intro x hx
  change M.move (t,x) ∈ e.target
  by_cases h : x ∈ M.support
  · exact M.support_in ((M.mem_support_iff t x).2 h)
  · rwa [M.fixed t x h]

def cylinderSupport : Set A := e.symm '' M.support

theorem cylinderSupport_in : M.cylinderSupport ⊆ e.source :=
  image_subset_iff.mpr (fun _ h => e.map_target (M.support_in h))

theorem cylinderSupport_compact : IsCompact M.cylinderSupport :=
  M.compact.image_of_continuousOn (e.symm.continuousOn.mono M.support_in)

theorem mem_cylinderSupport_iff {x : A} (hx : x ∈ e.source) :
    x ∈ M.cylinderSupport ↔ e x ∈ M.support := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [e.right_inv (M.support_in hp)]
  · intro hp
    exact ⟨e x,hp,e.left_inv hx⟩

def pasteFun : unitInterval × A → A := by
  classical
  exact fun p => if p.2 ∈ e.source then e.symm (M.move (p.1,e p.2)) else p.2

theorem paste_on_chart (t : unitInterval) {x : A} (hx : x ∈ e.source) :
    M.pasteFun (t,x) = e.symm (M.move (t,e x)) := by simp [pasteFun,hx]

theorem paste_off_support (t : unitInterval) {x : A} (hx : x ∉ M.cylinderSupport) :
    M.pasteFun (t,x) = x := by
  by_cases he : x ∈ e.source
  · rw [M.paste_on_chart t he,M.fixed t _ (fun h => hx ((M.mem_cylinderSupport_iff he).2 h)),
      e.left_inv he]
  · simp [pasteFun,he]

theorem paste_mem_source_iff (t : unitInterval) (x : A) :
    M.pasteFun (t,x) ∈ e.source ↔ x ∈ e.source := by
  by_cases hx : x ∈ e.source
  · rw [M.paste_on_chart t hx]
    exact ⟨fun _ => hx,fun _ => e.map_target (M.maps_target t (e.map_source hx))⟩
  · rw [M.paste_off_support t (fun h => hx (M.cylinderSupport_in h))]

theorem paste_injective (t : unitInterval) : Injective (fun x => M.pasteFun (t,x)) := by
  intro x y h
  change M.pasteFun (t,x) = M.pasteFun (t,y) at h
  by_cases hx : x ∈ e.source
  · have hy : y ∈ e.source := (M.paste_mem_source_iff t y).1
      (h ▸ (M.paste_mem_source_iff t x).2 hx)
    rw [M.paste_on_chart t hx,M.paste_on_chart t hy] at h
    have h' := e.symm.injOn (M.maps_target t (e.map_source hx))
      (M.maps_target t (e.map_source hy)) h
    exact e.injOn hx hy (M.injective t h')
  · have hy : y ∉ e.source := fun hy => hx ((M.paste_mem_source_iff t x).1
      (h.symm ▸ (M.paste_mem_source_iff t y).2 hy))
    rwa [M.paste_off_support t (fun h => hx (M.cylinderSupport_in h)),
      M.paste_off_support t (fun h => hy (M.cylinderSupport_in h))] at h

theorem paste_continuous : Continuous M.pasteFun := by
  let V : Set (unitInterval × A) := Prod.snd ⁻¹' e.source
  let J : Set (unitInterval × A) := Prod.snd ⁻¹' M.cylinderSupportᶜ
  have hV : IsOpen V := e.open_source.preimage continuous_snd
  have hJ : IsOpen J := M.cylinderSupport_compact.isClosed.isOpen_compl.preimage continuous_snd
  have hVJ : V ∪ J = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.2 ∈ e.source
    · exact Or.inl h
    · exact Or.inr (fun h' => h (M.cylinderSupport_in h'))
  rw [← continuousOn_univ,← hVJ,continuousOn_union_iff_of_isOpen hV hJ]
  constructor
  · have he : ContinuousOn (fun p : unitInterval × A => e p.2) V :=
      e.continuousOn.comp continuous_snd.continuousOn (fun _ h => h)
    have hm : ContinuousOn (fun p : unitInterval × A => M.move (p.1,e p.2)) V :=
      M.move.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk he)
    apply (e.symm.continuousOn.comp hm (fun p h => M.maps_target p.1 (e.map_source h))).congr
    exact fun p h => M.paste_on_chart p.1 h
  · exact continuous_snd.continuousOn.congr (fun p h => M.paste_off_support p.1 h)

def paste : C(unitInterval × A,A) := ⟨M.pasteFun,M.paste_continuous⟩

@[simp] theorem paste_start (x : A) : M.paste (0,x) = x := by
  change M.pasteFun (0,x) = x
  by_cases h : x ∈ e.source
  · rw [M.paste_on_chart 0 h,M.start,e.left_inv h]
  · exact M.paste_off_support 0 (fun h' => h (M.cylinderSupport_in h'))

/-- The restriction to any subset of the chart sees the same model image.
This includes the intersection with the original carrier. -/
theorem paste_image_in_chart (t : unitInterval) (C : Set A) :
    e '' (((fun x => M.paste (t,x)) '' C) ∩ e.source) =
      (fun p => M.move (t,p)) '' (e '' (C ∩ e.source)) := by
  ext z
  constructor
  · rintro ⟨y,⟨⟨x,hx,rfl⟩,hy⟩,rfl⟩
    have hxs := (M.paste_mem_source_iff t x).1 hy
    refine ⟨e x,⟨x,⟨hx,hxs⟩,rfl⟩,?_⟩
    change _ = e (M.pasteFun (t,x))
    rw [M.paste_on_chart t hxs,e.right_inv (M.maps_target t (e.map_source hxs))]
  · rintro ⟨p,⟨x,⟨hx,hxs⟩,rfl⟩,rfl⟩
    refine ⟨M.paste (t,x),⟨⟨x,hx,rfl⟩,(M.paste_mem_source_iff t x).2 hxs⟩,?_⟩
    change e (M.pasteFun (t,x)) = _
    rw [M.paste_on_chart t hxs,e.right_inv (M.maps_target t (e.map_source hxs))]

end ChartMotion
end Paste

section Specialize
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}
variable {F : Type} [TopologicalSpace F]

/-- Paste a local ridge motion in the fixed physical collar, away from
all four literal slabs. One map then changes the three carriers. -/
def slabPreservingChartMotion {e : OpenPartialHomeomorph (W U) (F × (ℝ × ℝ))}
    (M : ChartMotion e) (hcollar : M.cylinderSupport ⊆ range (boundaryCollar U).map)
    (hslabs : Disjoint M.cylinderSupport
      (((canonicalSlabs O B X).Yslabs i).carrier ∪ ((canonicalSlabs O B X).Qslabs i).carrier)) :
    SlabPreservingMotion O B X i where
  move := M.paste
  start := M.paste_start
  injective := M.paste_injective
  off_collar := fun t _ hx => M.paste_off_support t (fun h => hx (hcollar h))
  on_slabs := fun t _ hx => M.paste_off_support t (fun h => disjoint_left.1 hslabs h hx)

def ridgeChartMotion (e : OpenPartialHomeomorph (W U) (F × (ℝ × ℝ)))
    {ε : ℝ} (hε : 0 < ε) {K : Set F} (hK : IsCompact K)
    (hbox : ridgeChamferBox ε K ⊆ e.target) {bump : F → unitInterval}
    (hc : Continuous bump) (hzero : ∀ x ∉ K, bump x = 0) : ChartMotion e where
  support := ridgeChamferBox ε K
  compact := ridgeChamferBox_compact hK
  support_in := hbox
  move := ⟨ridgeChamferPush ε bump,ridgeChamferPush_continuous ε hc⟩
  start := ridgeChamferPush_start ε bump
  injective := ridgeChamferPush_injective ε bump
  fixed := ridgeChamferPush_fixed hε hzero

end Specialize
end Poincare4D.H2L
