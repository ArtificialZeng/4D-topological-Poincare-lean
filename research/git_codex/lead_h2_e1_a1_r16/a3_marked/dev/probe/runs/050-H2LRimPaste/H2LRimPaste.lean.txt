import H2LRimModel

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L

section Model
variable {F A : Type} [TopologicalSpace F] [TopologicalSpace A] [T2Space A]

def ridgeRimPush (r : ℝ) (bump : F → unitInterval)
    (z : unitInterval × (F × (ℝ × ℝ))) : F × (ℝ × ℝ) :=
  (z.2.1,slabRimPush r (z.1*bump z.2.1,z.2.2))

private theorem ridgeRimPush_continuous (r : ℝ) {bump : F → unitInterval} (h : Continuous bump) :
    Continuous (ridgeRimPush r bump) :=
  (continuous_fst.comp continuous_snd).prodMk
    ((slabRimPush_continuous r).comp ((continuous_fst.mul
      (h.comp (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))

/-- Coordinate motion for a slab attachment rim, with tangential cutoff.
The cutoff can have a plateau on a compact part of the rim. -/
def slabRimChartMotion (e : OpenPartialHomeomorph A (F × (ℝ × ℝ)))
    {r : ℝ} (hr : 0 < r) {K : Set F} (hK : IsCompact K)
    (hbox : ridgeChamferBox (4*r) K ⊆ e.target) {bump : F → unitInterval}
    (hc : Continuous bump) (hzero : ∀ x ∉ K, bump x = 0) : ChartMotion e where
  support := ridgeChamferBox (4*r) K
  compact := ridgeChamferBox_compact hK
  support_in := hbox
  move := ⟨ridgeRimPush r bump,ridgeRimPush_continuous r hc⟩
  start := fun p => by simp [ridgeRimPush]
  injective := fun t => by
    rintro ⟨x,p⟩ ⟨y,q⟩ h
    have he : x = y := congrArg Prod.fst h
    subst y
    have hp : p = q := slabRimPush_injective hr (t*bump x) (congrArg Prod.snd h)
    exact Prod.ext rfl hp
  fixed := fun t p h => by
    by_cases hKp : p.1 ∈ K
    · have hout : 8*r ≤ |p.2.1| ∨ 8*r ≤ |p.2.2| := by
        by_contra! hn
        exact h ⟨hKp,⟨⟨by linarith [neg_le_abs p.2.1],by linarith [le_abs_self p.2.1]⟩,
          ⟨by linarith [neg_le_abs p.2.2],by linarith [le_abs_self p.2.2]⟩⟩⟩
      exact Prod.ext rfl (slabRimPush_fixed hr _ _ hout)
    · simp [ridgeRimPush,hzero p.1 hKp]

variable {e : OpenPartialHomeomorph A (F × (ℝ × ℝ))}
  {r : ℝ} (hr : 0 < r) {K : Set F} (hK : IsCompact K)
  (hbox : ridgeChamferBox (4*r) K ⊆ e.target) {bump : F → unitInterval}
  (hc : Continuous bump) (hzero : ∀ x ∉ K, bump x = 0)

/-- The actual chart image is checked in the cutoff plateau. Input points
outside the local chart cannot enter it under the pasted motion. -/
theorem slabRimChart_image (C : Set A)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ (e x).2 ∈ rimBefore)
    (x : A) (hx : x ∈ e.source) (hplateau : bump (e x).1 = 1)
    (hsmall : (e x).2 ∈ rimSquare r) :
    x ∈ (fun p => (slabRimChartMotion e hr hK hbox hc hzero).paste (1,p)) '' C ↔
      (e x).2 ∈ rimAfter := by
  let M := slabRimChartMotion e hr hK hbox hc hzero
  have hread : e '' (C ∩ e.source) = {z ∈ e.target | z.2 ∈ rimBefore} := by
    ext z
    constructor
    · rintro ⟨y,⟨hyC,hys⟩,rfl⟩
      exact ⟨e.map_source hys,(hC y hys).1 hyC⟩
    · rintro ⟨hzt,hzr⟩
      have hys := e.map_target hzt
      have he := e.right_inv hzt
      exact ⟨e.symm z,⟨(hC _ hys).2 (he.symm ▸ hzr),hys⟩,he⟩
  have hmove : e x ∈ (fun z => M.move (1,z)) '' {z ∈ e.target | z.2 ∈ rimBefore} ↔
      (e x).2 ∈ rimAfter := by
    constructor
    · rintro ⟨z,hz,he⟩
      have h₁ := congrArg (fun p : F × (ℝ × ℝ) => p.1) he
      change z.1 = (e x).1 at h₁
      have h₂ : slabRimPush r (1,z.2) = (e x).2 := by
        have h₂ := congrArg Prod.snd he
        change slabRimPush r (1*bump z.1,z.2) = (e x).2 at h₂
        simpa only [h₁,hplateau,mul_one] using h₂
      have hI : (e x).2 ∈ ((fun p => slabRimPush r (1,p)) '' rimBefore) ∩ rimSquare r :=
        ⟨⟨z.2,hz.2,h₂⟩,hsmall⟩
      rw [slabRimPush_local_image hr] at hI
      exact hI.1
    · intro hR
      have hh : (e x).2 ∈ ((fun p => slabRimPush r (1,p)) '' rimBefore) ∩ rimSquare r := by
        rw [slabRimPush_local_image hr]
        exact ⟨hR,hsmall⟩
      obtain ⟨⟨p,hp,he⟩,_⟩ := hh
      let z : F × (ℝ × ℝ) := ((e x).1,p)
      have hz : M.move (1,z) = e x := by
        refine Prod.ext rfl ?_
        change slabRimPush r (1*bump (e x).1,p) = (e x).2
        simpa only [hplateau,mul_one] using he
      have hzt : z ∈ e.target := by
        by_contra hh
        have hf := M.fixed 1 z (fun h => hh (M.support_in h))
        exact hh ((hf.symm.trans hz).symm ▸ e.map_source hx)
      exact ⟨z,⟨hzt,hp⟩,hz⟩
  rw [← hread,← M.paste_image_in_chart 1 C] at hmove
  constructor
  · intro h
    exact hmove.1 ⟨x,⟨h,hx⟩,rfl⟩
  · intro h
    obtain ⟨y,⟨hy,hys⟩,he⟩ := hmove.2 h
    exact e.injOn hys hx he ▸ hy

/-- A slab can meet the support. It suffices that inside the support it
occupies the prescribed fixed sector of the model. -/
theorem slabRimChart_paste_fixed {x : A}
    (hfix : x ∈ (slabRimChartMotion e hr hK hbox hc hzero).cylinderSupport →
      0 ≤ (e x).2.1 ∧ (e x).2.2 ≤ 0) (t : unitInterval) :
    (slabRimChartMotion e hr hK hbox hc hzero).paste (t,x) = x := by
  let M := slabRimChartMotion e hr hK hbox hc hzero
  change M.pasteFun (t,x) = x
  by_cases hx : x ∈ M.cylinderSupport
  · have hxs := M.cylinderSupport_in hx
    have hf := hfix hx
    have he : M.move (t,e x) = e x := Prod.ext rfl (slabRimPush_fixes_slab hr.le _ _ hf.1 hf.2)
    rw [M.paste_on_chart t hxs,he,e.left_inv hxs]
  · exact M.paste_off_support t hx

end Model

section Actual
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}
variable {F : Type} [TopologicalSpace F]

/-- Feed the pasted rim correction into the shared frozen push. Slabs
are fixed wherever they occur, including along their attachment rim. -/
def slabRimPreservingMotion {e : OpenPartialHomeomorph (W U) (F × (ℝ × ℝ))}
    {r : ℝ} (hr : 0 < r) {K : Set F} (hK : IsCompact K)
    (hbox : ridgeChamferBox (4*r) K ⊆ e.target) {bump : F → unitInterval}
    (hc : Continuous bump) (hzero : ∀ x ∉ K, bump x = 0)
    (hphysical : (slabRimChartMotion e hr hK hbox hc hzero).cylinderSupport ⊆
      range (boundaryCollar U).map)
    (hslabs : ∀ x ∈ ((canonicalSlabs O B X).Yslabs i).carrier ∪
      ((canonicalSlabs O B X).Qslabs i).carrier,
      x ∈ (slabRimChartMotion e hr hK hbox hc hzero).cylinderSupport →
      0 ≤ (e x).2.1 ∧ (e x).2.2 ≤ 0) : SlabPreservingMotion O B X i where
  move := (slabRimChartMotion e hr hK hbox hc hzero).paste
  start := (slabRimChartMotion e hr hK hbox hc hzero).paste_start
  injective := (slabRimChartMotion e hr hK hbox hc hzero).paste_injective
  off_collar := fun t _ hx =>
    (slabRimChartMotion e hr hK hbox hc hzero).paste_off_support t (fun h => hx (hphysical h))
  on_slabs := fun t x hx => slabRimChart_paste_fixed hr hK hbox hc hzero (hslabs x hx) t

end Actual
end Poincare4D.H2L
