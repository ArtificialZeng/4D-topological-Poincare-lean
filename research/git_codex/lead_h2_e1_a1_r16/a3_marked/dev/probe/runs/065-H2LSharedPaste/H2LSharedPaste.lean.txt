import H2LSharedPush
import H2LSharedActual

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport DifferentialGeometry.Topology

section Model
variable {A F : Type} [TopologicalSpace A] [T2Space A] [TopologicalSpace F]

def ridgeSharedPush {r : ℝ} (hr : 0 < r) (bump : F → unitInterval)
    (z : unitInterval × (F × (ℝ × ℝ))) : F × (ℝ × ℝ) :=
  (z.2.1,sharedCutPush hr (z.1*bump z.2.1,z.2.2))

def sharedChartMotion (e : OpenPartialHomeomorph A (F × (ℝ × ℝ)))
    {r : ℝ} (hr : 0 < r) {K : Set F} (hK : IsCompact K)
    (hbox : ridgeChamferBox (4*r) K ⊆ e.target) {bump : F → unitInterval}
    (hc : Continuous bump) (hzero : ∀ x ∉ K, bump x = 0) : ChartMotion e where
  support := ridgeChamferBox (4*r) K
  compact := ridgeChamferBox_compact hK
  support_in := hbox
  move := ⟨ridgeSharedPush hr bump, (continuous_fst.comp continuous_snd).prodMk
    ((sharedCutPush_continuous hr).comp ((continuous_fst.mul
      (hc.comp (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))⟩
  start := fun p => by
    change ridgeSharedPush hr bump (0,p) = p
    simp [ridgeSharedPush]
  injective := fun t => by
    rintro ⟨x,p⟩ ⟨y,q⟩ h
    have he : x = y := congrArg Prod.fst h
    subst y
    exact Prod.ext rfl (sharedCutPush_injective hr (t*bump x) (congrArg Prod.snd h))
  fixed := fun t p h => by
    change ridgeSharedPush hr bump (t,p) = p
    by_cases hKp : p.1 ∈ K
    · have hout : 8*r ≤ |p.2.1| ∨ 8*r ≤ |p.2.2| := by
        by_contra! hn
        exact h ⟨hKp,⟨⟨by linarith [neg_le_abs p.2.1],by linarith [le_abs_self p.2.1]⟩,
          ⟨by linarith [neg_le_abs p.2.2],by linarith [le_abs_self p.2.2]⟩⟩⟩
      exact Prod.ext rfl (sharedCutPush_fixed hr _ _ hout)
    · simp [ridgeSharedPush,hzero p.1 hKp]

/-- The exact local shared-cut image after moving the ambient chart.
It applies twice to the same motion, once for each side of the cut. -/
theorem sharedChart_image {e : OpenPartialHomeomorph A (F × (ℝ × ℝ))}
    {r : ℝ} (hr : 0 < r) {K : Set F} (hK : IsCompact K)
    (hbox : ridgeChamferBox (4*r) K ⊆ e.target) {bump : F → unitInterval}
    (hc : Continuous bump) (hzero : ∀ x ∉ K, bump x = 0) (s : Bool) (C : Set A)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ (e x).2 ∈ sharedHalf s)
    (x : A) (hx : x ∈ e.source) (hplateau : bump (e x).1 = 1) (hsmall : (e x).2 ∈ rimSquare r) :
    x ∈ (fun p => (sharedChartMotion e hr hK hbox hc hzero).paste (1,p)) '' C ↔
      (e x).2 ∈ sharedRounded r s := by
  let M := sharedChartMotion e hr hK hbox hc hzero
  have hread : e '' (C ∩ e.source) = {z ∈ e.target | z.2 ∈ sharedHalf s} := by
    ext z
    constructor
    · rintro ⟨y,⟨hyC,hys⟩,rfl⟩
      exact ⟨e.map_source hys,(hC y hys).1 hyC⟩
    · rintro ⟨hzt,hzr⟩
      have hys := e.map_target hzt
      have he := e.right_inv hzt
      exact ⟨e.symm z,⟨(hC _ hys).2 (he.symm ▸ hzr),hys⟩,he⟩
  have hmove : e x ∈ (fun z => M.move (1,z)) '' {z ∈ e.target | z.2 ∈ sharedHalf s} ↔
      (e x).2 ∈ sharedRounded r s := by
    constructor
    · rintro ⟨z,hz,he⟩
      have h₁ := congrArg (fun p : F × (ℝ × ℝ) => p.1) he
      change z.1 = (e x).1 at h₁
      have h₂ : sharedCutPush hr (1,z.2) = (e x).2 := by
        have h₂ := congrArg Prod.snd he
        change sharedCutPush hr (1*bump z.1,z.2) = (e x).2 at h₂
        simpa only [h₁,hplateau,mul_one] using h₂
      have hI : (e x).2 ∈ ((fun p => sharedCutPush hr (1,p)) '' sharedHalf s) ∩ rimSquare r :=
        ⟨⟨z.2,hz.2,h₂⟩,hsmall⟩
      rw [sharedCutPush_images hr s] at hI
      exact hI.1
    · intro hR
      have hh : (e x).2 ∈ ((fun p => sharedCutPush hr (1,p)) '' sharedHalf s) ∩ rimSquare r := by
        rw [sharedCutPush_images hr s]
        exact ⟨hR,hsmall⟩
      obtain ⟨⟨p,hp,he⟩,_⟩ := hh
      let z : F × (ℝ × ℝ) := ((e x).1,p)
      have hz : M.move (1,z) = e x := by
        refine Prod.ext rfl ?_
        change sharedCutPush hr (1*bump (e x).1,p) = (e x).2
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

end Model
end Poincare4D.H2L
