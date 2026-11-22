import H2KStatements
import H2KFlowBox
import H2KBevel
import H2LChartMotion
import H2LChamferSupport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

/-- A planar profile and its compact support in the two depth coordinates. -/
structure PlaneProfile (r : ℝ) where
  change : C(unitInterval × (ℝ × ℝ),ℝ × ℝ)
  start : ∀ p, change (0,p) = p
  injective : ∀ t, Injective (fun p => change (t,p))
  fixed : ∀ t p, 8*r ≤ |p.1| ∨ 8*r ≤ |p.2| → change (t,p) = p

def bevelProfile {r : ℝ} (hr : 0 < r) : PlaneProfile r where
  change := ⟨pairedBevel r,pairedBevel_continuous r⟩
  start := pairedBevel_start r
  injective := pairedBevel_injective hr
  fixed t p h := pairedBevel_fixed hr t p (h.imp_right (fun x => (by linarith : r ≤ 8*r).trans x))

def slitProfile {r : ℝ} (hr : 0 < r) : PlaneProfile r where
  change := ⟨sharedCutPush hr,sharedCutPush_continuous hr⟩
  start := sharedCutPush_start hr
  injective := sharedCutPush_injective hr
  fixed := sharedCutPush_fixed hr

def diagonalProfile {r : ℝ} (hr : 0 < r) : PlaneProfile r where
  change := ⟨diagonalChamferPush r,diagonalChamferPush_continuous r⟩
  start := diagonalChamferPush_start r
  injective := diagonalChamferPush_injective r
  fixed t p h := diagonalChamferPush_fixed_ambient hr t p
    (h.imp (fun x => (by linarith : 2*r ≤ 8*r).trans x) (fun x => (by linarith : 2*r ≤ 8*r).trans x))

section Lift
variable {A : Type} [TopologicalSpace A] [T2Space A]
variable {d : A → ℝ × ℝ} {K C : Set A} {a r : ℝ}
variable (D : ProductFlowData d K C a) (hK : IsCompact K) (hr : 8*r < a) (F : PlaneProfile r)

def closedProfileBox (r : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(8*r)) (8*r) ×ˢ Icc (-(8*r)) (8*r)

def profileLift : ChartMotion D.prodChart where
  support := Prod.snd ⁻¹' closedProfileBox r
  compact := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [← univ_prod]
    exact isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  support_in := by
    intro q h
    change q.2 ∈ closedProfileBox r at h
    exact ⟨⟨by linarith [h.1.1],h.1.2.trans_lt hr⟩,
      ⟨by linarith [h.2.1],h.2.2.trans_lt hr⟩⟩
  move := ⟨fun z => (z.2.1,F.change (z.1,z.2.2)),
    (continuous_fst.comp continuous_snd).prodMk
      (F.change.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  start x := Prod.ext rfl (F.start x.2)
  injective t := by
    intro x y h
    change (x.1,F.change (t,x.2)) = (y.1,F.change (t,y.2)) at h
    have h₁ := congrArg (fun q : K × (ℝ × ℝ) => q.1) h
    have h₂ := congrArg (fun q : K × (ℝ × ℝ) => q.2) h
    exact Prod.ext (show x.1 = y.1 from h₁) (F.injective t h₂)
  fixed t x hx := by
    change (x.1,F.change (t,x.2)) = x
    apply Prod.ext
    · rfl
    change F.change (t,x.2) = x.2
    apply F.fixed
    by_contra! hh
    apply hx
    exact ⟨(abs_le.1 hh.1.le),(abs_le.1 hh.2.le)⟩

theorem profileLift_read (t : unitInterval) {x : A} (hx : x ∈ D.region) :
    d ((profileLift D hK hr F).paste (t,x)) = F.change (t,d x) := by
  let E := D.prodChart
  let M := profileLift D hK hr F
  have hxs : x ∈ E.source := hx
  have htarget := M.maps_target t (E.map_source hxs)
  have hv := congrArg Prod.snd (E.right_inv htarget)
  have he := M.paste_on_chart t hxs
  change M.pasteFun (t,x) = E.symm (M.move (t,E x)) at he
  change d (M.pasteFun (t,x)) = F.change (t,d x)
  rw [he]
  exact hv

/-- At a given time, the image of a cylinder in the chart is literally
the planar image there. This also reads the product fibres of a bevel. -/
theorem profileLift_image {S : Set A} {B : Set (ℝ × ℝ)}
    (hS : ∀ x ∈ D.region, x ∈ S ↔ d x ∈ B)
    (t : unitInterval) {x : A} (hx : x ∈ D.region) :
    x ∈ (fun y => (profileLift D hK hr F).paste (t,y)) '' S ↔
      d x ∈ (fun p => F.change (t,p)) '' B := by
  let E := D.prodChart
  let M := profileLift D hK hr F
  change x ∈ (fun y => M.paste (t,y)) '' S ↔ _
  constructor
  · rintro ⟨y,hy,he⟩
    change M.paste (t,y) = x at he
    have hys : y ∈ E.source := by
      apply (M.paste_mem_source_iff t y).1
      change M.paste (t,y) ∈ E.source
      rw [he]
      exact hx
    refine ⟨d y,(hS y hys).1 hy,?_⟩
    rw [← he,profileLift_read D hK hr F t hys]
  · rintro ⟨p,hp,hpe⟩
    let z : K × (ℝ × ℝ) := ((E x).1,p)
    have hzt : z ∈ E.target := by
      by_contra hzt
      have hz := M.fixed t z (fun h => hzt (M.support_in h))
      have he : M.move (t,z) = E x := Prod.ext rfl hpe
      exact hzt (hz ▸ he.symm ▸ E.map_source hx)
    have hy : E.symm z ∈ E.source := E.map_target hzt
    have hread : d (E.symm z) = p := congrArg Prod.snd (E.right_inv hzt)
    refine ⟨E.symm z,(hS _ hy).2 (hread.symm ▸ hp),?_⟩
    change M.paste (t,E.symm z) = x
    rw [show M.paste (t,E.symm z) = E.symm (M.move (t,E (E.symm z))) from M.paste_on_chart t hy,
      E.right_inv hzt,show M.move (t,z) = E x from Prod.ext rfl hpe,E.left_inv hx]

end Lift

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def rawMotionOfChart {O : AnchoredOutput seed} {i : ℕ} {E : Type} [TopologicalSpace E]
    {e : OpenPartialHomeomorph (W U) E} (M : ChartMotion e)
    (hc : e.source ⊆ freeBand O i ∩ range (boundaryCollar U).map) : RawMotion O i where
  move := M.paste
  starts x := by
    by_cases hx : x ∈ e.source
    · rw [show M.paste (0,x) = e.symm (M.move (0,e x)) from M.paste_on_chart 0 hx,M.start,e.left_inv hx]
    · exact M.paste_off_support 0 (fun h => hx (M.cylinderSupport_in h))
  injective := M.paste_injective
  fixed t x hx := M.paste_off_support t (fun h => hx (hc (M.cylinderSupport_in h)))
  free t x hx := by
    change M.paste (t,x) ∈ freeBand O i
    by_contra h
    let y := M.paste (t,x)
    have hy : M.paste (t,y) = y :=
      M.paste_off_support t (fun h' => h ((hc (M.cylinderSupport_in h')).1))
    have he : x = y := M.paste_injective t (show M.paste (t,x) = M.paste (t,y) from hy.symm)
    have hmem : y ∈ freeBand O i := he ▸ hx
    exact h hmem

end Poincare4D.H2K
