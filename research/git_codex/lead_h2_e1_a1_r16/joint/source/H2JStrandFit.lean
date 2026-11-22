import H2JFixedRidge
import H2JNoStrand

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2R5 A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The fit contract admits a compact isolated strand in a fixed slab.
Any continuous injective correction fixing that slab retains the strand
as a relatively open germ. Thus the generic fit contract cannot imply
rounded inputs through the requested slab-relative correction. -/
theorem allowed_fit_no_fixed_rounded_carrier (O : AnchoredOutput seed) :
    let w := canonicalWindows O
    ∃ D : FittedPatches w 0, ∀ M : C(W U,W U), Injective M →
      (∀ x ∈ D.Yslabs.carrier, M x = x) →
      IsEmpty (CorneredPiece (M '' (D.Yplus ((canonical_selection O).1.2.2.1 0).2.1.le).carrier)) := by
  let w := canonicalWindows O
  let h := canonical_selection O
  have hmf := (h.1.2.2.1 0).2.1
  obtain ⟨D⟩ := sharpFittedPatches_at O 0
  let D₀ := D.toFittedPatches
  obtain ⟨z,hs,hz⟩ := side_meets_open_shell O .bottom hmf
  obtain ⟨p,rfl⟩ := (show z ∈ range (bottom (U : Set P)) from hs)
  let m : P ⊕ U := Sum.inl p
  have hL : lowerSide w 0 = .bottom := by rw [lowerSide,first_zero_of_e1R2 h]; decide
  have hU : upperSide (canonicalWindows O) 0 = .top := by rw [upperSide,first_zero_of_e1R2 h]; decide
  have hm : m ∈ endBases U (lowerSide w 0) := by rw [hL]; exact ⟨p,rfl⟩
  have hfoot : foot U m = bottom (U : Set P) p := (boundaryCollar U).base_bottom p
  have ha : m ∉ D₀.yAway := by
    intro ha
    have hc := D.lower_clear m ha
    rw [hfoot] at hc
    rcases hc with hh | hh
    · exact hh.2 (interior_subset hz.1)
    · exact hh ((tail_antitone (O := O) ((h.1.2.2.1 0).1.le)) (interior_subset hz.1))
  have ht : m ∉ D₀.yToward := by
    intro hh
    have hm := D₀.yToward_side hh
    rw [hU] at hm
    simp [m,endBases] at hm
  let E := fitWithAwayPoint D₀ m hm
  let I := Icc collarZero E.depth
  let B := D₀.Yslabs.carrier
  let T := (boundaryCollar U).map '' ({m} ×ˢ I)
  have hB : IsCompact B := D₀.Yslabs.away.compact.union D₀.Yslabs.toward.compact
  have hBT : E.Yslabs.carrier = B ∪ T := by
    change ((boundaryCollar U).map '' (insert m D₀.yAway ×ˢ I)) ∪ _ =
      (((boundaryCollar U).map '' (D₀.yAway ×ˢ I)) ∪ _) ∪ (boundaryCollar U).map '' ({m} ×ˢ I)
    rw [← singleton_union,union_prod,image_union]
    ac_rfl
  let a : WidthTwo := ⟨2*E.b,by constructor <;> linarith [E.b_pos,E.b_le]⟩
  let x := (boundaryCollar U).map (m,a)
  have hTx : x ∈ T := by
    exact ⟨(m,a),⟨rfl,⟨by change (0:ℝ) ≤ 2*E.b; linarith [E.b_pos],
      by change 2*E.b ≤ 4*E.b; linarith [E.b_pos]⟩⟩,rfl⟩
  have hxlev : level U x = E.b/4 := by change 2*E.b/8 = E.b/4; ring
  have hxN : nativeModel.IsInteriorPoint x := nativeInterior_of_strict_level x
    ⟨by rw [hxlev]; linarith [E.b_pos],by rw [hxlev]; linarith [E.b_le]⟩
  have hxB : x ∉ B := by
    have hno {A : Set (P ⊕ U)} (hA : m ∉ A) : x ∉ (boundaryCollar U).map '' (A ×ˢ I) := by
      rintro ⟨v,hv,he⟩
      have he' : (boundaryCollar U).map v = (boundaryCollar U).map (m,a) := he
      have hh := congrArg Prod.fst ((boundaryCollar U).embedding.injective he')
      change v.1 = m at hh
      exact hA (hh ▸ hv.1)
    exact fun hx => hx.elim (hno ha) (hno ht)
  let L := range (E.Yimage hmf.le)
  have hLc : IsCompact L := E.compact_Yimage hmf.le
  have hxL : x ∉ L := by
    rintro ⟨y,hy⟩
    have hyB := E.track_one_band ⟨⟨y.val,forward_Y_in_whole 0 hmf.le y.property⟩,hy⟩
    have hlow : E.b/2 ≤ level U x := hyB.1
    rw [hxlev] at hlow
    linarith [E.b_pos]
  refine ⟨E,fun M hM hfix => ?_⟩
  have hfixB : ∀ u ∈ B, M u = u := fun u hu => hfix u (hBT.symm ▸ Or.inl hu)
  have hfixT : ∀ u ∈ T, M u = u := fun u hu => hfix u (hBT.symm ▸ Or.inr hu)
  have fixed_image {A : Set (W U)} (hfix : ∀ u ∈ A, M u = u) : M '' A = A := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      rwa [hfix v hv]
    · intro hu
      exact ⟨u,hu,hfix u hu⟩
  have hEq : M '' (E.Yplus hmf.le).carrier = (M '' L ∪ B) ∪ T := by
    rw [E.Yplus_carrier hmf.le,hBT,image_union,image_union,fixed_image hfixB,fixed_image hfixT]
    exact (union_assoc ..).symm
  have hxML : x ∉ M '' L := by
    rintro ⟨u,hu,he⟩
    have hux : u = x := hM (he.trans (hfixT x hTx).symm)
    exact hxL (hux ▸ hu)
  have hsep := ((hLc.image M.continuous).union hB).isClosed.isOpen_compl.mem_nhds
    (show x ∉ M '' L ∪ B from fun hh => hh.elim hxML hxB)
  let y : M '' (E.Yplus hmf.le).carrier := ⟨x,hEq.symm ▸ Or.inr hTx⟩
  apply no_corneredPiece_of_strand y hxN
  filter_upwards [hsep] with q hq hqM
  rw [hEq] at hqM
  have hqT : q ∈ T := hqM.resolve_left hq
  obtain ⟨v,hv,rfl⟩ := hqT
  have he : v.1 = m := hv.1
  change ((boundaryCollar U).map v).val.1 = p
  rw [show v = (m,v.2) from Prod.ext he rfl]
  rfl

end Poincare4D.H2J
