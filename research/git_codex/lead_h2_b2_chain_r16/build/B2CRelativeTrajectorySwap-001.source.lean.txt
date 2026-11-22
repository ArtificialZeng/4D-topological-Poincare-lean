import B2COrderFromHeightMoves
import B2CRelativeSwapSupport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap CountableMorseSupplier
open ActualNativeCriticalValueShift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {D : BoundaryData Z}

/-- The original two-point substrip with the trajectory cutoff required to
vanish as a germ on the actual marked exclusion region inside the strip. -/
structure B2CMarkedTrajectoryCutoff (S : MorseState D) (p q : W U) where
  bottomHeight : P → ℝ
  topHeight : U → ℝ
  original : OriginalMorseData U S.f bottomHeight topHeight
  a : ℝ
  b : ℝ
  a_nonneg : 0 ≤ a
  b_le_one : b ≤ 1
  hp : S.f p ∈ Ioo a b
  hq : S.f q ∈ Ioo a b
  critical : Finset (W U)
  exact_critical : ∀ x, x ∈ critical ↔
    S.f x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel S.f x
  pair_only : ∀ x ∈ critical, x = p ∨ x = q
  strip : GradientLikeStrip fiveModel S.f a b critical
  cutoff : W U → ℝ
  smooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ cutoff (S.f ⁻¹' Ioo a b)
  unit_interval : ∀ x, cutoff x ∈ Icc 0 1
  constant_in_flow_direction : ∀ x ∈ S.f ⁻¹' Ioo a b,
    (mfderiv fiveModel 𝓘(ℝ,ℝ) cutoff x) (strip.V x) = 0
  lower_germ : ∀ᶠ x in 𝓝 p, cutoff x = 0
  upper_germ : ∀ᶠ x in 𝓝 q, cutoff x = 1
  ends_germ : ∀ x ∈ nativeModel.boundary (W U), S.f x ∈ Ioo a b →
    ∀ᶠ y in 𝓝 x, cutoff y = 0
  room_germ : ∀ x ∉ originalCancellationRoom D, S.f x ∈ Ioo a b →
    ∀ᶠ y in 𝓝 x, cutoff y = 0

/-- On the original two-point substrip, the same large monotone shift proves
the actual supported height move once the side-relative cutoff is supplied. -/
theorem relative_height_move_of_trajectory {S : MorseState D} {p q : W U}
    (hinj : InjOn S.f (Crit S)) (hinv : (p,q) ∈ B2CInversions S)
    (C : B2CMarkedTrajectoryCutoff S p q) :
    Nonempty (B2CRelativeAdjacentHeightMove S p q) := by
  have hp : p ∈ Crit S := hinv.1
  have hq : q ∈ Crit S := hinv.2.1
  have hpq : S.f p < S.f q := hinv.2.2.1
  let a₃ : ℝ := (C.a + S.f p) / 2
  let b₃ : ℝ := (S.f q + C.b) / 2
  let y₀ : ℝ := (a₃ + S.f p) / 2
  have h₃ : C.a < a₃ ∧ b₃ < C.b := by
    dsimp [a₃,b₃]
    constructor <;> linarith [C.hp.1,C.hq.2]
  have haP : a₃ < S.f p := by dsimp [a₃]; linarith [C.hp.1]
  have hQb : S.f q < b₃ := by dsimp [b₃]; linarith [C.hq.2]
  have hyA : a₃ < y₀ := by dsimp [y₀]; linarith
  have hyP : y₀ < S.f p := by dsimp [y₀]; linarith
  obtain ⟨ρ,hρ,hρ',_,hρid,hρmap₃,hρq,hρgerm⟩ :=
    MonotoneShift.exists_monotoneShift
      (c₀ := a₃) (x₀ := S.f q) (y₀ := y₀) (c₁ := b₃)
      ⟨haP.trans hpq,hQb⟩ ⟨hyA,hyP.trans (hpq.trans hQb)⟩
  have hρmap : MapsTo ρ (Ioo C.a C.b) (Ioo C.a C.b) := by
    intro t ht
    by_cases h : t ∈ Ioo a₃ b₃
    · exact ⟨h₃.1.trans (hρmap₃ h).1,(hρmap₃ h).2.trans h₃.2⟩
    · rw [hρid t h]
      exact ht
  let g := Rearrange.rearranged S.f C.cutoff ρ
  let K := tsupport (fun x => g x - S.f x)
  have hshape (x : W U) : LocalShiftShape (I := nativeModel) S.f g (y₀ - S.f q) x :=
    native_two_point_rearrangement_shape C.original (D := C.strip)
      C.exact_critical C.pair_only C.smooth C.unit_interval C.constant_in_flow_direction
      C.lower_germ C.upper_germ hρ hρ' hρid h₃ hρgerm x
  have hS₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hg₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    Rearrange.contMDiff_rearranged hS₅ C.smooth hρ hρid h₃
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mp hg₅
  have hm : ModifiedWithin S.f C.a C.b g :=
    Rearrange.modifiedWithin_rearranged C.unit_interval hρid h₃ hρmap
  obtain ⟨hK,hClear,hKi,hEq⟩ :=
    native_rearrangement_support_in_collar_room C.original C.ends_germ C.room_germ hρid h₃
  have hgp : g p = S.f p := by
    simp only [g,Rearrange.rearranged_apply,C.lower_germ.self_of_nhds,zero_mul,add_zero]
  have hgq : g q = y₀ := by
    simp only [g,Rearrange.rearranged_apply,C.upper_germ.self_of_nhds,one_mul,add_sub_cancel,hρq]
  have hqIn : g q ∈ Ioo C.a C.b := hm.mapsTo C.hq
  have hswap : g q < g p := by rw [hgq,hgp]; exact hyP
  have hOut (x : W U) (hx : x ∈ Crit S) (hp' : x ≠ p) (hq' : x ≠ q) :
      S.f x ∉ Ioo C.a C.b := fun h =>
    (C.pair_only x ((C.exact_critical x).mpr ⟨h,hx.2⟩)).elim hp' hq'
  have hFixed (x : W U) (hx : x ∈ Crit S) (hne : x ≠ q) : g x = S.f x := by
    by_cases h : x = p
    · exact h.symm ▸ hgp
    · exact hm.eqOn (hOut x hx h hne)
  have hCompare (x : W U) (hx : x ∈ Crit S) (hp' : x ≠ p) (hq' : x ≠ q) :
      (g q < g x ↔ S.f q < S.f x) ∧
      (g x < g q ↔ S.f x < S.f q) ∧ g x ≠ g q := by
    rw [hFixed x hx hq']
    by_cases h : S.f x ≤ C.a
    · have hnew := h.trans_lt hqIn.1
      have hold := h.trans_lt C.hq.1
      exact ⟨⟨fun hx => (not_lt_of_ge hnew.le hx).elim,
        fun hx => (not_lt_of_ge hold.le hx).elim⟩,⟨fun _ => hold,fun _ => hnew⟩,hnew.ne⟩
    · have hb : C.b ≤ S.f x := le_of_not_gt (fun hlt =>
        hOut x hx hp' hq' ⟨lt_of_not_ge h,hlt⟩)
      have hnew := hqIn.2.trans_le hb
      have hold := C.hq.2.trans_le hb
      exact ⟨⟨fun _ => hold,fun _ => hnew⟩,
        ⟨fun hx => (not_lt_of_ge hnew.le hx).elim,fun hx => (not_lt_of_ge hold.le hx).elim⟩,
        hnew.ne.symm⟩
  have hInj : InjOn g (Crit S) := by
    intro x hx y hy he
    by_cases hxq : x = q
    · subst x
      by_contra hyq
      by_cases hyp : y = p
      · exact hswap.ne (hyp ▸ he)
      · exact (hCompare y hy hyp (Ne.symm hyq)).2.2 he.symm
    by_cases hyq : y = q
    · subst y
      by_contra hxne
      by_cases hxp : x = p
      · exact hswap.ne ((hxp ▸ he).symm)
      · exact (hCompare x hx hxp hxq).2.2 he
    exact hinj hx hy ((hFixed x hx hxq).symm.trans (he.trans (hFixed y hy hyq)))
  refine ⟨{
    f := g
    smooth := hg
    nondegenerate := fun x hx hc => ((hshape x).nondegenerate_iff S.smooth).mpr
      (S.nondegenerate x hx (((hshape x).critical_iff S.smooth).mp hc))
    range := ?_
    K := K
    compact := hK
    clear := hClear
    physical := hKi
    eq_off := hEq
    crit := fun x => (hshape x).critical_iff S.smooth
    index := fun x hx => (hshape x).index_eq hx.2
    injective := hInj
    swapped := hswap
    other_comparisons := ?_
  }⟩
  · intro x hx
    by_cases h : S.f x ∈ Ioo C.a C.b
    · have hn := hm.mapsTo h
      exact ⟨C.a_nonneg.trans hn.1.le,hn.2.le.trans C.b_le_one⟩
    · rw [hm.eqOn h]
      exact S.range x hx
  · intro x hx y hy hxy hyx
    by_cases hxq : x = q
    · subst x
      by_cases hyq : y = q
      · subst y; simp
      exact (hCompare y hy (fun h => hyx (by rw [h])) hyq).1
    by_cases hyq : y = q
    · subst y
      exact (hCompare x hx (fun h => hxy (by rw [h])) hxq).2.1
    rw [hFixed x hx hxq,hFixed y hy hyq]

def B2CMarkedTrajectoryCutoffSupply (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D), InjOn S.f (Crit S) →
    ∀ p q, (p,q) ∈ B2CInversions S →
      (∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q)) →
      Nonempty (B2CMarkedTrajectoryCutoff S p q)

theorem b2s2_of_marked_trajectory_cutoffs [T2Space P] [SigmaCompactSpace (W U)]
    (D : BoundaryData Z) (hA : AdmissibleInput Z D)
    (cut : B2CMarkedTrajectoryCutoffSupply D) : B2S2 D := by
  apply b2s2_of_relative_height_supply D hA
  intro S hins p q hinv hadj
  obtain ⟨C⟩ := cut S hins p q hinv hadj
  exact relative_height_move_of_trajectory hins hinv C

end Poincare4D.B2S
