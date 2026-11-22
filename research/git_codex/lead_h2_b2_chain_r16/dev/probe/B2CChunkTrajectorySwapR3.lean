import B2CRelativeTrajectorySwap
import B2CStatementsR3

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

/-- A relative cutoff only controls the actual two-point band of the carrier.
Local descent is enough to certify regularity of the rearranged height.
No data about unrelated ambient critical points or either physical end's
restriction as a height on the end is required. -/
structure B2CChunkTrajectoryCutoff (S : MorseState D) (p q : W U) where
  a : ℝ
  b : ℝ
  a_nonneg : 0 ≤ a
  b_le_one : b ≤ 1
  hp : S.f p ∈ Ioo a b
  hq : S.f q ∈ Ioo a b
  pair_only : ∀ x ∈ Crit S, S.f x ∈ Ioo a b → x = p ∨ x = q
  cutoff : W U → ℝ
  smooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ cutoff (S.f ⁻¹' Ioo a b)
  unit_interval : ∀ x, cutoff x ∈ Icc 0 1
  regular_descent : ∀ x ∈ Z.carrier, S.f x ∈ Ioo a b → x ∉ Crit S →
    ∃ v : TangentSpace fiveModel x,
      NormedSpace.fromTangentSpace (S.f x) ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x) v) < 0 ∧
      (mfderiv fiveModel 𝓘(ℝ,ℝ) cutoff x) v = 0
  lower_germ : ∀ᶠ x in 𝓝 p, cutoff x = 0
  upper_germ : ∀ᶠ x in 𝓝 q, cutoff x = 1
  excluded_germ : ∀ x, (x ∉ originalCancellationRoom D ∨ ¬ nativeModel.IsInteriorPoint x) →
    S.f x ∈ Ioo a b → ∀ᶠ y in 𝓝 x, cutoff y = 0

def B2CChunkTrajectoryCutoff.ofMarked {S : MorseState D} {p q : W U}
    (C : B2CMarkedTrajectoryCutoff S p q) : B2CChunkTrajectoryCutoff S p q where
  a := C.a
  b := C.b
  a_nonneg := C.a_nonneg
  b_le_one := C.b_le_one
  hp := C.hp
  hq := C.hq
  pair_only := fun x hx h => C.pair_only x ((C.exact_critical x).mpr ⟨h,hx.2⟩)
  cutoff := C.cutoff
  smooth := C.smooth
  unit_interval := C.unit_interval
  regular_descent := by
    intro x hx hband hreg
    refine ⟨C.strip.V x,C.strip.neg x (Ioo_subset_Icc_self hband) ?_,
      C.constant_in_flow_direction x hband⟩
    exact fun hc => hreg ⟨hx,((C.exact_critical x).mp hc).2⟩
  lower_germ := C.lower_germ
  upper_germ := C.upper_germ
  excluded_germ := by
    intro x he hb
    rcases he with h | h
    · exact C.room_germ x h hb
    · exact C.ends_germ x ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).not_left.mp h) hb

/-- The same monotone rearrangement now uses only the genuine compact
carrier and the relative cutoff to establish support and critical identity. -/
theorem relative_height_move_of_chunk_cutoff {S : MorseState D} {p q : W U}
    (hinj : InjOn S.f (Crit S)) (hinv : (p,q) ∈ B2CInversions S)
    (C : B2CChunkTrajectoryCutoff S p q) :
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
  have hS₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hEq (x : W U) (hx : x ∉ originalCancellationRoom D ∨ ¬ nativeModel.IsInteriorPoint x) :
      g =ᶠ[𝓝 x] S.f := by
    by_cases hband : S.f x ∈ Ioo C.a C.b
    · filter_upwards [C.excluded_germ x hx hband] with y hy
      simp only [g,Rearrange.rearranged_apply,hy,zero_mul,add_zero]
    · exact Rearrange.rearranged_eventuallyEq_of_notMem S.smooth.continuous hρid h₃ hband
  have hshape (x : W U) : LocalShiftShape (I := nativeModel) S.f g (y₀ - S.f q) x := by
    by_cases hx : x ∈ Z.carrier
    · by_cases hband : S.f x ∈ Ioo C.a C.b
      · by_cases hc : x ∈ Crit S
        · rcases C.pair_only x hc hband with rfl | rfl
          · left
            filter_upwards [C.lower_germ] with y hy
            simp only [g,Rearrange.rearranged_apply,hy,zero_mul,add_zero]
          · right; left
            filter_upwards [C.upper_germ,S.smooth.continuous.continuousAt.tendsto.eventually hρgerm]
              with y hy hyr
            simp only [g,Rearrange.rearranged_apply,hy,one_mul,hyr]
            ring
        · right; right
          refine ⟨fun hc' => hc ⟨hx,hc'⟩,?_⟩
          have hμ : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) C.cutoff x :=
            (C.smooth.contMDiffAt
              ((isOpen_Ioo.preimage S.smooth.continuous).mem_nhds hband)).mdifferentiableAt (by simp)
          obtain ⟨v,hv,hμv⟩ := C.regular_descent x hx hband hc
          have hn := Rearrange.not_isCriticalPointAt_rearranged hS₅ hμ hρ (C.unit_interval x)
            (hρ' (S.f x)) hμv hv
          intro hc'
          exact hn ((isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates
            g x).mpr hc')
      · exact Or.inl (Rearrange.rearranged_eventuallyEq_of_notMem
          S.smooth.continuous hρid h₃ hband)
    · exact Or.inl (hEq x (Or.inl (fun hr => hx (interior_subset hr.1))))
  have hg₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    Rearrange.contMDiff_rearranged hS₅ C.smooth hρ hρid h₃
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mp hg₅
  have hm : ModifiedWithin S.f C.a C.b g :=
    Rearrange.modifiedWithin_rearranged C.unit_interval hρid h₃ hρmap
  have hKavoid {x : W U}
      (hx : x ∉ originalCancellationRoom D ∨ ¬ nativeModel.IsInteriorPoint x) : x ∉ K := by
    rw [show x ∉ K ↔ _ from notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hEq x hx] with y hy
    exact sub_eq_zero.mpr hy
  have hClear : K ⊆ originalCancellationRoom D := fun x hx =>
    by_contra (fun h => hKavoid (Or.inl h) hx)
  have hKi : ∀ x ∈ K, nativeModel.IsInteriorPoint x := fun x hx =>
    by_contra (fun h => hKavoid (Or.inr h) hx)
  have hK : IsCompact K := Z.compact.of_isClosed_subset isClosed_tsupport
    (hClear.trans (sdiff_subset.trans interior_subset))
  have hEqOff : EqOn g S.f Kᶜ := by
    intro x hx
    exact sub_eq_zero.mp (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  have hgp : g p = S.f p := by
    simp only [g,Rearrange.rearranged_apply,C.lower_germ.self_of_nhds,zero_mul,add_zero]
  have hgq : g q = y₀ := by
    simp only [g,Rearrange.rearranged_apply,C.upper_germ.self_of_nhds,one_mul,add_sub_cancel,hρq]
  have hqIn : g q ∈ Ioo C.a C.b := hm.mapsTo C.hq
  have hswap : g q < g p := by rw [hgq,hgp]; exact hyP
  have hOut (x : W U) (hx : x ∈ Crit S) (hp' : x ≠ p) (hq' : x ≠ q) :
      S.f x ∉ Ioo C.a C.b := fun h =>
    (C.pair_only x hx h).elim hp' hq'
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
    eq_off := hEqOff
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

def B2CChunkTrajectoryCutoffSupply (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D), InjOn S.f (Crit S) →
    ∀ p q, (p,q) ∈ B2CInversions S →
      (∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q)) →
      Nonempty (B2CChunkTrajectoryCutoff S p q)

theorem b2s2R3_of_chunk_trajectory_cutoffs [T2Space P] [SigmaCompactSpace (W U)]
    (D : BoundaryData Z) (cut : AdmissibleInputR3 Z D → B2CChunkTrajectoryCutoffSupply D) :
    B2S2R3 D := by
  intro hA
  apply b2s2_of_relative_height_supply D hA.toAdmissibleInput
  intro S hins p q hinv hadj
  obtain ⟨C⟩ := cut hA S hins p q hinv hadj
  exact relative_height_move_of_chunk_cutoff hins hinv C

end Poincare4D.B2S
