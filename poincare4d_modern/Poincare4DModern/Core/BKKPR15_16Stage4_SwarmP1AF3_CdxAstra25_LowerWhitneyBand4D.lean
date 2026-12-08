import Batteries.Tactic.OpenPrivate
import Poincare4DModern.Core.BKKPR15_16Stage4PieceBase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D

/-! A compact embedded Whitney core has slack in its prepared radial band. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private disc_exists_open_bij_fderiv from Poincare4DModern.Core.BKKPR15_16Stage4PieceBase4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

structure CdxAstra25LowerBand (Qv : P1APreparedStage3Output_v5 η P)
    (k : Qv.Q.S.κ) (b : ℝ) : Prop where
  pos : 0 < b
  lt_old : b < Qv.Q.bandStart k
  framing_inj : InjOn (Qv.Q.S.whitney k).framing
    {p : StandardHandle | (p.2:Euc 2) = 0 ∨ b ≤ ‖(p.1:Euc 2)‖}
  own : ∀ p : StandardHandle, b ≤ ‖(p.1:Euc 2)‖ → ‖(p.1:Euc 2)‖ < 1 →
    (Qv.Q.S.whitney k).framing p ∉ (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
  foreign : ∀ l, k ≠ l → ∀ p : StandardHandle, b ≤ ‖(p.1:Euc 2)‖ →
    (Qv.Q.S.whitney k).framing p ∉ range (Qv.Q.S.outerCollar l).collarMap
  private_room : ∃ x : ClosedD2, (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
    0 < ‖x.1‖ ∧ ‖x.1‖ < b ∧ ∀ l y, (Qv.Q.S.whitney l).core y = Qv.Q.q k → (l,y) = (k,x)

/-- Each lower bound strictly inside the old band permits a smaller valid
threshold above it, preserving the full width of every annular normal fiber. -/
theorem cdxAstra25_exists_lower_Whitney_band (Qv : P1APreparedStage3Output_v5 η P)
    (k : Qv.Q.S.κ) (hi : Injective (Qv.Q.S.whitney k).core) {c : ℝ}
    (hc : c < Qv.Q.bandStart k) :
    ∃ b, c < b ∧ CdxAstra25LowerBand Qv k b := by
  classical
  let Q := Qv.Q
  let W := Q.S.whitney k
  let a := Q.bandStart k
  have ha : 0 < a := Q.bandStart_pos k
  have ha1 : a < 1 := (Q.bandStart_lt_half k).trans (by norm_num)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : Set StandardHandle := {p | (p.2:Euc 2) = 0 ∨ a ≤ ‖(p.1:Euc 2)‖}
  have hA : IsClosed A := (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
  have hinj : InjOn W.framing A := by
    rintro ⟨u,w⟩ hp ⟨v,t⟩ hq h
    by_cases hn : (w : Euc 2) ≠ 0 ∨ (t : Euc 2) ≠ 0
    · exact Q.band_regular_injective k _ _ hp hq hn h
    · push Not at hn
      have hw : w = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hn.1
      have ht : t = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hn.2
      subst w
      subst t
      exact Prod.ext (hi h) rfl
  obtain ⟨U,hU,hs,hbj⟩ := disc_exists_open_bij_fderiv W (Q.S.whitney_bij_fderiv k)
  have hAU : handleToEuc4 '' A ⊆ U := by
    rintro z ⟨p,_,rfl⟩
    apply hs
    change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1
    rw [euc4ToEuc2Prod_handleToEuc4]
    exact ⟨mem_closedBall_zero_iff.mp p.1.2,mem_closedBall_zero_iff.mp p.2.2⟩
  have hEI : InjOn W.extMap (handleToEuc4 '' A) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ h
    rw [W.extMap_eq,W.extMap_eq] at h
    exact congrArg handleToEuc4 (hinj hp hq h)
  obtain ⟨e,he,_,hI⟩ := exists_thickening_injOn_of_compact_injOn_immersion hU
    (hA.isCompact.image isEmbedding_handleToEuc4.continuous) hAU
    W.contMDiff_extMap.contMDiffOn hbj hEI
  let V := handleToEuc4 ⁻¹' Metric.thickening e (handleToEuc4 '' A)
  have hV : IsOpen V := Metric.isOpen_thickening.preimage isEmbedding_handleToEuc4.continuous
  have hAV : A ⊆ V := fun p hp => Metric.self_subset_thickening he _ ⟨p,hp,rfl⟩
  have hVI : InjOn W.framing V := by
    intro p hp q hq h
    apply isEmbedding_handleToEuc4.injective
    apply hI hp hq
    simpa only [W.extMap_eq] using h
  let O := (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
  let T := ⋃ l : {l : Q.S.κ // k ≠ l}, range (Q.S.outerCollar l.1).collarMap
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hO : IsClosed O :=
    (isCompact_outerCollarClosedHalf.image (Q.S.outerCollar k).isEmbedding.continuous).isClosed
  have hT : IsClosed T := (Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
    fun l => (isCompact_range (Q.S.outerCollar l.1).isEmbedding.continuous).isClosed
  let f : StandardHandle → ℝ := fun p => ‖(p.1:Euc 2)‖
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).norm
  let Bad := Vᶜ ∪ ((W.framing ⁻¹' O) ∩ {p | f p ≤ (a+1)/2}) ∪ (W.framing ⁻¹' T)
  have hBad : IsClosed Bad := (hV.isClosed_compl.union
    ((hO.preimage W.framing.continuous).inter (isClosed_le hf continuous_const))).union
    (hT.preimage W.framing.continuous)
  have hBelow (p : StandardHandle) (hp : p ∈ Bad) : f p < a := by
    by_contra! hh
    rcases hp with (hp | ⟨hp,hp'⟩) | hp
    · exact hp (hAV (Or.inr hh))
    · exact Q.band_own_clear k p hh (lt_of_le_of_lt hp' (by linarith)) hp
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hp
      exact Q.band_foreign_clear k l.1 l.2 p hh hl
  obtain ⟨d,hd,hBound⟩ : ∃ d, d < a ∧ ∀ p ∈ Bad, f p ≤ d := by
    by_cases h : Bad.Nonempty
    · obtain ⟨p,hp,hm⟩ := hBad.isCompact.exists_isMaxOn h hf.continuousOn
      exact ⟨f p,hBelow p hp,fun _ hq => hm hq⟩
    · exact ⟨0,ha,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨x,hx,hxp,hxa,huniq⟩ := Q.private_hit_room k
  let m := max c (max d ‖x.1‖)
  have hm : m < a := max_lt hc (max_lt hd hxa)
  let b := (m+a)/2
  have hmb : m < b := by dsimp only [b]; linarith
  have hba : b < a := by dsimp only [b]; linarith
  have hxb : ‖x.1‖ < b := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hmb
  have hdb : d < b := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmb
  have hsafe {p : StandardHandle} (hp : b ≤ f p) : p ∉ Bad :=
    fun h => (hdb.trans_le hp).not_ge (hBound p h)
  refine ⟨b,(le_max_left _ _).trans_lt hmb,⟨hxp.trans hxb,hba,?_,?_,?_,x,hx,hxp,hxb,huniq⟩⟩
  · apply hVI.mono
    intro p hp
    rcases hp with hz | hb
    · exact hAV (Or.inl hz)
    · by_contra hh
      exact hsafe hb (Or.inl (Or.inl hh))
  · intro p hp hp1 hO'
    by_cases ho : a ≤ f p
    · exact Q.band_own_clear k p ho hp1 hO'
    · have hmid : f p ≤ (a+1)/2 := by linarith
      exact hsafe hp (Or.inl (Or.inr ⟨hO',hmid⟩))
  · intro l hkl p hp hT'
    exact hsafe hp (Or.inr (mem_iUnion.mpr ⟨⟨l,hkl⟩,hT'⟩))

/-- Install the lower bounds in the native prepared object, retaining the
original Whitney framings, disc maps, transverse surfaces and attaching data. -/
def cdxAstra25_lowerWhitneyBands (Qv : P1APreparedStage3Output_v5 η P)
    (b : Qv.Q.S.κ → ℝ) (hb : ∀ k, CdxAstra25LowerBand Qv k (b k)) :
    P1APreparedStage3Output_v5 η P :=
  { Qv with Q := { Qv.Q with
      bandStart := b
      bandStart_pos := fun k => (hb k).pos
      bandStart_lt_half := fun k => (hb k).lt_old.trans (Qv.Q.bandStart_lt_half k)
      band_regular_injective := fun k _ _ hp hq _ h => (hb k).framing_inj hp hq h
      band_own_clear := fun k => (hb k).own
      band_foreign_clear := fun k => (hb k).foreign
      private_hit_room := fun k => (hb k).private_room } }

#print axioms cdxAstra25_exists_lower_Whitney_band
#print axioms cdxAstra25_lowerWhitneyBands
end Poincare4DModern.Core
