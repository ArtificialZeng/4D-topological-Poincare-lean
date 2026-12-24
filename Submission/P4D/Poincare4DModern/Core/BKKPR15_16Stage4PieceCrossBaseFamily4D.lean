import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossBaseThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Use the free effective band threshold in the original actual
chart constructor, retaining all regularity, injectivity, seam,
and own/foreign collar-clearance assertions. The chosen chart family
has its full images in pairwise disjoint selected neighborhoods. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

theorem P1APreparedStage3Output_piece.exists_collar_safe_thinning_at_v3
    (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ)
    (a : ℝ) (hStart : Q.bandStart k ≤ a) (ha : a < 1/2) :
    ∃ ρmax : ℝ, 0 < ρmax ∧ ρmax ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
      let F := (Q.S.whitney k).extMap ∘ preparedThinMap ρ a
      (∀ p : StandardHandle, ‖(p.1:Euc 2)‖ < 1 →
        F (handleToEuc4 p) ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      ∀ l, k ≠ l → ∀ p : StandardHandle,
        F (handleToEuc4 p) ∉ Set.range (Q.S.outerCollar l).collarMap := by
  classical
  let W := Q.S.whitney k
  let O₀ := (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
  let O₁ := ⋃ l : {l : Q.S.κ // k ≠ l}, Set.range (Q.S.outerCollar l.1).collarMap
  let O := O₀ ∪ O₁
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  letI : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  have hO₀ : IsClosed O₀ :=
    (isCompact_outerCollarClosedHalf.image (Q.S.outerCollar k).isEmbedding.continuous).isClosed
  have hO₁ : IsClosed O₁ :=
    (Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l => (isCompact_range (Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
  have hO : IsClosed O := hO₀.union hO₁
  let C : Set StandardHandle := {p | ‖(p.1:Euc 2)‖ ≤ a ∧ (p.2:Euc 2)=0}
  have hC : IsClosed C := (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
  letI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace StandardHandle := inferInstance
  have hCcpt : IsCompact (handleToEuc4 '' C) :=
    hC.isCompact.image isEmbedding_handleToEuc4.continuous
  let V := W.extMap ⁻¹' Oᶜ
  have hV : IsOpen V := hO.isOpen_compl.preimage W.contMDiff_extMap.continuous
  have hsub : handleToEuc4 '' C ⊆ V := by
    rintro z ⟨p,hp,rfl⟩
    change W.extMap (handleToEuc4 p) ∉ O
    rw [W.extMap_eq]
    have hp0 : p.2 = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hp.2
    have heq : W.framing p = W.core p.1 := by
      change W.framing p = W.framing (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
      exact congrArg W.framing (Prod.ext rfl hp0)
    rw [heq]
    rintro (h | h)
    · exact Q.central_core_clear k p.1 (hp.1.trans_lt (ha.trans (by norm_num))) h
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (Q.foreign_core_clear k l.1 l.2) ⟨p.1,rfl⟩ hl
  obtain ⟨ε,hε,hεV⟩ := hCcpt.exists_thickening_subset_open hV hsub
  let R := min 1 (ε/2)
  refine ⟨R,lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro ρ hρ hρR
  have hρ1 : ρ ≤ 1 := hρR.trans (min_le_left _ _)
  have hρε : ρ < ε := hρR.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hSmall (p : StandardHandle) (hp : ‖(p.1:Euc 2)‖ < a) :
      (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ O := by
    let p₀ : StandardHandle := (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
    have h₀ : handleToEuc4 p₀ ∈ handleToEuc4 '' C := ⟨p₀,⟨hp.le,rfl⟩,rfl⟩
    apply hεV
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀,h₀,?_⟩
    rw [dist_eq_norm]
    change ‖preparedThinMap ρ a (euc2ProdToEuc4 ((p.1:Euc 2),(p.2:Euc 2))) -
      euc2ProdToEuc4 ((p.1:Euc 2),0)‖ < ε
    rw [preparedThinMap_product_eq_v3,thinNormalScale_eq_rho (by linarith [ha] : 2*a < 1)
      (by linarith)]
    have hs := norm_euc2ProdToEuc4_sub_le (p.1:Euc 2) (ρ • (p.2:Euc 2)) (p.1:Euc 2) 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hρ] at hs
    exact (hs.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρε
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2*a) (2*‖(p.1:Euc 2)‖) • (p.2:Euc 2), by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ1 _).1)]
      exact mul_le_one₀ (thinNormalScale_bounds hρ1 _).2 (norm_nonneg _)
        (mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hMap (p : StandardHandle) :
      (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) = W.framing (mapH p) := by
    have hm : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 (mapH p) :=
      preparedThinMap_product_eq_v3 ρ a p.1 p.2
    exact (congrArg W.extMap hm).trans (W.extMap_eq (mapH p))
  constructor
  · intro p hp
    by_cases hge : a ≤ ‖(p.1:Euc 2)‖
    · change (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ O₀
      rw [hMap]
      exact Q.band_own_clear k (mapH p) (hStart.trans hge) hp
    · exact fun h => hSmall p (lt_of_not_ge hge) (Or.inl h)
  · intro l hkl p
    by_cases hge : a ≤ ‖(p.1:Euc 2)‖
    · change (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ _
      rw [hMap]
      exact Q.band_foreign_clear k l hkl (mapH p) (hStart.trans hge)
    · exact fun h => hSmall p (lt_of_not_ge hge) (Or.inr (Set.mem_iUnion.mpr ⟨⟨l,hkl⟩,h⟩))

/-- Actual base family at any permitted larger effective threshold,
with all original fields, and with an arbitrarily prescribed positive
upper bound on its admissible normal width. -/
def P1APunctureChoice_piece.baseFamilyBoundedAt_v3
    {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece Q k) (δ : C.Sizes)
    (a : ℝ) (hStart : Q.bandStart k≤a) (ha : a<1/2)
    (R : ℝ) (hR : 0<R) :
    {B : P1ABaseFamily_piece C δ a // B.ρmax≤R} :=
  Classical.choice (show Nonempty {B : P1ABaseFamily_piece C δ a // B.ρmax≤R} from by
    have hBand : ∀ p q : StandardHandle,
        ((p.2:Euc2)=0 ∨ a≤‖(p.1:Euc2)‖) →
        ((q.2:Euc2)=0 ∨ a≤‖(q.1:Euc2)‖) →
        ((p.2:Euc2)≠0 ∨ (q.2:Euc2)≠0) →
        (Q.S.whitney k).framing p=(Q.S.whitney k).framing q → p=q := by
      intro p q hp hq hn heq
      exact Q.band_regular_injective k p q (hp.imp id (hStart.trans))
        (hq.imp id (hStart.trans)) hn heq
    obtain ⟨r₁,hr₁,hr₁le,hOK⟩ := Q.exists_thinned_base k C.u δ.1 (C.size_half δ)
      (C.retained_core δ) ((Q.bandStart_pos k).trans_le hStart) ha hBand
    obtain ⟨r₂,hr₂,hr₂le,hSafe⟩ := Q.exists_collar_safe_thinning_at_v3 k a hStart ha
    let s := min (min r₁ r₂) R
    have hs : 0<s := lt_min (lt_min hr₁ hr₂) hR
    have hs₁ : s≤r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hs₂ : s≤r₂ := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨⟨⟨s,hs,hs₁.trans hr₁le,?_,?_⟩,min_le_right _ _⟩⟩
    · intro ρ hρ hρs
      obtain ⟨F,UF,rfl,hChart⟩ := hOK ρ hρ (hρs.trans hs₁)
      exact ⟨UF,hChart⟩
    · intro ρ hρ hρs
      exact hSafe ρ hρ (hρs.trans hs₂))

/-- The actual family of all retained base charts, before tubing, can
now be chosen with disjoint compact carriers and every original
baseFamily field. This discharges the fixed cross-band clearance
requirement without assuming extra geometry of arbitrary Q. -/
theorem P1APreparedStage3Output_piece.exists_disjoint_base_families_v3
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (δ : ∀ k : Q.S.κ, (Q.choosePunctures hCross hAway k).Sizes) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (a : Q.S.κ → ℝ) (B : ∀ k : Q.S.κ, P1ABaseFamily_piece (C k) (δ k) (a k))
      (N : Q.S.κ → Set M),
      (∀ k, Q.bandStart k<a k ∧ a k<1/2) ∧
      (∀ k, IsCompact (N k)) ∧ Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, Disjoint (N k) (stage3WhitneyObstacle P Q.S.F')) ∧
      (∀ k, HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (N k)) ∧
      (∀ k (ρ : (B k).Thinning),
        (B k).F ρ '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j : Fin (C k).g, (δ k).1 j≤‖(p.1:Euc2)-(C k).u j‖}) ⊆ interior (N k)) := by
  obtain ⟨a,R,N,ha,hR,hNcpt,hNPW,hNLF,hNK,hNsmall,hSub⟩ :=
    Q.exists_disjoint_free_thinned_bases hCross hAway δ
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamilyBoundedAt_v3 (δ k) (a k) (ha k).1.le (ha k).2
    (R k) (hR k).1
  refine ⟨a,fun k => (B k).1,N,ha,hNcpt,hNPW,hNLF,hNK,hNsmall,?_⟩
  intro k ρ
  exact hSub k ρ.1 ρ.2.1 (ρ.2.2.trans (B k).2)

#print axioms P1APreparedStage3Output_piece.exists_collar_safe_thinning_at_v3
#print axioms P1APunctureChoice_piece.baseFamilyBoundedAt_v3
#print axioms P1APreparedStage3Output_piece.exists_disjoint_base_families_v3
end Poincare4DModern.Core
