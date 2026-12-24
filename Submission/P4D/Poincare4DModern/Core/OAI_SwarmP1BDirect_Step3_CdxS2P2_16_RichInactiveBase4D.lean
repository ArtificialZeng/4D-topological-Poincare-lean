import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_15_RichOriginalBaseClear4D
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- Closed part of the base kept fixed during all plus-side pushdowns. -/
def cdxS2P2_baseRestModel {T : Tower} (dec : SixLevelTowerDecomp T) : Set complexTwoSpace :=
  dec.r₁.support ∪ (⋃ i, (dec.r₂ i).support) ∪
    ⋃ i, ⋃ j : {j : (dec.r₂ i).Outlet // dec.isPlus2 j = false}, (dec.h₂ i j.1).support

theorem cdxS2P2_baseRestModel_props {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) :
    IsCompact (cdxS2P2_baseRestModel dec) ∧
    cdxS2P2_baseRestModel dec ⊆ T.support ∧
    T.support ⊆ cdxS2P2_baseRestModel dec ∪
      ⋃ i, ⋃ j : {j : (dec.r₂ i).Outlet // dec.isPlus2 j = true}, (dec.h₂ i j.1).support ∧
    (∀ i (j : (dec.r₂ i).Outlet), dec.isPlus2 j = true →
      Disjoint (cdxS2P2_baseRestModel dec) (dec.h₂ i j).interiorSupport) := by
  classical
  have hA : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have hA₂ (i : dec.r₁.Outlet) : (Tower.attach (dec.r₂ i) (dec.h₂ i)).Admissible :=
    dec.eq₂ i ▸ hA.sub i
  have h1 (i : dec.r₁.Outlet) : (dec.h₁ i).support ⊆ T.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i
  have h2 (i : dec.r₁.Outlet) (j : (dec.r₂ i).Outlet) :
      (dec.h₂ i j).support ⊆ (dec.h₁ i).support :=
    congrArg Tower.support (dec.eq₂ i) ▸ Tower.child_subset _ j
  have hR2 (i : dec.r₁.Outlet) : (dec.r₂ i).support ⊆ (dec.h₁ i).support :=
    congrArg Tower.support (dec.eq₂ i) ▸ Tower.stage _
  refine ⟨(dec.r₁.compact_support.union (isCompact_iUnion fun i => (dec.r₂ i).compact_support)).union
    (isCompact_iUnion fun i => isCompact_iUnion fun j => (dec.h₂ i j.1).compact_support),
    union_subset (union_subset
      (congrArg Tower.support dec.eq₁ ▸ Tower.stage _)
      (iUnion_subset fun i => (hR2 i).trans (h1 i)))
      (iUnion_subset fun i => iUnion_subset fun j => (h2 i j.1).trans (h1 i)), ?_, ?_⟩
  · intro x hx
    rw [dec.eq₁, Tower.support] at hx
    rcases hx with hR | hChildren
    · exact Or.inl (Or.inl (Or.inl hR))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hChildren
      rw [dec.eq₂ i, Tower.support] at hi
      rcases hi with hr | hi
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hr⟩)))
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hi
        cases hp : dec.isPlus2 j
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨j,hp⟩,hj⟩⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨j,hp⟩,hj⟩⟩)
  · intro i j hp
    have hInt : (dec.h₂ i j).interiorSupport ⊆ (dec.h₁ i).interiorSupport :=
      (dec.h₂ i j).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ i) ▸ (hA₂ i).inside j)
    refine Disjoint.union_left (Disjoint.union_left
      ((hA.interior_disjoint i).symm.mono_right hInt) ?_) ?_
    · apply disjoint_iUnion_left.mpr
      intro i'
      by_cases heq : i' = i
      · subst i'; exact ((hA₂ i).interior_disjoint j).symm
      · exact (hA.sibling_interior_disjoint (Ne.symm heq)).symm.mono (hR2 i') hInt
    · apply disjoint_iUnion_left.mpr
      intro i'
      apply disjoint_iUnion_left.mpr
      intro j'
      by_cases heq : i' = i
      · subst i'
        have hj : j ≠ j'.1 := by intro h; rw [h, j'.2] at hp; contradiction
        exact ((hA₂ i).sibling_interior_disjoint hj).symm
      · exact (hA.sibling_interior_disjoint (Ne.symm heq)).symm.mono (h2 i' j'.1) hInt

def cdxS2P2_rich_baseRest
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) (k : OG.κ) : Set M :=
  (P1.T6₁ k).Φ '' (cdxS2P2_baseRestModel (P1.dec₁ k) ∪ (P1.T6₁ k).L) ∪
    range (P1.T6₁ k).collar.collarMap

set_option maxHeartbeats 1000000 in
/-- Closed global inactive base; avoids every plus-cap core and the strict
interior of every plus subtree, while covering every non-plus base piece. -/
theorem cdxS2P2_rich_baseRest_props
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1) :
    let Z := ⋃ k, cdxS2P2_rich_baseRest P1 k
    IsClosed Z ∧
    (∀ k t, Disjoint (range (P1.cap7_pos k t).disc.disc.core) Z) ∧
    (∀ h : P181S3PlusHdl P1.T6₁ P1.dec₁,
      Disjoint Z ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport)) ∧
    (∀ k, (P1.T6₁ k).baseCarrier ⊆ Z ∪
      ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁,
        (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
  classical
  intro Z
  have hRest (k : OG.κ) := cdxS2P2_baseRestModel_props (P1.dec₁ k) (P1.T6₁ k).admissible
  have hsub (k : OG.κ) : cdxS2P2_rich_baseRest P1 k ⊆ (P1.T6₁ k).baseCarrier :=
    union_subset_union (image_mono (union_subset_union_left _ (hRest k).2.1)) subset_rfl
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hcpt (k : OG.κ) : IsCompact (cdxS2P2_rich_baseRest P1 k) :=
    (((hRest k).1.union (P1.T6₁ k).compactL).image_of_continuousOn
      ((P1.T6₁ k).smooth.continuousOn.mono ((union_subset_union_left _ (hRest k).2.1).trans (P1.T6₁ k).base_sub))).union
      (isCompact_range (P1.T6₁ k).collar.isEmbedding.continuous)
  have hInterior (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
      Disjoint (cdxS2P2_rich_baseRest P1 h.1)
        ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) := by
    let k := h.1
    let d := P1.dec₁ k
    let t := P1.T6₁ k
    have h2sub : (d.h₂ h.2.1 h.2.2.1).interiorSupport ⊆ (d.h₁ h.2.1).support :=
      (d.h₂ h.2.1 h.2.2.1).nostrict.trans (congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ _)
    have h1sub : (d.h₁ h.2.1).support ⊆ t.tower.support :=
      congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ _
    have hCL := (cdxS2P2_rich_collar_clear P1 hCol k h.2.1).mono_right (image_mono h2sub)
    rw [cdxS2P2_rich_baseRest,image_union]
    refine Disjoint.union_left (Disjoint.union_left ?_ (hCL.mono_left subset_union_right))
      (hCL.mono_left subset_union_left)
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    have hxy := t.injective (t.base_sub (Or.inl ((hRest k).2.1 hx)))
      (t.base_sub (Or.inl (h1sub (h2sub hy)))) heq.symm
    exact disjoint_left.mp ((hRest k).2.2.2 h.2.1 h.2.2.1 h.2.2.2) hx (hxy ▸ hy)
  have hI (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
      Disjoint Z ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) := by
    apply disjoint_iUnion_left.mpr
    intro k
    by_cases he : k = h.1
    · subst k; exact hInterior h
    · refine (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ he).mono (hsub k) ?_
      let d := P1.dec₁ h.1
      have hh2 : (d.h₂ h.2.1 h.2.2.1).support ⊆ (d.h₁ h.2.1).support :=
        congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ _
      have hh1 : (d.h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
        congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ _
      exact (image_mono (((d.h₂ h.2.1 h.2.2.1).nostrict.trans
        (hh2.trans hh1)).trans subset_union_left)).trans subset_union_left
  refine ⟨(p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
    (by omega) (by omega) _ (fun k x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) (hsub k hx))).isClosed_iUnion
    (fun k => (hcpt k).isClosed), ?_, hI, ?_⟩
  · intro k t
    rw [disjoint_left]
    rintro _ ⟨u,rfl⟩ hx
    by_cases hu : ‖u.1‖ < 1
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      exact cdxS2P2_rich_original_open_core_clear P1 k t u (mem_ball_zero_iff.mpr hu) l (hsub l hl)
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb : (P1.cap7_pos k t).disc.disc.core u ∈
          (P1.T6₁ k).Φ '' ((P1.T6₁ k).tower.terminalBoundary t.1).support :=
        (p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos k t)) ▸ ⟨u,hu1,rfl⟩
      let j := ((P1.dec₁ k).terminalToSigma t.1).1
      let h : P181S3PlusHdl P1.T6₁ P1.dec₁ := ⟨k,j.1,⟨j.2.1,t.2⟩⟩
      exact disjoint_left.mp (hI h) hx (image_mono
        (cdxS2P2_plus_terminal_interior (P1.dec₁ k) (P1.T6₁ k).admissible t.1) hb)
  · intro k x hx
    rcases hx with ⟨z,hz | hz,rfl⟩ | hc
    · rcases (hRest k).2.2.1 hz with hR | hPlus
      · exact Or.inl (mem_iUnion.mpr ⟨k,Or.inl ⟨z,Or.inl hR,rfl⟩⟩)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hPlus
        obtain ⟨j,hj⟩ := mem_iUnion.mp hi
        exact Or.inr (mem_iUnion.mpr ⟨⟨k,i,j⟩,⟨z,hj,rfl⟩⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨k,Or.inl ⟨z,Or.inr hz,rfl⟩⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨k,Or.inr hc⟩)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_baseRestModel_props
#print axioms Poincare4DModern.Core.cdxS2P2_rich_baseRest_props
