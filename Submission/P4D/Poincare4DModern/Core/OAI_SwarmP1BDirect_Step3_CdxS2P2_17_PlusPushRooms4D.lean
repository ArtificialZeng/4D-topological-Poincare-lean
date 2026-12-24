import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_16_RichInactiveBase4D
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

/-- The full cleaned Stage-2 dual carrier meets its own base only
on the Stage-2 surface. This controls arbitrary supplied clean spheres,
not only a particular producer's output. -/
theorem cdxS2P2_stage2Dual_base_inter
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i) :
    S.closedCarrier ∩ T6.baseCarrier ⊆ T6.Φ '' (dec.r₂ i).surface.image := by
  rintro x ⟨((hD | hM) | hV) | hF,hb⟩
  · exact (disjoint_left.mp S.Δ_clV_disj_base (Or.inl hD) hb).elim
  · obtain ⟨p,rfl⟩ := hM
    have hF := S.M_base_loc p hb
    obtain ⟨u,_,hu⟩ := hF
    exact by
      by_contra hn
      exact disjoint_left.mp S.F_disj_other_base (S.F_patch.range_core_subset ⟨u,hu⟩) ⟨hb,hn⟩
  · exact (disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) hb).elim
  · by_contra hn
    exact disjoint_left.mp S.F_disj_other_base hF ⟨hb,hn⟩

/-- All clean spheres avoid the active interior of every plus subtree. -/
theorem cdxS2P2_clean_disj_plus_interior
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier) :
    ∀ k i (h : P181S3PlusHdl P1.T6₁ P1.dec₁),
      Disjoint (S_clean k i).closedCarrier
        ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) := by
  have hRest := (cdxS2P2_rich_baseRest_props P1 hCol).2.2.1
  intro k i h
  have hB : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport ⊆
      (P1.T6₁ h.1).baseCarrier := by
    let d := P1.dec₁ h.1
    have hh2 : (d.h₂ h.2.1 h.2.2.1).support ⊆ (d.h₁ h.2.1).support :=
      congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ _
    have hh1 : (d.h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ _
    exact (image_mono (((d.h₂ h.2.1 h.2.2.1).nostrict.trans
      (hh2.trans hh1)).trans subset_union_left)).trans subset_union_left
  by_cases hk : k = h.1
  · subst k
    rw [disjoint_left]
    intro x hx hI
    have hR2 := cdxS2P2_stage2Dual_base_inter (S_clean h.1 i) ⟨hx,hB hI⟩
    obtain ⟨z,hz,he⟩ := hR2
    exact disjoint_left.mp (hRest h) (mem_iUnion.mpr ⟨h.1,Or.inl ⟨z,
      Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ((P1.dec₁ h.1).r₂ i).body hz⟩))),he⟩⟩) hI
  · exact (hSfor k i h.1 hk).mono_right hB

/-- Distinct plus branches can be isolated in pairwise disjoint open rooms. -/
theorem cdxS2P2_rich_plus_subtree_rooms
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let B (h : H) := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
    ∃ R : H → Set M,
      (∀ h, IsOpen (R h)) ∧ (∀ h, B h ⊆ R h) ∧
      (∀ h, R h ⊆ H5.U h.1) ∧
      Pairwise (fun h j => Disjoint (R h) (R j)) ∧ LocallyFinite R := by
  classical
  intro H B
  have hSubT (h : H) : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).tower.support := by
    let d := P1.dec₁ h.1
    exact (congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1).trans
      (congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ h.2.1)
  have hW (h : H) : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).W :=
    (hSubT h).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
  have hBU (h : H) : B h ⊆ H5.U h.1 :=
    (image_mono (hW h)).trans (P1.T6₁ h.1).image_sub
  have hBcpt (h : H) : IsCompact (B h) :=
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn ((P1.T6₁ h.1).smooth.continuousOn.mono (hW h))
  have hBpw : Pairwise (fun h j : H => Disjoint (B h) (B j)) := by
    rintro ⟨k,i,j⟩ ⟨l,i',j'⟩ hne
    by_cases hk : k = l
    · subst l
      let d := P1.dec₁ k
      have hA : (Tower.attach d.r₁ d.h₁).Admissible := d.eq₁ ▸ (P1.T6₁ k).admissible
      have hA₂ (a : d.r₁.Outlet) : (Tower.attach (d.r₂ a) (d.h₂ a)).Admissible :=
        d.eq₂ a ▸ hA.sub a
      have hSup : Disjoint (d.h₂ i j.1).support (d.h₂ i' j'.1).support := by
        by_cases hi : i = i'
        · subst i'
          have hj : j.1 ≠ j'.1 := fun eq => hne (by congr; exact Subtype.ext eq)
          rw [(d.h₂ i j.1).support_eq_union, disjoint_union_left]
          refine ⟨(hA₂ i).sibling_interior_disjoint hj, ?_⟩
          rw [(d.h₂ i j'.1).support_eq_union, disjoint_union_right]
          refine ⟨((hA₂ i).interior_disjoint j'.1).symm.mono_left
            (((hA₂ i).entry_interiorSupport j.1).trans (d.r₂ i).nostrict), ?_⟩
          rw [((hA₂ i).entry j.1).framedCircle_image_eq, ((hA₂ i).entry j'.1).framedCircle_image_eq]
          have hf (a : {j : (d.r₂ i).Outlet // d.isPlus2 j = true}) :
              a.1.1.2 = TorusFactor.first := by
            have hp := a.2
            unfold SixLevelTowerDecomp.isPlus2 at hp
            cases ha : a.1.1.2 <;> simp [ha] at hp ⊢
          have hs : j.1.1.1 ≠ j'.1.1.1 := by
            intro he
            exact hj (Subtype.ext (Prod.ext he ((hf j).trans (hf j').symm)))
          let S := (d.r₂ i).surface
          rw [TowerStage.outletCircle,TowerStage.outletCircle,
            (S.outgoingBoundary j.1.1).image_eq_range_circle,
            (S.outgoingBoundary j'.1.1).image_eq_range_circle]
          rw [disjoint_left]
          rintro _ ⟨v,rfl⟩ ⟨w,he⟩
          have hEq : S.sites.generatingCircle j.1.1.1.1 j.1.1.2 v =
              S.sites.generatingCircle j'.1.1.1.1 j'.1.1.2 w :=
            S.embeddingOn_parametrization.injOn
              (S.sites.axisCircles_subset_interior (S.sites.generatingCircle_axisCircles j.1.1.1.2 _ v)).1
              (S.sites.axisCircles_subset_interior (S.sites.generatingCircle_axisCircles j'.1.1.1.2 _ w)).1
              (by simpa only [FramedSurface.circle_outgoingBoundary,Function.comp_apply] using he.symm)
          exact disjoint_left.mp
            (S.sites.pairwiseDisjoint_torus_images j.1.1.1.2 j'.1.1.1.2 (fun he => hs (Subtype.ext he)))
            ⟨_,puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes _ v)),rfl⟩
            ⟨_,puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes _ w)),hEq.symm⟩
        · exact (hA.sibling_interior_disjoint hi).mono
            (congrArg Tower.interiorSupport (d.eq₂ i) ▸ (hA₂ i).inside j.1)
            (congrArg Tower.support (d.eq₂ i') ▸ Tower.child_subset _ j'.1)
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact disjoint_left.mp hSup hx ((P1.T6₁ k).injective (hW ⟨k,i,j⟩ hx) (hW ⟨k,i',j'⟩ hy) he.symm ▸ hy)
    · exact (H5.U_pw hk).mono (hBU _) (hBU _)
  obtain ⟨R,hRo,hBR,hRU,hRpw⟩ := step1_locallyFinite_disjoint_open_nbhds B (fun h => H5.U h.1)
    hBcpt (fun h => H5.U_open h.1) hBU hBpw
    (p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun k h => B ⟨k,h⟩) (fun k h x hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ k) (hBU ⟨k,h⟩ hx)))
  exact ⟨R,hRo,hBR,hRU,hRpw,
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun k h => R ⟨k,h⟩) (fun k h x hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ k) (hRU ⟨k,h⟩ hx))⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_stage2Dual_base_inter
#print axioms Poincare4DModern.Core.cdxS2P2_clean_disj_plus_interior
#print axioms Poincare4DModern.Core.cdxS2P2_rich_plus_subtree_rooms
