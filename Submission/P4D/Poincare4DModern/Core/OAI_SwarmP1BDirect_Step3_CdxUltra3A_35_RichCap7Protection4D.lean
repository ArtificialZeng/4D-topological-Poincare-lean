import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_34_RichFiniteClearDriver4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Retagged positive cap protection facts for the local kernel

All pair-intersection bounds are transported from Stage 0 through the
terminal equivalence. The locally finite union formulation avoids requiring
an arbitrary compact subset to have a finite cap preimage.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private close3A_locallyFinite_finite_inter_compact from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section RichCap7Protection

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

theorem cdxUltra3A_richCap7_open_own
    (a : CdxUltra3APlusTerm P1) (u : Euc2) (hu : ‖u‖ < 1) :
    (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∉ (P1.T6₁ a.1).baseCarrier := by
  intro hB
  let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
  have hcore : (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (P1.cap7_pos a.1 a.2).disc.disc.core uD :=
    (P1.cap7_pos a.1 a.2).disc.disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [hcore, P1.hcap7_pos_core a.1 a.2 uD] at hB
  rcases P1.hbase_sub a.1 hB with hOld | hU
  · exact disjoint_left.mp (S0.cap7_open_base a.1 (P1.ePlusTerm a.1 a.2).1 a.1)
      ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ hOld
  · rcases mem_iUnion.mp hU with ⟨i₁', hi₁'⟩
    exact disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 a.1 i₁' (P1.ePlusTerm a.1 a.2).1 (P1.ePlusTerm a.1 a.2).2)
      (subset_closure hi₁') (mem_range_self uD)

theorem cdxUltra3A_richCap7_foreign_base
    (a : CdxUltra3APlusTerm P1) (l : OG.κ) (hne : a.1 ≠ l) :
    Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core) (P1.T6₁ l).baseCarrier := by
  have hEq : range (P1.cap7_pos a.1 a.2).disc.disc.core =
      range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.core := by
    ext y; simp [P1.hcap7_pos_core]
  rw [hEq]
  exact Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right
    ((S0.cap7_foreign_base a.1 (P1.ePlusTerm a.1 a.2).1 l hne).mono_left (S0.cap7_gp a.1 _).disc.disc.range_core_subset)
    (disjoint_iUnion_right.mpr fun j₁ =>
      (P0.U_clean_disj_for_cap7 l j₁ a.1 hne.symm (P1.ePlusTerm a.1 a.2).1).symm.mono_right subset_closure))

/-- Retagging embeds the positive terminal index into the original terminal index. -/
def cdxUltra3A_cap7Orig (a : CdxUltra3APlusTerm P1) :
    Σ k : OG.κ, (C1.T6 k).tower.Terminal :=
  ⟨a.1, (P1.ePlusTerm a.1 a.2).1⟩

theorem cdxUltra3A_cap7Orig_inj :
    Injective (cdxUltra3A_cap7Orig P1) := by
  rintro ⟨k,t⟩ ⟨l,s⟩ he
  have hkl : k = l := congrArg Sigma.fst he
  subst l
  have hts : (P1.ePlusTerm k t).1 = (P1.ePlusTerm k s).1 :=
    eq_of_heq (Sigma.mk.inj he).2
  have ht : t = s := (P1.ePlusTerm k).injective (Subtype.ext hts)
  subst s
  rfl

theorem cdxUltra3A_richCap7_pair_finite
    (a b : CdxUltra3APlusTerm P1) :
    {p : ClosedD2 × ClosedD2 | (a,p.1) ≠ (b,p.2) ∧
      (P1.cap7_pos a.1 a.2).disc.disc.core p.1 = (P1.cap7_pos b.1 b.2).disc.disc.core p.2}.Finite := by
  refine (S0.cap7_fin (cdxUltra3A_cap7Orig P1 a) (cdxUltra3A_cap7Orig P1 b)).subset ?_
  intro p hp
  refine ⟨fun he => hp.1 (Prod.ext (cdxUltra3A_cap7Orig_inj P1 (Prod.mk.inj he).1) (Prod.mk.inj he).2), ?_⟩
  simpa only [cdxUltra3A_cap7Orig, P1.hcap7_pos_core] using hp.2

theorem cdxUltra3A_richCap7_preimage_other_finite
    (a b : CdxUltra3APlusTerm P1) (hne : a ≠ b) :
    {u : ClosedD2 | (P1.cap7_pos a.1 a.2).disc.disc.core u ∈
      range (P1.cap7_pos b.1 b.2).disc.disc.core}.Finite := by
  refine ((cdxUltra3A_richCap7_pair_finite P1 a b).image Prod.fst).subset ?_
  rintro u ⟨v, hv⟩
  exact ⟨(u,v), ⟨fun he => hne (Prod.mk.inj he).1, hv.symm⟩, rfl⟩

/-- A given cap has finitely many preimages of all other positive cap cores,
even if the family is infinite. -/
theorem cdxUltra3A_richCap7_preimage_union_finite
    (a : CdxUltra3APlusTerm P1) :
    {u : ClosedD2 | (P1.cap7_pos a.1 a.2).disc.disc.core u ∈
      ⋃ (b : CdxUltra3APlusTerm P1) (_ : b ≠ a), range (P1.cap7_pos b.1 b.2).disc.disc.core}.Finite := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hLF : LocallyFinite (fun b : CdxUltra3APlusTerm P1 => range (P1.cap7_pos b.1 b.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1) (by omega) (by omega)
      _ (cdxUltra3A_richCap7_mixed P1)
  let B : Set (CdxUltra3APlusTerm P1) :=
    {b | (range (P1.cap7_pos b.1 b.2).disc.disc.core ∩ range (P1.cap7_pos a.1 a.2).disc.disc.core).Nonempty}
  have hB : B.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF (isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous)
  have hB' : (B \ {a}).Finite := hB.sdiff
  refine (hB'.biUnion fun b hb =>
    cdxUltra3A_richCap7_preimage_other_finite P1 a b (Ne.symm (fun h => hb.2 (mem_singleton_iff.mpr h)))).subset ?_
  rintro u hu
  rcases mem_iUnion₂.mp hu with ⟨b,hne,h⟩
  exact mem_iUnion₂.mpr ⟨b, ⟨⟨_,h,mem_range_self u⟩, fun hb => hne (mem_singleton_iff.mp hb)⟩, h⟩

theorem cdxUltra3A_richCap7_bdy_disj_Wh
    (a : CdxUltra3APlusTerm P1) (h : CdxUltra3ARichHdl P1) :
    Disjoint ((P1.T6₁ a.1).Φ '' ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).support) (P1.W_h h) := by
  rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos a.1 a.2)]
  exact (P1.hWh_disj_cap7 h a.1 a.2).symm.mono_left (image_subset_range _ _)

end RichCap7Protection
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_open_own
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_foreign_base
#print axioms Poincare4DModern.Core.cdxUltra3A_cap7Orig_inj
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_pair_finite
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_preimage_other_finite
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_preimage_union_finite
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_bdy_disj_Wh
