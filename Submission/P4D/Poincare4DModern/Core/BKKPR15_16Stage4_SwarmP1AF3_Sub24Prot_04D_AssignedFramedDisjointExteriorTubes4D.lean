/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04A_ExteriorShellBaseBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G1_AssignedDisjointExteriorTubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `Sub24Prot_04D`: Countable & Assigned Pairwise-Disjoint Full-Framed 4D Exterior Donor Tubes
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04D_AssignedFramedDisjointExteriorTubes4D`)

Upgrades compiled `CdxAstraV3B_02G` / `CdxAstraV3B_02G1` from 2D base-side core circles to
**pairwise-disjoint, locally-finite, full-framed 4D `attachingRegion` torus-side-to-pole exterior
annuli** (`Cdx25B2RegularAnnulus M`) using `Sub24Prot_04A.sub24Prot_04A_exterior_seam_to_pole_factory`:

1. **`sub24Prot_04D_countable_framed_exterior_tubes`**:
   For any countable family of Stage-1 `.parallelTorus` punctures `(k i, j i)`, strict retained
   poles `z i ∈ OpenD2`, normal orientation bits `flipW i : Bool`, arbitrary pole-radius caps
   `ρ_cap i > 0`, and closed obstacles `Z i`, produces pairwise-disjoint locally-finite
   `A : J → Cdx25B2RegularAnnulus M` whose:
   - `s = 1` rim sits **full-framed (`∀ q : attachingRegion`) strictly on the torus side** of the
     Stage-1 seam (`1/4 < ‖q_inv u‖ < 1/4 + 1/1024`), identified pointwise with BOTH
     `(S1.B.base (k i)).F (S1.ρ (k i))` and `(S1.t (k i)).torusMap (j i) ∘ torusChordMap`,
   - `s = 3/2` rim sits **full-framed (`∀ q : attachingRegion`) at the donor pole**
     `(S1.B.base (k i)).F (S1.ρ (k i)) (z i + ρ_pole • tgReflY2D (flipW i) ξ, R_hi • θ)`
     with `0 < ρ_pole ≤ ρ_cap i` and `1 < R_lo < R_hi < 9/8`,
   - entire closed image sits inside `interior (S1.B.N (k i))` with loop-fill control diameter and
     clears `(⋃ m, (S1.T m).stage.toThickened.thickening) ∪ cdxAstraV3B_donorTubeObstacle sep ∪ Z i`.

2. **`sub24Prot_04D_assigned_framed_disjoint_exterior_tubes`**:
   Applies (1) simultaneously to both flanks `Bool × S2BPuncIdx Sel` of any two donor banks
   `R : Bool → CdxAstraV3BDonorFamily Sel`, delivering pairwise-disjoint locally-finite full-framed
   4D exterior tubes clearing EVERY thinned donor body `(((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D`,
   all Stage-1 thickenings, `cdxAstraV3B_donorTubeObstacle sep` (hence full `v6StepDKbB Qv`), and
   any closed obstacle `Z`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- **Countable Pairwise-Disjoint Full-Framed 4D Exterior Tubes (`sub24Prot_04D_countable_framed_exterior_tubes`)**:
Full-framed 4D torus-side-to-pole upgrade of `CdxAstraV3B_02G.cdxAstraV3B_disjoint_halfway_exterior_tubes`. -/
theorem sub24Prot_04D_countable_framed_exterior_tubes
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    {J : Type} [Countable J] (k : J → Qv.Q.S.κ) (j : ∀ i, Fin (S1.C (k i)).g)
    (hp : ∀ i, S1.isParTorus (k i) (j i)) (z : J → ClosedD2)
    (hz : ∀ i, ‖(z i).1‖ < 1)
    (hzc : ∀ i m, (S1.δ (k i)).1 m < ‖(z i).1 - (S1.C (k i)).u m‖)
    (flipW : J → Bool) (ρ_cap : J → ℝ) (hρcap : ∀ i, 0 < ρ_cap i)
    (Z : J → Set M) (hZ : ∀ i, IsClosed (Z i))
    (hZ_base : ∀ i, Disjoint (S1.B.swarmRetainedBase S1.ρ (k i)) (Z i))
    (hZ_tor : ∀ i, Disjoint ((S1.t (k i)).torusMap (j i) '' modelPuncturedTorus4D) (Z i)) :
    ∃ A : J → Cdx25B2RegularAnnulus M,
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      ((∀ l, {i : J | k i = l}.Finite) → LocallyFinite (fun i => (A i).F '' cdx25B_annulus)) ∧
      ∀ i,
        let Φ_B := (S1.B.base (k i)).F (S1.ρ (k i))
        ∃ (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ (k i)).1 (j i) < ‖u - (S1.C (k i)).u (j i)‖ ∧
            ‖u - (S1.C (k i)).u (j i)‖ < (S1.δ (k i)).1 (j i) ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C (k i)).u (j i)) ((S1.δ (k i)).1 (j i)) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C (k i)).u (j i)) ((S1.δ (k i)).1 (j i)) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t (k i)).torusMap (j i) (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C (k i)).u (j i)) ((S1.δ (k i)).1 (j i)) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 ((z i).1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N (k i)) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              cdxAstraV3B_donorTubeObstacle sep ∪ Z i) := by
  classical
  let B := ⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening
  let carrier (A : Cdx25B2RegularAnnulus M) := A.F '' cdx25B_annulus
  let Good (i : J) (A : Cdx25B2RegularAnnulus M) : Prop :=
    let Φ_B := (S1.B.base (k i)).F (S1.ρ (k i))
    ∃ (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
      0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
      (∀ u ∈ Metric.closedBall a_exit δ_out,
        (1 - 1 / 128 : ℝ) * (S1.δ (k i)).1 (j i) < ‖u - (S1.C (k i)).u (j i)‖ ∧
        ‖u - (S1.C (k i)).u (j i)‖ < (S1.δ (k i)).1 (j i) ∧
        1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C (k i)).u (j i)) ((S1.δ (k i)).1 (j i)) u‖ ∧
        ‖sub24Prot_collarQInv b_q ((S1.C (k i)).u (j i)) ((S1.δ (k i)).1 (j i)) u‖ < 1 / 4 + 1 / 1024) ∧
      (∀ q : attachingRegion,
        let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
        A.F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
        A.F (handleToEuc4 q.1) = (S1.t (k i)).torusMap (j i) (torusChordMap (euc2ProdToEuc4
          (sub24Prot_collarQInv b_q ((S1.C (k i)).u (j i)) ((S1.δ (k i)).1 (j i)) u_q,
            R_lo • q.1.1.1)))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_B (euc2ProdToEuc4 ((z i).1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
            R_hi • q.1.1.1))) ∧
      carrier A ⊆ interior (S1.B.N (k i)) ∧
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (carrier A) ∧
      Disjoint (carrier A) (B ∪ cdxAstraV3B_donorTubeObstacle sep ∪ Z i)
  let T i := {A : Cdx25B2RegularAnnulus M // Good i A}
  have hBase_sub_B (i : J) : S1.B.swarmRetainedBase S1.ρ (k i) ⊆ B := by
    intro p hp
    refine mem_iUnion.mpr ⟨k i, ?_⟩
    rw [S1.stage1_thickening_eq]; exact Or.inl hp
  have hTor_sub_B (i : J) : (S1.t (k i)).torusMap (j i) '' modelPuncturedTorus4D ⊆ B := by
    intro p hp
    refine mem_iUnion.mpr ⟨k i, ?_⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j i, hp⟩)
  have fresh (i : J) (F : Set M) (hF : IsClosed F) (hFB : Disjoint B F) :
      ∃ a : T i, Disjoint (carrier a.1) F := by
    obtain ⟨b_q, _, ε_ext, ρ_max, _, _, _, _, hε0, hε8, hρmax0, hFac⟩ :=
      sub24Prot_04A_exterior_seam_to_pole_factory (sep := sep) hCar hClear.1.1 hClear.1.2.2.1 H
        (k i) (j i) (hp i) (z i) (hz i) (hzc i) (Z i ∪ F) ((hZ i).union hF)
        ((hZ_base i).union_right (hFB.mono_left (hBase_sub_B i)))
        ((hZ_tor i).union_right (hFB.mono_left (hTor_sub_B i)))
    let R_lo : ℝ := 1 + ε_ext / 3
    let R_hi : ℝ := 1 + 2 * ε_ext / 3
    let ρ_pole : ℝ := min ρ_max (ρ_cap i)
    obtain ⟨a_exit, δ_out, A, hδ0, hball, hIn, hOut, _, hSubN, hDiam, hDisj⟩ :=
      hFac (R_lo := R_lo) (R_hi := R_hi) (ρ_pole := ρ_pole) (flipW i)
        (by dsimp only [R_lo]; linarith) (by dsimp only [R_lo, R_hi]; linarith)
        (by dsimp only [R_hi]; linarith) (lt_min hρmax0 (hρcap i)) (min_le_left _ _)
    have hClear_good : Disjoint (carrier A) (B ∪ cdxAstraV3B_donorTubeObstacle sep ∪ Z i) := by
      refine hDisj.mono_right ?_
      rintro x ((hB | ((hW | hV) | hM1)) | hZi)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hB)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
      · exact Or.inl (Or.inl (Or.inr hV))
      · exact Or.inl (Or.inr hM1)
      · exact Or.inr (Or.inl hZi)
    have hClear_F : Disjoint (carrier A) F :=
      hDisj.mono_right (fun _ hx => Or.inr (Or.inr hx))
    exact ⟨⟨A, b_q, a_exit, δ_out, ρ_pole, R_lo, R_hi, hδ0, lt_min hρmax0 (hρcap i),
      min_le_right _ _, by dsimp only [R_lo]; linarith, by dsimp only [R_lo, R_hi]; linarith,
      by dsimp only [R_hi]; linarith, hball, hIn, hOut, hSubN, hDiam, hClear_good⟩, hClear_F⟩
  have free (i : J) (u : T i) : Disjoint B (carrier u.1) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd⟩ := u.2
    exact (hd.mono_right (subset_union_left.trans subset_union_left)).symm
  obtain ⟨e, hinj⟩ := Countable.exists_injective_nat J
  have step (i : J) (past : ∀ l : J, e l < e i → T l) :
      ∃ a : T i, ∀ l (h : e l < e i), Disjoint (carrier a.1) (carrier (past l h).1) := by
    let L := {l : J // e l < e i}
    let _ : Finite L := Finite.of_injective (fun l : L => (⟨e l.1, l.2⟩ : Fin (e i)))
      (fun _ _ h => Subtype.ext (hinj (congrArg Fin.val h)))
    let F (l : L) := carrier (past l.1 l.2).1
    have hF (l : L) : IsClosed (F l) := (cdx25B_annulus_compact.image_of_continuousOn
      ((past l.1 l.2).1.hcd.continuousOn.mono (past l.1 l.2).1.hSub)).isClosed
    obtain ⟨a, h⟩ := fresh i (⋃ l, F l) (isClosed_iUnion_of_finite hF)
      (disjoint_iUnion_right.mpr (fun l => free l.1 (past l.1 l.2)))
    exact ⟨a, fun l hl => h.mono_right (subset_iUnion F ⟨l, hl⟩)⟩
  obtain ⟨f, hf, _⟩ := stage3_exists_ordered_compatible_family (A := T) e
    (fun _ _ a b => Disjoint (carrier a.1) (carrier b.1)) (fun _ _ _ _ _ _ => True)
    (fun i => (fresh i ∅ isClosed_empty (Set.disjoint_empty B)).nonempty)
    (fun i prev _ => by obtain ⟨a, h⟩ := step i prev; exact ⟨a, h, fun _ _ _ _ _ => trivial⟩)
  refine ⟨fun i => (f i).1, ?_, ?_, fun i => (f i).2⟩
  · intro i l hil
    rcases lt_or_gt_of_ne (hinj.ne hil) with h | h
    · exact (hf l i h).symm
    · exact hf i l h
  · intro hFin x
    obtain ⟨U, hU, hfinit⟩ := S1.B.N_lf x
    refine ⟨U, hU, (hfinit.biUnion fun l _ => hFin l).subset ?_⟩
    rintro i ⟨w, hw, hwu⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub, _, _⟩ := (f i).2
    exact mem_biUnion (x := k i) ⟨w, interior_subset (hsub hw), hwu⟩ rfl

/-- **Assigned Pairwise-Disjoint Full-Framed 4D Exterior Donor Tubes (`sub24Prot_04D_assigned_framed_disjoint_exterior_tubes`)**:
Full-framed 4D torus-side-to-pole upgrade of `CdxAstraV3B_02G1.cdxAstraV3B_assigned_disjoint_exterior_tubes`
for both flanks `Bool × S2BPuncIdx Sel` of any two donor banks `R : Bool → CdxAstraV3BDonorFamily Sel`,
simultaneously clearing all thinned donor bodies, all Stage-1 thickenings, `cdxAstraV3B_donorTubeObstacle sep`
(including full `v6StepDKbB Qv`), and any closed obstacle `Z`. -/
theorem sub24Prot_04D_assigned_framed_disjoint_exterior_tubes
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (flipW : Bool × S2BPuncIdx Sel → Bool)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (hρcap : ∀ i, 0 < ρ_cap i)
    {Z : Set M} (hZ : IsClosed Z)
    (hZ_base : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z)
    (hZ_tor : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z) :
    ∃ A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∧
          Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let idx (i : J) := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
  let k (i : J) := (idx i).1
  let _ : Countable (S2BPuncIdx Sel) :=
    countable_of_locallyFinite_nonempty (R false).properties.2.1 fun p =>
      (cdxSolUltra_fullDonor_controlledEnvelope (R false) p).2.2.mono inter_subset_right
  have poles (i : J) : ∃ z : ClosedD2, ‖z.1‖ < 1 ∧
      (S1.B.base (k i)).F (S1.ρ (k i)) (euc2ProdToEuc4 (z.1, 0)) =
        ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
      ∀ m, (S1.δ (k i)).1 m < ‖z.1 - (S1.C (k i)).u m‖ := by
    obtain ⟨z, hz, hpole, hzc, _, _⟩ := (R i.1).properties.2.2.2.2.2 i.2
    exact ⟨z, (hz.trans (Qv.Q.bandStart_lt_half _)).trans (by norm_num),
      (S1.B.swarmF_core_eq S1.ρ _ z).trans hpole, hzc⟩
  choose z hz hpole hzc using poles
  let body (b : Bool) (p : S2BPuncIdx Sel) :=
    (((R b).torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let allBodies := ⋃ b, ⋃ p, body b p
  have bodyClosed (b p) : IsClosed (body b p) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R b).torus p).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R b).torus p).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed
  have bodyLF (b) : LocallyFinite (body b) := (R b).properties.2.1.subset fun p => by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hw), rfl⟩
  have closedBodies : IsClosed allBodies :=
    isClosed_iUnion_of_finite fun b => (bodyLF b).isClosed_iUnion (bodyClosed b)
  have clearStage (l : Qv.Q.S.κ) :
      Disjoint (S1.T l).stage.toThickened.thickening allBodies := by
    apply disjoint_iUnion_right.mpr; intro b
    apply disjoint_iUnion_right.mpr; intro p
    obtain ⟨_, _, _, _, _, _, _, _, _, hStage, _, _, _⟩ := cdxSolUltra_receivingAnnulus_fullWallClear (R b) p
    exact ((hStage l).mono_left subset_union_left).symm
  have clearBase (l : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ l) allBodies := by
    apply (clearStage l).mono_left; rw [S1.stage1_thickening_eq]; exact subset_union_left
  have clearTor (l : Qv.Q.S.κ) (j' : Fin (S1.C l).g) :
      Disjoint ((S1.t l).torusMap j' '' modelPuncturedTorus4D) allBodies := by
    apply (clearStage l).mono_left; rw [S1.stage1_thickening_eq]
    exact (subset_iUnion (fun m => (S1.t l).torusMap m '' modelPuncturedTorus4D) j').trans subset_union_right
  obtain ⟨A, hDisj, hLF, hA⟩ := sub24Prot_04D_countable_framed_exterior_tubes (sep := sep)
    hCar hClear H k (fun i => (idx i).2.1) (fun i => (idx i).2.2) z hz hzc flipW ρ_cap hρcap
    (fun _ => Z ∪ allBodies) (fun _ => hZ.union closedBodies)
    (fun i => (hZ_base (k i)).union_right (clearBase (k i)))
    (fun i => (hZ_tor (k i) (idx i).2.1 (idx i).2.2).union_right (clearTor (k i) (idx i).2.1))
  have fibers (l : Qv.Q.S.κ) : {i : J | k i = l}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel l)).subset
      (fun _ h => ⟨Set.mem_univ _, h⟩)
  refine ⟨A, hDisj, hLF fibers, ?_, fun i => ?_⟩
  · intro i b p
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hD⟩ := hA i
    exact hD.mono_right (fun _ h => Or.inr (Or.inr (mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨p, h⟩⟩)))
  · obtain ⟨b_q, a_exit, δ_out, ρ_pole, R_lo, R_hi, hδ0, hρp0, hρple, hRlo, hRlh, hRhi,
      hball, hIn, hOut, hSubN, hDiam, hD⟩ := hA i
    have hD' : Disjoint ((A i).F '' cdx25B_annulus)
        ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
          cdxAstraV3B_donorTubeObstacle sep ∪ Z) :=
      hD.mono_right (union_subset_union_right _ subset_union_left)
    have hWall : Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) :=
      hD'.mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans
        (subset_union_right.trans (subset_union_left.trans
          (subset_union_right.trans subset_union_left))))
    exact ⟨z i, b_q, a_exit, δ_out, ρ_pole, R_lo, R_hi, hpole i, hδ0, hρp0, hρple,
      hRlo, hRlh, hRhi, hball, hIn, hOut, hSubN, hDiam, hD', hWall⟩

#print axioms sub24Prot_04D_countable_framed_exterior_tubes
#print axioms sub24Prot_04D_assigned_framed_disjoint_exterior_tubes

end Poincare4DModern.Core
