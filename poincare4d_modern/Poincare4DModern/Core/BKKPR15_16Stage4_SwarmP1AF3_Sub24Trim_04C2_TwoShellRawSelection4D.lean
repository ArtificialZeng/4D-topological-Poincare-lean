import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04C1_TwoShellGuidesAndNecks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_44_ProtectedRawPieces4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 04C2: Two-Shell Raw Stage-1 Selection
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04C2_TwoShellRawSelection4D`)

Assembles `sub24Trim_exists_stage1_twoShell_raw`, producing a Stage-1 handoff `S1` with:
1. All excluded-hit, arbitrary `(a_min, ρ_min_cap, δ_local_cap)` bounds, exact-dual neck split,
   and `V0Stage1ClosedLocalFillClear S1`,
2. Two-shell halfway-split necks (`1/4 ≤ ‖q‖ ≤ 9/32` avoids `K_nar(1/512)`;
   `9/32 ≤ ‖q‖ < 5/16` enters `K_nar(1/256)`),
3. Exact `.parallelTorus` puncture carrier-avoidance (`S1.isParTorus k j → W_k.core (u j) ∉ carrier k`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core
namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private S1BuiltNeck s1nParPuncSet s1n_build_single_glued_neck s1n_cast_heq s1n_central_core_disj_own_collar s1n_eq_rec_apply s1n_exists_outer_bands s1n_isClosed_caps_union s1n_isClosed_outerCollars_union s1n_isCompact_parPuncSet s1n_locallyFinite_reindex s1n_parPuncSet_mono s1n_parTorus_mid_sub_parPuncSet s1n_parTorus_punctured_disj_whitney s1n_tgReflY2D_zero s1n_thin_ge_band s1n_thin_lt_band
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

section TwoShellRawSelection

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

set_option maxHeartbeats 3200000 in
/-- **Two-Shell Halfway-Split Raw Stage-1 Selection (`sub24Trim_exists_stage1_twoShell_raw`)**:
Combines `sub24Trim_raw_stage_1`, `cdx24P2_raw_stage_2`, and `cdx24P2_raw_stage_3` into a complete
raw Stage-1 handoff with halfway-split two-shell necks AND `.parallelTorus` carrier-avoidance! -/
theorem sub24Trim_exists_stage1_twoShell_raw
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (α_cap ρ_cap : Qv.Q.S.κ → ℝ)
    (hα_cap : ∀ l, 0 < α_cap l) (hρ_cap : ∀ l, 0 < ρ_cap l)
    (a_min : Qv.Q.S.κ → ℝ) (ha_min : ∀ k, a_min k < 1 / 2)
    (ρ_min_cap : Qv.Q.S.κ → ℝ) (hρ_min_cap : ∀ k, 0 < ρ_min_cap k)
    (x_excl : Qv.Q.S.κ → ClosedD2)
    (hExcl_rad : ∀ k (j : Fin (swarmS1Choice Qv k).g),
      (swarmS1Choice Qv k).radiusMax j < ‖(x_excl k : Euc 2) - (swarmS1Choice Qv k).u j‖)
    (hExcl_shell : ∀ k, (Qv.Q.S.whitney k).core (x_excl k) ∉ sub24NarrowClosedShellUnion Qv)
    (δ_local_cap : ∀ k, Fin (swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    {Z_neck : Set M} (hZ_closed : IsClosed Z_neck)
    (hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → x ≠ x_excl l →
      (Qv.Q.S.whitney l).core x ∉ Z_neck) :
    ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k, a_min k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_min_cap k) ∧
      (∀ k j, match S1.kind k j with
        | .localFill .. =>
            Disjoint
              ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))
              (Z_neck ∪ ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
                Set.range (Qv.capSmooth m c).disc.framing)
        | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
            0 < α ∧ α ≤ α_cap l ∧ α ≤ 1 / 200 ∧
            ρ_par ≤ ρ_cap l ∧ ρ_par ≤ α / 8 ∧
            (∃ K_n : Set M, IsCompact K_n ∧
              (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
                K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
              Disjoint K_n (Z_neck ∪ ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
                Set.range (Qv.capSmooth m c).disc.framing) ∧
              ∀ z ∈ modelPuncturedTorus4D,
                (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
                  (S1.t k).torusMap j z ∈ K_n) ∧
                (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
                  (S1.t k).torusMap j z ∈
                    (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
            (∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
              (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
              z ∈ (S1.t k).torusOpenDom j ∧
              (S1.t k).torusMap j z = (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z)) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
          ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 9 / 32 →
          (S1.t k).torusMap j z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
          9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
          ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
          (S1.t k).torusMap j z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)) ∧
      (∀ k j, S1.isParTorus k j →
        (Qv.Q.S.whitney k).core (swarmS1PuncPt Qv ⟨k, j⟩) ∉ Qv.swarmClosedTorusCarrier k) := by
  sub24Trim_raw_stage_1
  cdx24P2_raw_stage_2
  cdx24P2_raw_stage_3
  let S1 : SwarmTorusStage1NeckHandoff Qv hLift :=
    { δ := δ, B := B, ρ := ρ', t := tPieces
      torus_disj_foreign_base := fun k m hkm => by
        rw [Set.disjoint_iUnion_left]; intro j
        change Disjoint ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _) _
        split_ifs with h
        · rw [Set.disjoint_right]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hy
          exact hbase_disj_foreign_tub m ⟨⟨k, j⟩, h⟩ hkm.symm p hy
        · exact (B.N_separated hkm).mono
            ((fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept k j (Bool.eq_false_iff.mpr h)))).trans ((hKept k (ρ' k)).2.1.trans interior_subset)))
            ((B.base_sub m (ρ' m)).trans interior_subset)
      torus_pw_cross := fun k m hkm => by
        dsimp only; rw [Set.disjoint_iUnion_left]; intro j₁; rw [Set.disjoint_iUnion_right]; intro j₂
        change Disjoint ((if h : plan.isTubed ⟨k, j₁⟩ = true then _ else _) '' _)
          ((if h : plan.isTubed ⟨m, j₂⟩ = true then _ else _) '' _)
        by_cases h1 : plan.isTubed ⟨k, j₁⟩ = true <;> by_cases h2 : plan.isTubed ⟨m, j₂⟩ = true
        · rw [dite_eq_left h1, dite_eq_left h2]
          exact htub_pw ⟨⟨k, j₁⟩, h1⟩ ⟨⟨m, j₂⟩, h2⟩ (fun h => hkm (congrArg (fun x : TIdx => x.1.1) h))
        · rw [dite_eq_left h1, dite_eq_right h2]; rw [Set.disjoint_right]; intro y hy2 hy1
          rcases (fillOf m j₂ (Bool.eq_false_iff.mpr h2)).htor_sub hy2 with ⟨_, ⟨p, _, rfl⟩, rfl⟩
          exact hbase_disj_foreign_tub m ⟨⟨k, j₁⟩, h1⟩ hkm.symm p hy1
        · rw [dite_eq_right h1, dite_eq_left h2]; rw [Set.disjoint_left]; intro y hy1 hy2
          rcases (fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub hy1 with ⟨_, ⟨p, _, rfl⟩, rfl⟩
          exact hbase_disj_foreign_tub k ⟨⟨m, j₂⟩, h2⟩ hkm p hy2
        · rw [dite_eq_right h1, dite_eq_right h2]
          exact (B.N_separated hkm).mono
            ((fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept k j₁ (Bool.eq_false_iff.mpr h1)))).trans ((hKept k (ρ' k)).2.1.trans interior_subset)))
            ((fillOf m j₂ (Bool.eq_false_iff.mpr h2)).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept m j₂ (Bool.eq_false_iff.mpr h2)))).trans ((hKept m (ρ' m)).2.1.trans interior_subset)))
      torus_own_collar := fun k j => by
        change Disjoint ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _) _
        split_ifs with h
        · exact (Disjoint.union_left
            ((hV_K ⟨⟨k, j⟩, h⟩).mono ((BN ⟨⟨k, j⟩, h⟩).hK_sub_V.trans interior_subset)
              (show _ ⊆ K_arc from fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,
                Set.image_subset_range _ _ hx⟩))))))
            (((T_of ⟨⟨k, j⟩, h⟩ _).disjoint_collars k).mono_right (Set.image_subset_range _ _))).mono_left
            ((BN ⟨⟨k, j⟩, h⟩).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · rw [Set.disjoint_left]; intro y hy hcol
          rcases (fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
          have hlt1 : ‖(p.1 : Euc 2)‖ < 1 := by
            have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
              calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
            linarith [hp', (swarmS1Choice Qv k).size_in (δ k) j]
          exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).1 p hlt1 hcol
      torus_foreign_collar := fun k m hkm j => by
        change Disjoint ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _) _
        split_ifs with h
        · exact (Disjoint.union_left
            ((hV_K ⟨⟨k, j⟩, h⟩).mono ((BN ⟨⟨k, j⟩, h⟩).hK_sub_V.trans interior_subset)
              (show _ ⊆ K_arc from fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))))))
            ((T_of ⟨⟨k, j⟩, h⟩ _).disjoint_collars m)).mono_left
            ((BN ⟨⟨k, j⟩, h⟩).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · rw [Set.disjoint_left]; intro y hy hcol
          rcases (fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub hy with ⟨_, ⟨p, _, rfl⟩, rfl⟩
          exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).2 m hkm p hcol
      torus_small := fun k j => by
        change HasControlDiameter r _ ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _)
        split_ifs with h
        · let t : TIdx := ⟨⟨k, j⟩, h⟩
          have hmeet : (γArc t ∩ (T_of t (BN t).G.sgnV1).torusMap '' swarmFullThickTorus4D).Nonempty := by
            have hz1 : segM t 1 = (T_of t false).torusMap (torusChordMap 0) := by
              dsimp only [segM, segPt]; rw [(hΦStrip_end (lOf t) (rOf t)).2]
              exact ((Qv.Q.S.whitney (lOf t)).extMap_eq
                (zOf (lOf t) (αBand (lOf t) (rOf t)), ⟨0, mem_closedBall_self zero_le_one⟩)).trans
                ((hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) (rOf t))).2.2.2
                  (ρPar (lOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (hαBand_16 (lOf t) (rOf t))).1
            have hfl := swarmLiftParTorus_flip_eq Qv hLift (lOf t) (BN t).G.sgnV1
              (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
              norm_torusBaseE0 norm_torusBaseE0 (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
            rw [s1n_tgReflY2D_zero] at hfl
            refine ⟨segM t 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
              ⟨torusThickMap torusBaseE0 torusBaseE0 0,
                ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩, ?_⟩⟩
            rw [hz1, htc0_eq, hfl]
          have hγ_sub_fr : γArc t ⊆ Set.range (Qv.Q.S.whitney (lOf t)).framing :=
            (hγ_sub_W t).trans fun _ ⟨x, hx⟩ => ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
          exact (swarmS1_control_diameter_neck_union
            ((Qv.Q.S.whitney_small (lOf t)).mono hγ_sub_fr) (T_of t _).small hmeet
            (fun x hx => by obtain ⟨u, hu, h1, h2⟩ := (BN t).hK_near_γ x hx; exact ⟨segM t u, ⟨u, hu, rfl⟩, h1, h2⟩)).mono
            ((BN t).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · exact (B.N_small k).mono ((fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub.trans
            ((Set.image_mono (Set.image_mono (hball_sub_kept k j (Bool.eq_false_iff.mpr h)))).trans
              ((hKept k (ρ' k)).2.1.trans interior_subset)))
      kind := kindFn
      localFill_pw := fun k₁ j₁ k₂ j₂ hne => by
        dsimp only [kindFn]
        by_cases h1 : plan.isTubed ⟨k₁, j₁⟩ = true <;> by_cases h2 : plan.isTubed ⟨k₂, j₂⟩ = true
        · rw [dite_eq_left h1, dite_eq_left h2]; trivial
        · rw [dite_eq_left h1, dite_eq_right h2]; trivial
        · rw [dite_eq_right h1, dite_eq_left h2]; trivial
        · rw [dite_eq_right h1, dite_eq_right h2]; dsimp only [kindLoc]
          by_cases hk : k₁ = k₂
          · subst hk; have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
            rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p₁, ⟨hp₁, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨p₂, ⟨hp₂, _⟩, rfl⟩, hEq⟩
            have hp := isEmbedding_handleToEuc4.injective ((hKept k₁ (ρ' k₁)).1
              ⟨p₁, hball_sub_kept k₁ j₁ (Bool.eq_false_iff.mpr h1) hp₁.le, rfl⟩
              ⟨p₂, hball_sub_kept k₁ j₂ (Bool.eq_false_iff.mpr h2) hp₂.le, rfl⟩ hEq.symm)
            rw [← hp] at hp₂
            have hgap := (swarmS1Choice Qv k₁).size_gap (δ k₁) hj
            have htri : ‖(swarmS1Choice Qv k₁).u j₁ - (swarmS1Choice Qv k₁).u j₂‖ ≤
                ‖p₁.1.1 - (swarmS1Choice Qv k₁).u j₁‖ + ‖p₁.1.1 - (swarmS1Choice Qv k₁).u j₂‖ := by
              calc _ = ‖((swarmS1Choice Qv k₁).u j₁ - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k₁).u j₂)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [norm_sub_rev]
            linarith [hp₁, hp₂, hgap, htri]
          · exact (B.N_separated hk).mono
              ((Set.image_mono (Set.image_mono fun p hp =>
                hball_sub_kept k₁ j₁ (Bool.eq_false_iff.mpr h1) hp.1.le)).trans ((hKept k₁ (ρ' k₁)).2.1.trans interior_subset))
              ((Set.image_mono (Set.image_mono fun p hp =>
                hball_sub_kept k₂ j₂ (Bool.eq_false_iff.mpr h2) hp.1.le)).trans ((hKept k₂ (ρ' k₂)).2.1.trans interior_subset))
      localFill_disj_foreign_stage1 := fun k m hkm j => by
        dsimp only [kindFn]
        by_cases h : plan.isTubed ⟨k, j⟩ = true
        · rw [dite_eq_left h]; trivial
        · rw [dite_eq_right h]; dsimp only [kindLoc]
          refine Disjoint.union_right ?_ ?_
          · exact (B.N_separated hkm).mono
              ((Set.image_mono (Set.image_mono fun p hp =>
                hball_sub_kept k j (Bool.eq_false_iff.mpr h) hp.1.le)).trans ((hKept k (ρ' k)).2.1.trans interior_subset))
              ((B.base_sub m (ρ' m)).trans interior_subset)
          · rw [Set.disjoint_iUnion_right]; intro j'
            change Disjoint _ ((if h' : plan.isTubed ⟨m, j'⟩ = true then _ else _) '' _)
            split_ifs with h'
            · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hy
              exact hbase_disj_foreign_tub k ⟨⟨m, j'⟩, h'⟩ hkm p hy
            · exact (B.N_separated hkm).mono
                ((Set.image_mono (Set.image_mono fun p hp =>
                  hball_sub_kept k j (Bool.eq_false_iff.mpr h) hp.1.le)).trans ((hKept k (ρ' k)).2.1.trans interior_subset))
                ((fillOf m j' (Bool.eq_false_iff.mpr h')).htor_sub.trans ((Set.image_mono (Set.image_mono
                  (hball_sub_kept m j' (Bool.eq_false_iff.mpr h')))).trans ((hKept m (ρ' m)).2.1.trans interior_subset))) }
  have hisPar_iff : ∀ k j, S1.isParTorus k j ↔ plan.isTubed ⟨k, j⟩ = true := fun k j => by
    unfold SwarmTorusStage1NeckHandoff.isParTorus
    by_cases h : plan.isTubed ⟨k, j⟩ = true
    · have hke : S1.kind k j = kindPar k j h := dite_eq_left h; rw [hke]; simp [kindPar, h]
    · have hke : S1.kind k j = kindLoc k j h := dite_eq_right h; rw [hke]; simp [kindLoc, h]
  refine ⟨S1, fun k => (hab_gt_amin k).le.trans (hBa_ge k),
    fun k => (ρ' k).2.2.trans (hBρ_le k), fun k j => ?_, fun k m c => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : plan.isTubed ⟨k, j⟩ = true
    · have hke : S1.kind k j = kindPar k j h := dite_eq_left h; rw [hke]; dsimp only [kindPar]
      let t : TIdx := ⟨⟨k, j⟩, h⟩
      refine ⟨(hαBand (lOf t) (rOf t)).1, (hαBand (lOf t) (rOf t)).2.1.trans (min_le_left _ _),
        (hαBand (lOf t) (rOf t)).2.2.1, hρPar_le_cap (lOf t),
        (hρPar_le_w (lOf t)).trans (hαBand (lOf t) (rOf t)).2.2.2,
        ⟨(BN t).G.K_neck, (BN t).G.hK_compact, ?_, ?_, ?_⟩, ?_⟩
      · have htm : (S1.t k).torusMap j = (BN t).G.torusMap (ρ' k).1 := dite_eq_left h
        rw [htm]; exact (BN t).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h)
      · exact (hV_K t).mono ((BN t).hK_sub_V.trans interior_subset) fun _ hx =>
          hx.elim (fun hZ => Or.inr hZ) (fun hC => Or.inl (Or.inl (Or.inr hC)))
      · have htm : (S1.t k).torusMap j = (BN t).G.torusMap (ρ' k).1 := dite_eq_left h
        rw [htm]; exact (BN t).himg_split_516 (ρ' k).2.1 (hρ'_rmax k j h)
      · have htm : (S1.t k).torusMap j = (BN t).G.torusMap (ρ' k).1 := dite_eq_left h
        have hdom : (S1.t k).torusOpenDom j = (BN t).G.torusOpenDom (ρ' k).1 := dite_eq_left h
        rw [htm, hdom]; exact (BN t).htor_ext_open_and_eq (ρ' k).2.1 (hρ'_rmax k j h)
    · have hke : S1.kind k j = kindLoc k j h := dite_eq_right h; rw [hke]; dsimp only [kindLoc]
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hZC
      have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
      have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
        have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
          calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hp', ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
      have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
        rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
        exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
      rcases hZC with hZ | hC
      · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
          s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt_a] at hZ
        exact hρ'_keptZ k j (Bool.eq_false_iff.mpr h)
          (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩) hp' hvn hZ
      · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
          s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt_a] at hC
        exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
          hlt_a.le hvn (Or.inr hC)
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hc
    by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a k
    · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
        s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt] at hc
      have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
        rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
        exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
      exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
        hlt.le hvn (Or.inr (Set.mem_iUnion₂.mpr ⟨m, c, hc⟩))
    · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k) p (le_of_not_gt hlt) with ⟨q, hq, hqEq⟩
      exact Set.disjoint_left.mp (hab_caps k m c) ⟨q, (hBa_ge k).trans hq, hqEq⟩ hc
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l j hnot
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      refine ⟨Vkj l j, hVkj_open l j, ?_, (hVk_spec l).2.1.mono Set.inter_subset_left,
        fun z hz => (hVk_spec l).2.2.1 z hz.1, (hVk_spec l).2.2.2.1.mono Set.inter_subset_left⟩
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hu1 : ‖u‖ ≤ 1 := by
        have htri : ‖u‖ ≤ ‖(swarmS1Choice Qv l).u j‖ + ‖u - (swarmS1Choice Qv l).u j‖ := by
          calc ‖u‖ = ‖(swarmS1Choice Qv l).u j + (u - (swarmS1Choice Qv l).u j)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hu, (swarmS1Choice Qv l).size_in (δ l) j]
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩)
      change handleToEuc4 p ∈ Vkj l j
      refine ⟨(hVk_spec l).2.2.2.2 ⟨p, hball_sub_kept l j hf hu, rfl⟩, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]
        have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv l).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ := by
          calc _ = ‖(swarmS1Choice Qv l).u j + ((p.1 : Euc 2) - (swarmS1Choice Qv l).u j)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hu, (swarmS1Choice Qv l).size_in (δ l) j]
      · intro j' hj'; rw [euc4ToEuc2Prod_handleToEuc4]
        have hgap := (swarmS1Choice Qv l).size_gap (δ l) hj'.symm
        have htri : ‖(swarmS1Choice Qv l).u j - (swarmS1Choice Qv l).u j'‖ ≤
            ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j'‖ := by
          calc _ = ‖((swarmS1Choice Qv l).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv l).u j')‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        linarith [hu, hgap, htri]
    · intro l₁ j₁ l₂ j₂ hnot₁ hnot₂ hne
      have hf₁ : plan.isTubed ⟨l₁, j₁⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l₁ j₁).mpr hnot₁)
      have hf₂ : plan.isTubed ⟨l₂, j₂⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l₂ j₂).mpr hnot₂)
      by_cases hl : l₁ = l₂
      · subst hl; have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
        have hp := isEmbedding_handleToEuc4.injective ((hKept l₁ (ρ' l₁)).1
          ⟨p₁, hball_sub_kept l₁ j₁ hf₁ hp₁, rfl⟩ ⟨p₂, hball_sub_kept l₁ j₂ hf₂ hp₂, rfl⟩ hEq.symm)
        rw [← hp] at hp₂
        have hgap := (swarmS1Choice Qv l₁).size_gap (δ l₁) hj
        have htri : ‖(swarmS1Choice Qv l₁).u j₁ - (swarmS1Choice Qv l₁).u j₂‖ ≤
            ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₁‖ + ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₂‖ := by
          calc _ = ‖((swarmS1Choice Qv l₁).u j₁ - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv l₁).u j₂)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        change ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₁‖ ≤ (δ l₁).1 j₁ at hp₁
        change ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₂‖ ≤ (δ l₁).1 j₂ at hp₂
        linarith [hp₁, hp₂, hgap, htri]
      · exact (B.N_separated hl).mono
          ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l₁ j₁ hf₁ hp)).trans ((hKept l₁ (ρ' l₁)).2.1.trans interior_subset))
          ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l₂ j₂ hf₂ hp)).trans ((hKept l₂ (ρ' l₂)).2.1.trans interior_subset))
    · intro l j hnot
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
      have hp₁' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ < (δ l).1 j := hp₁
      have hp := isEmbedding_handleToEuc4.injective ((hKept l (ρ' l)).1
        ⟨p₁, hball_sub_kept l j hf hp₁'.le, rfl⟩ ⟨p₂, fun l' _ => hp₂ l', rfl⟩ hEq.symm)
      rw [← hp] at hp₂; linarith [hp₂ j]
    · intro l j m hnot hml
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      rw [S1.stage1_thickening_eq m]; refine Disjoint.union_right ?_ ?_
      · exact (B.N_separated hml.symm).mono
          ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l j hf hp)).trans ((hKept l (ρ' l)).2.1.trans interior_subset))
          ((B.base_sub m (ρ' m)).trans interior_subset)
      · rw [Set.disjoint_iUnion_right]; intro j'
        change Disjoint _ ((if h' : plan.isTubed ⟨m, j'⟩ = true then _ else _) '' _)
        split_ifs with h'
        · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hy
          exact hbase_disj_foreign_tub l ⟨⟨m, j'⟩, h'⟩ hml.symm p hy
        · exact (B.N_separated hml.symm).mono
            ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l j hf hp)).trans ((hKept l (ρ' l)).2.1.trans interior_subset))
            ((fillOf m j' (Bool.eq_false_iff.mpr h')).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept m j' (Bool.eq_false_iff.mpr h')))).trans ((hKept m (ρ' m)).2.1.trans interior_subset)))
    · intro l j j' hnot hpar
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      have ht : plan.isTubed ⟨l, j'⟩ = true := (hisPar_iff l j').mp hpar
      have hjj' : j' ≠ j := fun h => by rw [h, hf] at ht; exact Bool.false_ne_true ht
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ hyT
      have hp₁' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ ≤ (δ l).1 j := hp₁
      change _ ∈ (if h' : plan.isTubed ⟨l, j'⟩ = true then _ else _) '' _ at hyT
      rw [dite_eq_left ht] at hyT
      have hfar : (BN ⟨⟨l, j'⟩, ht⟩).r_H / 2 ≤ ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv l).u j'‖ := by
        have hgap := (swarmS1Choice Qv l).gap hjj'.symm
        have htri : ‖(swarmS1Choice Qv l).u j - (swarmS1Choice Qv l).u j'‖ ≤
            ‖p₁.1.1 - (swarmS1Choice Qv l).u j‖ + ‖p₁.1.1 - (swarmS1Choice Qv l).u j'‖ := by
          calc _ = ‖((swarmS1Choice Qv l).u j - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv l).u j')‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        linarith [hp₁', hgap, htri, ((δ l).2 j).2, (BN ⟨⟨l, j'⟩, ht⟩).hrH_le_rad, (BN ⟨⟨l, j'⟩, ht⟩).hrH_pos]
      exact hbase_far_disj_own_tub l j' ht p₁ hfar hyT
  · intro k j; change (δ k).1 j ≤ δ_local_cap k j; dsimp only [δ]
    split_ifs with h
    · exact (BN ⟨⟨k, j⟩, h⟩).hr_le_cap
    · exact min_le_right _ _
  · intro k j hPar z hz hch hq
    have ht : plan.isTubed ⟨k, j⟩ = true := (hisPar_iff k j).mp hPar
    have htm : (S1.t k).torusMap j = (BN_hw ⟨⟨k, j⟩, ht⟩).toCdx24P2BoundedBuiltNeck.G.torusMap (ρ' k).1 := dite_eq_left ht
    rw [htm]
    exact (BN_hw ⟨⟨k, j⟩, ht⟩).hFirstHalf_not_Kin (ρ' k).2.1 (hρ'_rmax k j ht) z hz hch hq
  · intro k j hPar z hz hch hq_lo hq_hi
    have ht : plan.isTubed ⟨k, j⟩ = true := (hisPar_iff k j).mp hPar
    have htm : (S1.t k).torusMap j = (BN_hw ⟨⟨k, j⟩, ht⟩).toCdx24P2BoundedBuiltNeck.G.torusMap (ρ' k).1 := dite_eq_left ht
    rw [htm]
    exact (BN_hw ⟨⟨k, j⟩, ht⟩).hSecondHalf_in_Kout (ρ' k).2.1 (hρ'_rmax k j ht) z hz hch hq_lo hq_hi
  · intro k j hPar
    exact sub24Prot_tubed_puncture_not_mem_torusCarrier hEx plan ⟨k, j⟩ ((hisPar_iff k j).mp hPar) k

end TwoShellRawSelection

#print axioms sub24Trim_exists_stage1_twoShell_raw

end SwarmV5
end Poincare4DModern.Core
