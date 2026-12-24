import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_40_ConcreteFramedBaseSegment4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The punctured sphere has an arbitrarily small positive attaching
normal width. Use the existing exact affine subcap at zero offset;
the entire core map is unchanged, hence all signed pairings and
transversality persist literally. This is useful when the endpoint
chart germ is narrower than the supplied puncture radius. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

lemma cdx25B_zeroOffset_subCap_ext
    (C : SmoothCap4D b) {s : ℝ} (hs : 0 < s) (hs32 : s ≤ 1/32) (z : Euc4) :
    (C.subCap (by norm_num : |(0:ℝ)| ≤ 1/16) hs hs32).disc.extMap z =
      C.disc.extMap ((cdx25B_annulusThin s hs).toEquiv z) := by
  change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    WithLp.toLp 2 ![s*(euc4ToEuc2Prod z).2 0,Real.sin 0+s*(euc4ToEuc2Prod z).2 1])) =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,s • (euc4ToEuc2Prod z).2))
  congr 2
  exact Prod.ext rfl (by ext i; fin_cases i <;> simp [Real.sin_zero])

lemma cdx25B_zeroOffset_subCap_coreMap
    (C : SmoothCap4D b) {s : ℝ} (hs : 0 < s) (hs32 : s ≤ 1/32) :
    discCoreMap4D (C.subCap (by norm_num : |(0:ℝ)| ≤ 1/16) hs hs32).disc =
      discCoreMap4D C.disc := by
  funext u
  unfold discCoreMap4D
  rw [cdx25B_zeroOffset_subCap_ext C hs hs32,cdx25B_annulusThin_apply,smul_zero]

lemma cdx25B_zeroOffset_subCap_core
    (C : SmoothCap4D b) {s : ℝ} (hs : 0 < s) (hs32 : s ≤ 1/32) :
    (C.subCap (by norm_num : |(0:ℝ)| ≤ 1/16) hs hs32).disc.core = C.disc.core := by
  ext u
  rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core,cdx25B_zeroOffset_subCap_coreMap C hs hs32]

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 1500000 in
/-- Narrow a V2 sphere at zero normal offset while preserving all its
literal fields and signed data. The arrival chart and radial scale are unchanged. -/
theorem cdx25B_sphere_narrow_puncture
    {Z : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k)
    {s : ℝ} (hs : 0 < s) (hs32 : s ≤ 1/32) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k,
      Sph'.x_hit = Sph.x_hit ∧ Sph'.Φ_str = Sph.Φ_str ∧
      Sph'.ε_punc = Sph.ε_punc ∧ Sph'.ρ_punc = Sph.ρ_punc*s ∧
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      Set.range Sph'.D_sph.disc.framing ⊆ Set.range Sph.D_sph.disc.framing ∧
      Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  let h0 : |(0:ℝ)| ≤ 1/16 := by norm_num
  let b' := Sph.b_punc.subDisc h0 hs hs32
  let D := Sph.D_sph.subCap h0 hs hs32
  have hcore : D.disc.core = Sph.D_sph.disc.core := cdx25B_zeroOffset_subCap_core Sph.D_sph hs hs32
  have hmap : discCoreMap4D D.disc = discCoreMap4D Sph.D_sph.disc :=
    cdx25B_zeroOffset_subCap_coreMap Sph.D_sph hs hs32
  have hRange : Set.range D.disc.framing ⊆ Set.range Sph.D_sph.disc.framing :=
    Sph.D_sph.subCap_range_subset h0 hs hs32
  have hOpen := Sph.D_sph.subCap_open_subset h0 hs hs32
  have hs1 : s ≤ 1 := hs32.trans (by norm_num)
  have hρ : Sph.ρ_punc*s ≤ Sph.ρ_punc := mul_le_of_le_one_right Sph.hρ_pos.le hs1
  let Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k := {
    toS31CSub25PuncturedDualSphere := {
      Sph.toS31CSub25PuncturedDualSphere with
      ρ_punc := Sph.ρ_punc*s
      hρ_pos := mul_pos Sph.hρ_pos hs
      hρ_lt_box := by linarith [Sph.hρ_lt_box]
      b_punc := b'
      hb_punc_eq := by
        intro q
        change Sph.b_punc.map (subDiscAttachingCoord h0 hs hs32 q) = _
        rw [Sph.hb_punc_eq]
        congr 2
        apply Prod.ext
        · have h : (subDiscAttachingCoord h0 hs hs32 q).1.2.1 = s • q.1.2.1 := by
            ext i; fin_cases i <;> simp [subDiscAttachingCoord,Real.sin_zero]
          rw [h,smul_smul]
        · rfl
      D_sph := D
      hOpen_disj_innerShell := Sph.hOpen_disj_innerShell.mono_left hOpen
      hFin := by
        change (D.disc.doublePoints).Finite
        unfold CInfFramedDisc.doublePoints
        rw [hcore]
        exact Sph.hFin
      hFraming_sub := hRange.trans Sph.hFraming_sub
      hFraming_disj_stage1 := fun l => (Sph.hFraming_disj_stage1 l).mono_left hRange
      hFraming_disj_body := Sph.hFraming_disj_body.mono_left hRange
      hFraming_disj_localFill := fun l j hj => (Sph.hFraming_disj_localFill l j hj).mono_left hRange
      hFraming_disj_collar := fun l => (Sph.hFraming_disj_collar l).mono_left hRange
      hCore_clear_capBdy := by rw [hcore]; exact Sph.hCore_clear_capBdy
      hCore_clear_neckSlab := by rw [hcore]; exact Sph.hCore_clear_neckSlab
      hHit_inner := by rw [hcore]; exact Sph.hHit_inner
      hHit_transv := by rw [hcore,hmap]; exact Sph.hHit_transv
      hPair := by rw [hcore,hmap]; exact Sph.hPair }
    hCollar_inj := by
      intro a ha b hb he
      change D.disc.extMap a = D.disc.extMap b at he
      rw [cdx25B_zeroOffset_subCap_ext Sph.D_sph hs hs32,cdx25B_zeroOffset_subCap_ext Sph.D_sph hs hs32] at he
      let T := cdx25B_annulusThin s hs
      have hmem (a : Euc4) (ha : 1/2 ≤ ‖(euc4ToEuc2Prod a).1‖ ∧ ‖(euc4ToEuc2Prod a).1‖ ≤ 1 ∧
          ‖(euc4ToEuc2Prod a).2‖ ≤ 1) :
          T.toEquiv a ∈ {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod a).1,s • (euc4ToEuc2Prod a).2) ∈ _
        simp only [mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨ha.1,ha.2.1,?_⟩
        rw [norm_smul,Real.norm_of_nonneg hs.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ha.2.2
      exact T.toEquiv.injective (Sph.hCollar_inj (hmem a ha) (hmem b hb) he)
    hCore_half_disj := by rw [hcore]; exact Sph.hCore_half_disj
    hArr_sub_cball := (Set.image_mono (Set.image_mono (Set.prod_mono
      (Metric.closedBall_subset_closedBall hρ) Subset.rfl))).trans Sph.hArr_sub_cball
    hArr_disj_obs := Sph.hArr_disj_obs.mono_left (Set.image_mono (Set.image_mono
      (Set.prod_mono (Metric.closedBall_subset_closedBall hρ) Subset.rfl)))
    hNeck_avoid_x_hit := Sph.hNeck_avoid_x_hit }
  exact ⟨Sph',rfl,rfl,rfl,rfl,hcore,hmap,hRange,hOpen⟩

/-- For any positive germ width, there is a narrower admissible
puncture sphere with exactly the same core and old arrival chart. -/
theorem cdx25B_sphere_puncture_in_germ
    {Z : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k)
    {d : ℝ} (hd : 0 < d) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k,
      Sph'.x_hit = Sph.x_hit ∧ Sph'.Φ_str = Sph.Φ_str ∧
      Sph'.ε_punc = Sph.ε_punc ∧ Sph'.ρ_punc < d ∧
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      Set.range Sph'.D_sph.disc.framing ⊆ Set.range Sph.D_sph.disc.framing ∧
      Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  let s := min (1/32 : ℝ) (d/(2*Sph.ρ_punc))
  have hs : 0 < s := lt_min (by norm_num) (div_pos hd (by linarith [Sph.hρ_pos]))
  obtain ⟨Sph',hx,hΦ,hε,hρ,hcore,hmap,hRange,hOpen⟩ :=
    cdx25B_sphere_narrow_puncture Sph hs (min_le_left _ _)
  refine ⟨Sph',hx,hΦ,hε,?_,hcore,hmap,hRange,hOpen⟩
  rw [hρ]
  have h := (le_div_iff₀ (show 0 < 2*Sph.ρ_punc by linarith [Sph.hρ_pos])).mp (min_le_right (1/32:ℝ) (d/(2*Sph.ρ_punc)))
  nlinarith
end

#print axioms cdx25B_zeroOffset_subCap_ext
#print axioms cdx25B_zeroOffset_subCap_coreMap
#print axioms cdx25B_zeroOffset_subCap_core
#print axioms cdx25B_sphere_narrow_puncture
#print axioms cdx25B_sphere_puncture_in_germ
end Poincare4DModern.Core
