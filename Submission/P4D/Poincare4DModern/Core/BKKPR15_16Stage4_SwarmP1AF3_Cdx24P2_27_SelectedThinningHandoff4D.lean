import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma cdx24P2_exists_eps_ext_of_extEq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ_par : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ_par} {hρ : ρ_par ≤ 1 / 32}
    {dom : Set Euc4} {tmap : Euc4 → M}
    (hExtEq : ∀ z ∈ torusThickOpenDom ∩ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ dom ∧ tmap z = (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ dom ∧
        tmap (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v) := by
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  let g : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun p => torusThickMap p.1 p.2.1 p.2.2
  have hg_cont : Continuous g := by
    unfold g torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul continuous_fst
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
  let K_full : Set (Euc 2 × Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hKfull_cpt : IsCompact K_full :=
    (isCompact_sphere (0 : Euc 2) 1).prod
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1))
  have hKfull_sub : K_full ⊆ g ⁻¹' T.torusOpenDom := by
    rintro ⟨θ, φ, v⟩ ⟨hθ, hφ, hv⟩
    exact T.htor_dom_full ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ,
      mem_sphere_zero_iff_norm.mp hφ, mem_closedBall_zero_iff.mp hv, rfl⟩
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    hKfull_cpt.exists_thickening_subset_open (T.htor_open.preimage hg_cont) hKfull_sub
  refine ⟨min (r_th / 2) (1 / 8), lt_min (half_pos hrth_pos) (by norm_num), fun θ φ v hgt hv => ?_⟩
  have hv_lt_2 : ‖v‖ < 2 := by
    have : min (r_th / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    linarith
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt_2
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt_2
  obtain ⟨h1, h2, _, hdom_thick⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hmem_T : torusThickMap θ.1 φ.1 v ∈ T.torusOpenDom := by
    have hgv : g (θ.1, φ.1, v) = torusThickMap θ.1 φ.1 v := rfl
    rw [← hgv]
    refine Set.mem_preimage.mp ?_
    apply hrth_sub
    by_cases hv1le : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrth_pos K_full ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv1le⟩
    · push Not at hv1le
      have hv_pos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨(θ.1, φ.1, v₀),
        ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv₀_norm.le⟩, ?_⟩
      have hdist : dist (θ.1, φ.1, v) (θ.1, φ.1, v₀) = dist v v₀ := by
        simp [Prod.dist_eq, dist_nonneg]
      rw [hdist, dist_eq_norm]
      have hsub : v - v₀ = (1 - ‖v‖⁻¹) • v := by dsimp only [v₀]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by
        have hinv_le : ‖v‖⁻¹ ≤ 1 := (inv_le_one₀ hv_pos).mpr hv1le.le
        linarith)]
      have hmul : (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
      rw [hmul]
      have hle_half : min (r_th / 2) (1 / 8) ≤ r_th / 2 := min_le_left _ _
      linarith
  exact hExtEq (torusThickMap θ.1 φ.1 v) ⟨hdom_thick, hmem_T⟩ (by rwa [h1, h2])

/-- Native Stage-1 clear construction retaining extra preselected bounds. -/
theorem cdx24P2_stage1_exactClear_withBounds
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (a_req ρ_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (hρ_req : ∀ k, 0 < ρ_req k)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      P1AStage4Stage1Clear ε Z_extra S1 ∧
      V0Stage1ExtClear S1 ∧
      V0Stage1NeckSplit516 Z_extra S1 ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) := by
  classical
  have hBT (k : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    (A := Set.univ) isClosed_univ hZ_cl (by simpa only [Set.image_univ] using hZ_whit k) (hZ_col k)
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  have hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra :=
    fun l x _ _ => Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps, hClosedLoc⟩ :=
    SwarmV5.v0d_exists_stage1_exactDual_clear_extSplit_closedLoc Qv hLift
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      (fun k => max (a_min k) (a_req k)) (fun k => max_lt (ha_lt k) (ha_req k))
      (fun k => min (ρ_min_cap k) (ρ_req k)) (fun k => lt_min (hρ_pos k) (hρ_req k)) hZ_cl hZ_clear
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  refine ⟨S1, ⟨?_, ?_, ?_, ?_, ?_, hBaseCaps⟩, ?_, ?_, hClosedLoc,
    fun k => (le_max_right _ _).trans (ha_ge k),
    fun k => (hρ_le k).trans (min_le_right _ _)⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill =>
      have hx := x.2.2
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
          (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
          (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
          (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
          (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
        rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
      obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
      dsimp only
      rw [hαe, hρe, hcapA, hcapB]
      have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
      have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
        dsimp only [α_cap] at hαle; linarith
      refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
      · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    have hk := hkind l j
    cases h : S1.kind l j with
    | localFill =>
      rw [h] at hk
      exact hk.2.mono_right
        (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
          subset_union_right).trans subset_union_left)
    | parallelTorus =>
      rw [h] at hk
      exact hk.2.2.2.2.2.2.1.mono_right
        (subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k)
  · intro k j
    have hk := hkind k j
    have hsub_u : Z_exact ∪ Z_caps ⊆ Z_extra ∪ Z_exact ∪ Z_caps :=
      union_subset (subset_union_right.trans subset_union_left) subset_union_right
    cases h : S1.kind k j with
    | localFill =>
      rw [h] at hk
      exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
      exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => rw [h] at hk; exact hk
    | parallelTorus =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hsub, hKn_disj⟩
  · intro k
    have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    exact (hAvoid k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans (ha_ge k)) (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ_le k).trans (min_le_left _ _)) hρ1).mono_left hbase_sub
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      exact cdx24P2_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hKn_disj, hKn_split⟩

/-- Selected V3 ClosedLoc handoff with arbitrary prescribed thinning bounds. -/
theorem cdx24P2_stage1_closedLoc_withBounds
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (a_req ρ_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (hρ_req : ∀ k, 0 < ρ_req k)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) := by
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  obtain ⟨S1, hClearU, hExt, hSplitU, hClosedLoc,ha,hρ⟩ :=
    cdx24P2_stage1_exactClear_withBounds Qv hLift ε hε a_req ρ_req ha_req hρ_req
      (hZ_cl.union ownProbe.hZ_closed)
      (fun k => Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k))
      (fun k => Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k))
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨hClearU.1, hClearU.2.1, hClearU.2.2.1, ?_,
      fun k => (hClearU.2.2.2.2.1 k).mono_right Set.subset_union_left, hClearU.2.2.2.2.2⟩
    intro k j
    have hkj := hClearU.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      rw [hk] at hkj
      exact ⟨hkj.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)),
        hkj.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hkj
      obtain ⟨Kn, hKn_cpt, hKn_sub, hKn_disj⟩ := hkj
      exact ⟨Kn, hKn_cpt, hKn_sub,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
  have hSplit : V0Stage1NeckSplit516 Z_extra S1 :=
    v0Stage1NeckSplit516_mono_Z Set.subset_union_left hSplitU
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe :=
    fun m => (hClearU.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨S1, ⟨⟨hClear, hExt, hSplit, ownProbe, hOwn⟩, hClosedLoc⟩, ha,hρ⟩

end
#print axioms cdx24P2_stage1_exactClear_withBounds
#print axioms cdx24P2_stage1_closedLoc_withBounds
end Poincare4DModern.Core
