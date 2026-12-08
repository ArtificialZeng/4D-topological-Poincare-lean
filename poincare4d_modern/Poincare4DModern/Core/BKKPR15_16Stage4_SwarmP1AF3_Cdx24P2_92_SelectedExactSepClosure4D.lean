import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_90_SelectedPass2ASweep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_91_SelectedMonotoneGuardPaths4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_01A_Slot1Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The half-way monotone entry and exact outer split together give
the two-shell parallel-torus sweep requirements, including the
closed-normal boundary of both shells. -/
theorem cdx24P2_halfway_twoShell_coverage
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z : Set M} (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z S1)
    (hHalf : Sub24ProtStage1HalfwayNeck Qv hLift S1) :
    (∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
    (∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256)) := by
  constructor
  · intro l j hPar θ φ v hθφ hle
    have hN := (cdx24P2_neck516_iff_angular θ φ v).2 ⟨hθφ, by norm_num at *; linarith⟩
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨k1,k2,_,_hdom⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv1).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv1).trans_lt (by norm_num))
    have hsq := torusChordInv_fst_norm_sq hN.2.1
    rw [k1,k2] at hsq
    have hn := norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1
    have hq932 : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ≤ 9 / 32 := by
      nlinarith [hsq,hle,hn]
    exact hHalf.firstHalf_avoid_512 l j hPar _ hN.1 hN.2.1 hq932
  · rintro l j hPar _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩, rfl⟩
    have hz_m : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
      sub24TrimHiNeckModel_subset_modelPuncturedTorus4D ⟨((θ, φ), v), ⟨hQ, hv⟩, rfl⟩
    by_cases h516 : torusThickMap θ.1 φ.1 v ∈ torusChordOpenDom ∧
        ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1‖ < 5 / 16
    · have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      obtain ⟨k1,k2,_,_⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv1).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv1).trans_lt (by norm_num))
      have hsq := torusChordInv_fst_norm_sq h516.1
      rw [k1,k2] at hsq
      have hq932 : 9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1‖ := by
        change (9 / 32 : ℝ)^2 ≤ ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2 at hQ
        nlinarith [hsq,hQ,norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1]
      exact interior_subset (hHalf.secondHalf_in_256 l j hPar _ hz_m h516.1 hq932 h516.2)
    · have hs := hSplit l j
      have hk := hKind l j
      cases he : S1.kind l j with
      | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,he] at hPar
      | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
        rw [he] at hs hk
        obtain ⟨Kn,_,_,hN⟩ := hs
        exact sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift (by norm_num)
          m sgn hk.1 hk.2.1 hρ0 hk.2.2.1 ((hN _ hz_m).2 h516)

end

/-- Selected exact-separation witness closure: the native Stage-0,
Step B, compact guard, locally finite Pass 2A and two-shell Pass 2B
all use one and the same actual ClosedLoc Stage-1 handoff. -/
theorem cdx24P2_selected_stage1_and_exact_sep :
    Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx oc probe ε_req hε_req hεA_req
  classical
  have hFull := hEx.toFull
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  obtain ⟨ε₀,hε₀,hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i => min (ε_req i) (ε₀ i)
  have hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4 := fun i =>
    ⟨lt_min (hε_req i).1 (hε₀ i).1,(min_le_left _ _).trans (hε_req i).2⟩
  have hεle : ∀ i, ε i ≤ ε₀ i := fun i => min_le_right _ _
  have hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l/2 :=
    fun l => (min_le_left _ _).trans (hεA_req l)
  let Z := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hZ : IsClosed Z := (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
    (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hCar : oc.toF3S2.clean.carrierUnion ⊆ Z := Set.subset_union_left.trans Set.subset_union_left
  have hZw (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.whitney k).core) Z :=
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)
  have hZc (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z :=
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)
  obtain ⟨boxSpec,D,d,U,_hd,hUeq,_hU,_hUsmall,_hHit,_hDU,_hContact,hGc,hGsmall,hHit,S1,hClear,hHalf,
    hProj,hExact,hFibre,_hBall,_hFor,_hδ,_ha,_hρ,_hPartition,hPaths,hClass,hForGuard,hGuardRoom,sph,hSphere,⟨G_base⟩⟩ :=
    cdx24P2_exists_monotone_guardPaths_handoff hEx oc sph₀
      (fun _ _ => 1) (fun _ _ => zero_lt_one)
      (fun _ => 0) (fun _ => 1) (fun _ => by norm_num) (fun _ => zero_lt_one)
      ε (fun i => (hε i).1) Z hZ hCar Set.subset_union_right hZw hZc
  have hClearCar := extra05E_stage1Clear_mono_Z hCar hClear.1.1
  let F := extra05E_combinedCapFamily hε S1
    (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hεle (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair,Z_slab,hZsl_cl,hZsl_disj,hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε hεA S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  obtain ⟨f,hf_cont,hf_bdry,hf_disj,hf_shell⟩ :=
    cdx24P2_pass01_rawFamily_preserve_compactGuards Qv hLift hFull oc S1 hClear.2 boxSpec hClass C0 B

  let A (k : Qv.Q.S.κ) := (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard
  have hAne (k : Qv.Q.S.κ) : (A k).Nonempty := by
    have hzero : (0 : Euc 2) ∈ cdx24P2ConvexQuarterGuard := ⟨by simp; norm_num, by simp, by simp; norm_num⟩
    exact ⟨(D k).φ 0,⟨0,Metric.self_subset_cthickening _ hzero,rfl⟩⟩
  have heq : (⋃ m, Set.range (sph m).sphere.core) = ⋃ m, Set.range (sph₀ m).sphere.core := by
    congr 1; funext m; rw [(hSphere m).1]
  have hGclear := cdx24P2_retainedGuardUnion_clear S1 boxSpec A (fun m => (hGc m).isClosed)
    (⋃ m, Set.range (sph m).sphere.core)
    (fun m u hu v hv => by rw [heq]; exact hGuardRoom m u hu v (hv.trans (by norm_num)))
  have hGsph (k : Qv.Q.S.κ) : Disjoint (⋃ m, cdx24P2RetainedGuardAt S1 m (A m)) (Set.range (sph k).sphere.core) :=
    hGclear.2.1.mono_right (Set.subset_iUnion (fun m => Set.range (sph m).sphere.core) k)
  have hOut (k : Qv.Q.S.κ) (u : Euc 2) (hu : ‖u‖ < 1)
      (_hr : ∀ j, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖) (hn : u ∉ A k) (v : ClosedD2) :
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∉
        (sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    intro hh
    let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
    have huU : u ∈ U k := hh.elim (fun h => hProj k p h) (fun h => hExact k p h)
    rw [hUeq k] at huU
    exact hn (Set.image_mono (Metric.thickening_subset_cthickening _ _) huU)
  have hfK (i : B.Idx) : Disjoint (f i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) ∪ s24cLocalFillUnion S1 ∪
        ⋃ m, cdx24P2RetainedGuardAt S1 m (A m)) := by
    refine (hf_disj i).mono_right ?_
    rintro y ((hB|hL)|hG)
    · exact Or.inl (Or.inl (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift
        (sub24_narrowClosedShellUnion_sub_shell Qv) hB))
    · exact Or.inl (Or.inr hL)
    · exact (hGclear.2.2 hG).elim (fun h => Or.inl (Or.inl h)) Or.inr
  have hEach (i : B.Idx) :=
    cdx24P2_pass2A_selected_sweep hFull oc S1 hClear hCar Set.subset_union_right
      A hGc hAne (fun k => (hGsmall k).trans (Metric.ball_subset_ball (by norm_num)))
      _hPartition sph (fun k => by rw [(hSphere k).2]; exact hHit k)
      (fun k u hu hr hn => by
        obtain ⟨γ,hγ0,hγ1,hγ⟩ := hPaths k u hu hr hn
        exact ⟨γ,hγ0,hγ1.trans (congrArg Subtype.val (hSphere k).2).symm,
          fun t => ⟨(hγ t).1,(hγ t).2.1,(hγ t).2.2.1⟩⟩)
      hOut hGsph
      ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono (Metric.thickening_mono (B.hρc_lt_hi i).le _))
      ((B.hΦ_inj i).mono (Metric.thickening_mono (B.hρc_lt_hi i).le _))
      (fun z hz => B.hΦ_bij i z (Metric.thickening_mono (B.hρc_lt_hi i).le _ hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _)))
      (fun y hy => (B.hCol_shell i y (Set.image_mono (Metric.thickening_mono (B.hρc_lt_hi i).le _) hy)).trans (by
        linarith [(extra05_r1SlabClearRadius η_fill).pos (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))]))
      (hf_cont i) (hf_bdry i) (hfK i) (hf_shell i)
  choose f₂ hf₂c hf₂b hf₂d hf₂s using hEach
  obtain ⟨hLo,hHi⟩ := cdx24P2_halfway_twoShell_coverage Qv hLift S1 hClear.1.1.2.2.1 hClear.1.2.2.1 hHalf
  have hsep := sub24Trim_pass2B_rawFamily_to_exact_sep Qv hLift hFull oc S1 hCar Set.subset_union_right hClear sph
    (c_in := 1/512) (c_out := 1/256) (by norm_num) (by norm_num)
    hLo hHi G_base hZsl_cl hZsl_disj C0 B f₂ hf₂c hf₂b hf₂d hf₂s
  have hClearReq : V0Stage1ClearV3_ClosedLoc ε_req Z S1 :=
    ⟨⟨⟨fun x => let hx := hClear.1.1.1 x
      ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1.trans_le (min_le_left _ _),hx.2.2.2.2.trans_le (min_le_left _ _)⟩,
      hClear.1.1.2⟩,hClear.1.2⟩,hClear.2⟩
  exact ⟨S1,hClearReq,hsep⟩

#print axioms cdx24P2_halfway_twoShell_coverage
#print axioms cdx24P2_selected_stage1_and_exact_sep
end Poincare4DModern.Core
