import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_54_GuardedBallDetour4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Base-meridian transport on a specified path. Clearance is tested on the
unit normal circles along the path. Compactness supplies one positive
outer radius that works along the entire homotopy. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma normalOffsetDistance (u : Euc 2) (z : BoundaryS1) {r : ℝ} (hr0 : 0 < r) :
    dist (euc2ProdToEuc4 (u, (1 + r) • z.1)) (euc2ProdToEuc4 (u, z.1)) = r := by
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, (1 + r) • z.1) - euc2ProdToEuc4 (u, z.1) =
      euc2ProdToEuc4 (0, r • z.1) := by
    refine (map_sub euc2ProdToEuc4CLM (u, (1 + r) • z.1) (u, z.1)).symm.trans ?_
    apply congrArg euc2ProdToEuc4; apply Prod.ext
    · exact sub_self u
    · change (1 + r) • z.1 - z.1 = r • z.1; rw [add_smul, one_smul, add_sub_cancel_left]
  rw [hsub]
  have hz2 : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := congrArg (fun a : ℝ => a ^ 2) (norm_eq_one_of_boundaryS1 z)
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsq : ‖euc2ProdToEuc4 (0, r • z.1)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [euc2ProdToEuc4, mul_pow]; nlinarith [hz2]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, r • z.1)), hr0]

private lemma basePointOutsideTorus {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {p : StandardHandle}
    (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos)
    (j₂ : Fin st.toThickened.genus)
    (hout : punctureRadius st.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖) :
    st.baseMap (handleToEuc4 p) ∉ st.torusMap j₂ '' modelPuncturedTorus4D := by
  intro hm
  have hsm : st.baseMap (handleToEuc4 p) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]; exact ⟨⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩, hm⟩
  rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
  have hq_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs
  have hEq := st.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, hp, rfl⟩ hqe
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [← h1] at hout; linarith [show ‖(q.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ =
    punctureRadius st.toThickened.genus from hqs]

/-- A path with clear unit meridians supports a uniformly exterior slide. -/
theorem cdxAstraV3B_baseSlide_of_clearRims
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {u₀ u₁ : Euc 2}
    (α : C(unitInterval, Euc 2)) (hα0 : α 0 = u₀) (hα1 : α 1 = u₁)
    (hα_ok : ∀ t, ‖α t‖ < 1 ∧ ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖α t - punctureCenter st.toThickened.genus j‖)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hRim : ∀ t (z : BoundaryS1), st.baseMap (euc2ProdToEuc4 (α t, z.1)) ∉ K_avoid) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u₁, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_tor : Set M := ⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let U_M : Set M := U_shell ∩ K_avoidᶜ ∩ K_torᶜ
  let U_E : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' U_M
  have hUE_open : IsOpen U_E := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hU_open.inter hK_cl.isOpen_compl).inter hKtor_cl.isOpen_compl)
  let φ : unitInterval × BoundaryS1 → Euc4 := fun q => euc2ProdToEuc4 (α q.1, q.2.1)
  have hφ_c : Continuous φ := euc2ProdToEuc4CLM.continuous.comp
    ((α.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hSub : φ '' Set.univ ⊆ U_E := by
    rintro _ ⟨⟨s, v⟩, _, rfl⟩
    let p : StandardHandle := (⟨α s, mem_closedBall_zero_iff.mpr (hα_ok s).1.le⟩, boundaryS1ToD2 v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
      fun j₂ => ((hα_ok s).2 j₂).le
    have hp_th : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨hSt_shell hp_th,
      hRim s v⟩, ?_⟩⟩
    intro hmt; rcases Set.mem_iUnion.mp hmt with ⟨j₂, hj₂⟩
    exact basePointOutsideTorus st hp_pb j₂ ((hα_ok s).2 j₂) hj₂
  obtain ⟨r_u, hru0, hru_sub⟩ := (isCompact_univ.image hφ_c).exists_thickening_subset_open hUE_open hSub
  refine ⟨min (r_u / 2) (r_inj / 2), lt_min (half_pos hru0) (half_pos hrinj0), fun r hr0 hrle => ?_⟩
  have hmem_UE : ∀ (s : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α s, (1 + r) • z.1) ∈ U_E := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr ⟨φ (s, z), ⟨_, trivial, rfl⟩, by
      change dist (euc2ProdToEuc4 (α s, (1 + r) • z.1)) (euc2ProdToEuc4 (α s, z.1)) < r_u
      rw [normalOffsetDistance (α s) z hr0]
      linarith [hrle.trans (min_le_left _ _)]⟩)
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.baseMap (euc2ProdToEuc4 (α q.1, (1 + r) • q.2.1)),
     st.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UE q.1 q.2).1⟩
  refine ⟨H, fun z => by change st.baseMap (euc2ProdToEuc4 (α 0, (1 + r) • z.1)) = _; rw [hα0],
    fun z => by change st.baseMap (euc2ProdToEuc4 (α 1, (1 + r) • z.1)) = _; rw [hα1], ?_,
    by rintro _ ⟨⟨s, z⟩, rfl⟩; exact (hmem_UE s z).2.1.1⟩
  rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
  rcases hm with hK | hTh
  · exact (hmem_UE s z).2.1.2 hK
  · rw [st.thickening_eq] at hTh
    rcases hTh with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
    · let p₀ : StandardHandle :=
        (⟨α s, mem_closedBall_zero_iff.mpr (hα_ok s).1.le⟩, boundaryS1ToD2 z)
      have hp₀_pb : p₀ ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
        fun j₂ => ((hα_ok s).2 j₂).le
      have hEq := hrinj
        (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, hp₀_pb, rfl⟩, by
          change dist (euc2ProdToEuc4 (α s, (1 + r) • z.1)) (euc2ProdToEuc4 (α s, z.1)) < r_inj
          rw [normalOffsetDistance (α s) z hr0]; linarith [hrle.trans (min_le_right _ _)]⟩)
        (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
      have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    · exact (hmem_UE s z).2.2 htor


/-- The base coordinates away from both the attaching edge and puncture seams. -/
def cdxAstraV3BOpenBase (g : ℕ) : Set (Euc 2) :=
  {u | ‖u‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖u - punctureCenter g j‖}

/-- Finitely many interior round patches can be bypassed in the model base.
The wall may meet any unit meridian above one of the patches. -/
theorem cdxAstraV3B_baseSlide_off_finiteDiscs
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    {u₀ u₁ : Euc 2} (hu₀ : u₀ ∈ cdxAstraV3BOpenBase st.toThickened.genus)
    (hu₁ : u₁ ∈ cdxAstraV3BOpenBase st.toThickened.genus)
    (h₀ : ∀ i, u₀ ∉ closedBall (c i) (d i)) (h₁ : ∀ i, u₁ ∉ closedBall (c i) (d i))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hRim : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus,
      (∀ i, u ∉ closedBall (c i) (d i)) → ∀ z : BoundaryS1,
        st.baseMap (euc2ProdToEuc4 (u, z.1)) ∉ K_avoid) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u₁, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  have hp := punctureRadius_pos st.genus_pos
  obtain ⟨α, hstart, hend, hα⟩ := s32c_puncturedDisk_path_avoiding_balls
    (fun _ => hp) (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
    (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij])
    hu₀.1 hu₁.1 hu₀.2 hu₁.2
  have hPath : JoinedIn (cdxAstraV3BOpenBase st.toThickened.genus) u₀ u₁ :=
    ⟨⟨α, hstart, hend⟩, hα⟩
  obtain ⟨p, hp⟩ := cdx24P2_joinedIn_remove_finset_balls Finset.univ c d D hd hD hRoom hsep hPath h₀ h₁
  exact cdxAstraV3B_baseSlide_of_clearRims st p.toContinuousMap p.source p.target
    (fun t => (hp t).1) hK_cl hU_open hSt_shell
    (fun t => hRim _ (hp t).1 fun i hi => (hp t).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩))

#print axioms cdxAstraV3B_baseSlide_of_clearRims
#print axioms cdxAstraV3B_baseSlide_off_finiteDiscs

end Poincare4DModern.Core
